use super::*;
use object::write::{Object, Relocation, Symbol, SymbolSection};
use object::{
    Architecture, BinaryFormat, Endianness, RelocationFlags, SectionKind, SymbolFlags, SymbolKind,
    SymbolScope,
};
use std::io::Write;
use std::process::Command;

#[test]
fn same_named_local_symbols_can_have_different_bindings() {
    let mut elf = Object::new(BinaryFormat::Elf, Architecture::Bpf, Endianness::Little);
    let code = elf.add_section(vec![], b"xdp".to_vec(), SectionKind::Text);
    let data = elf.add_section(vec![], b".data".to_vec(), SectionKind::Data);
    elf.append_section_data(data, &[0; 16], 8);
    let symbols = [0, 8].map(|value| {
        elf.add_symbol(Symbol {
            name: b"local_map".to_vec(),
            value,
            size: 8,
            kind: SymbolKind::Data,
            scope: SymbolScope::Compilation,
            weak: false,
            section: SymbolSection::Section(data),
            flags: SymbolFlags::None,
        })
    });
    // r1 and r3 refer to one local symbol. r2 refers to a second ELF symbol
    // with the same spelling. A linker may give the two symbols distinct addresses.
    for (reg, symbol) in [(1, symbols[0]), (2, symbols[1]), (3, symbols[0])] {
        let mut lddw = [0; 16];
        lddw[..2].copy_from_slice(&[0x18, reg]);
        let offset = elf.append_section_data(code, &lddw, 8);
        elf.add_relocation(
            code,
            Relocation {
                offset,
                symbol,
                addend: 0,
                flags: RelocationFlags::Elf {
                    r_type: object::elf::R_BPF_64_64,
                },
            },
        )
        .unwrap();
    }
    let program = program::inspect(&elf.write().unwrap()).unwrap();
    let report = evaluate(program, &fs::read_to_string("model/ebpf.ir").unwrap()).unwrap();
    let paths = &report.nodes[0].paths;
    assert_eq!(paths.len(), 1);
    let relation = paths[0].model.relation.as_ref().unwrap();
    let regs = &relation.registers;
    let mut input = tempfile::NamedTempFile::new().unwrap();
    writeln!(
        input,
        "{}\n(assert {})",
        relation.smtlib, relation.predicate
    )
    .unwrap();
    for right in ["r2", "r3"] {
        writeln!(
            input,
            "(push 1)\n(assert (distinct {} {}))\n(check-sat)\n(pop 1)",
            regs["r1"], regs[right]
        )
        .unwrap();
    }
    let result = Command::new("z3")
        .arg("-smt2")
        .arg(input.path())
        .output()
        .unwrap();
    assert!(result.status.success());
    assert_eq!(
        String::from_utf8(result.stdout)
            .unwrap()
            .lines()
            .collect::<Vec<_>>(),
        ["sat", "unsat"]
    );
}

fn analyze_elf(elf: Object<'_>) -> serde_json::Value {
    let temp = tempfile::tempdir().unwrap();
    let object = temp.path().join("program.o");
    let output = temp.path().join("report.json");
    fs::write(&object, elf.write().unwrap()).unwrap();
    analyze(&[object, PathBuf::from("model/ebpf.ir"), output.clone()]).unwrap();
    serde_json::from_slice(&fs::read(output).unwrap()).unwrap()
}

#[test]
fn zero_offset_branch_retains_both_decisions_at_one_destination() {
    let mut elf = Object::new(BinaryFormat::Elf, Architecture::Bpf, Endianness::Little);
    let code = elf.add_section(vec![], b"xdp".to_vec(), SectionKind::Text);
    // Both arms of "if r1 == 0 goto +0" reach this EXIT. Only the model's
    // comparison decision distinguishes the two effects on control flow.
    elf.append_section_data(
        code,
        &[0x15, 1, 0, 0, 0, 0, 0, 0, 0x95, 0, 0, 0, 0, 0, 0, 0],
        8,
    );
    let report = analyze_elf(elf);
    let paths = report["boundaries"][0]["paths"].as_array().unwrap();
    assert_eq!(paths.len(), 2);
    for label in ["taken", "fallthrough"] {
        let path = paths.iter().find(|p| p["transfer"] == label).expect(label);
        assert_eq!(path["destination"], 1);
        let rel = &path["relation"];
        let entry = rel["inputs"]["r1"].as_str().unwrap();
        let eq = format!("(= {entry} #x0000000000000000)");
        let expected = if label == "taken" {
            eq
        } else {
            format!("(not {eq})")
        };
        let mut file = tempfile::NamedTempFile::new().unwrap();
        writeln!(
            file,
            "{}\n(check-sat)\n(assert (xor {} {}))\n(check-sat)",
            rel["smtlib"].as_str().unwrap(),
            expected,
            rel["predicate"].as_str().unwrap()
        )
        .unwrap();
        let result = Command::new("z3")
            .arg("-smt2")
            .arg(file.path())
            .output()
            .unwrap();
        assert!(result.status.success());
        assert_eq!(
            std::str::from_utf8(&result.stdout).unwrap().trim(),
            "sat\nunsat"
        );
    }
}

#[test]
fn pseudo_call_request_separates_callee_identity_from_link_time_displacement() {
    for defined in [true, false] {
        let mut elf = Object::new(BinaryFormat::Elf, Architecture::Bpf, Endianness::Little);
        let caller = elf.add_section(vec![], b"caller".to_vec(), SectionKind::Text);
        let exit = [0x95, 0, 0, 0, 0, 0, 0, 0];
        // Both objects contain a pseudo-call -1. Only the first object ships
        // the target's code, in a section whose final address is unknown.
        elf.append_section_data(
            caller,
            &[[0x85, 0x10, 0, 0, 255, 255, 255, 255], exit].concat(),
            8,
        );
        let section = if defined {
            let callee = elf.add_section(vec![], b"callee".to_vec(), SectionKind::Text);
            elf.append_section_data(callee, &exit, 8);
            SymbolSection::Section(callee)
        } else {
            SymbolSection::Undefined
        };
        let sym = elf.add_symbol(Symbol {
            name: b"subprog".to_vec(),
            value: 0,
            size: 0,
            kind: SymbolKind::Text,
            scope: SymbolScope::Linkage,
            weak: false,
            section,
            flags: SymbolFlags::None,
        });
        elf.add_relocation(
            caller,
            Relocation {
                offset: 0,
                symbol: sym,
                addend: 0,
                flags: RelocationFlags::Elf {
                    r_type: object::elf::R_BPF_64_32,
                },
            },
        )
        .unwrap();
        let report = analyze_elf(elf);
        let path = &report["boundaries"][0]["paths"][0];
        assert_eq!(path["result"], "Internal_Call_Request");
        assert_eq!(path["call"]["operand_resolution"], "link_time");
        assert_eq!(path["call"]["continuation"], 1);
        assert_eq!(path["call"]["callee"].as_u64(), defined.then_some(2));
        assert!(path["values"]["relative_target"].is_string());
        assert!(
            path["relation"]["inputs"]
                .as_object()
                .unwrap()
                .keys()
                .any(|key| key.starts_with("call.") && key.ends_with(".subprog"))
        );
    }
}
