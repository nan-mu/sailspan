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
