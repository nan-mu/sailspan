use std::collections::BTreeMap;

use isla_lib::{
    bitvector::{BV, b129::B129},
    ir::Val,
    smt::{
        SmtResult,
        smtlib::{Exp, bits64},
    },
};
use object::{
    Architecture, BinaryFormat, Endianness, SectionKind, SymbolFlags, SymbolKind, SymbolScope,
    write::{Object, Symbol, SymbolSection},
};
use sailspan::whole_model::{
    Limits,
    inference::{Forest, GlobalRelation, GlobalSymbol, analyze_xdp},
};

fn run(pins: Option<&BTreeMap<String, u64>>) -> Forest {
    // r0 = *(u8 *)(r1 + 8); exit
    let mut elf = Object::new(BinaryFormat::Elf, Architecture::Bpf, Endianness::Little);
    let text = elf.add_section(vec![], b"xdp".to_vec(), SectionKind::Text);
    let words = [0x0008_1071, 0x95].map(u64::to_le_bytes);
    let code = words.as_flattened();
    elf.append_section_data(text, code, 8);
    elf.add_symbol(Symbol {
        name: b"load_ctx".to_vec(),
        value: 0,
        size: code.len() as u64,
        kind: SymbolKind::Text,
        scope: SymbolScope::Linkage,
        weak: false,
        section: SymbolSection::Section(text),
        flags: SymbolFlags::None,
    });
    let limits = Limits {
        packet_capacity: 0,
        ..Limits::default()
    };
    let forest = analyze_xdp(&elf.write().unwrap(), &limits, pins)
        .unwrap()
        .forest;
    assert!(forest.pending.is_empty());
    assert_eq!(forest.instances.len(), 1);
    assert!(forest.instances[0].terminated);
    forest
}

fn input(entry: &GlobalRelation, name: &str) -> GlobalSymbol {
    let Val::Symbolic(id) = entry.original[name] else {
        panic!("expected symbolic {name}")
    };
    entry.symbols[&id]
}

#[test]
fn scoped_queries_reject_reused_native_ids_across_forests() {
    let free = run(None);
    let pinned = run(Some(&BTreeMap::from([("ctx_8".into(), 5)])));
    let a = free.entry.as_ref().unwrap();
    let b = pinned.entry.as_ref().unwrap();
    // A pinned byte may change the native numbering of subsequent inputs.
    let byte8 = input(a, "ctx_8");
    let byte9 = input(b, "ctx_9");
    assert_eq!(b.original["ctx_8"], Val::Bits(B129::new(5, 8)));
    assert_ne!(byte8.scope, byte9.scope);
    let is_seven = |s| Exp::Eq(Exp::Var(s).into(), bits64(7, 8).into());
    let output = &free.instances[0].output.global;
    assert_eq!(output.check_scoped(&is_seven(byte8)), Ok(SmtResult::Sat));
    assert_eq!(b.check_scoped(&is_seven(byte9)), Ok(SmtResult::Sat));
    // Force a collision even with an allocator that chooses fresh numbers.
    b.check_scoped(&is_seven(GlobalSymbol {
        native: byte9.native,
        ..byte8
    }))
    .expect_err("foreign scope accepted with an existing native number");
    b.check_scoped(&is_seven(byte8))
        .expect_err("foreign context byte accepted");
}

#[test]
fn repeated_analyses_cannot_share_exit_definitions() {
    fn action(forest: &Forest) -> GlobalSymbol {
        let finish = forest.instances[0].observations.last().unwrap();
        let Val::Symbolic(id) = finish.event.fields["action"] else {
            panic!("expected symbolic exit action")
        };
        assert!(!forest.entry.as_ref().unwrap().symbols.contains_key(&id));
        finish.relation.global.symbols[&id]
    }

    // Even identical runs on different threads must distinguish new definitions.
    // Keep only the foreign symbol so it also outlives its original forest.
    let other = std::thread::spawn(|| action(&run(None)));
    let forest = run(None);
    let foreign = other.join().unwrap();
    let local = action(&forest);
    assert_ne!(local.scope, foreign.scope);
    let output = &forest.instances[0].output.global;
    let returns_seven = |s| Exp::Eq(Exp::Var(s).into(), bits64(7, 64).into());
    assert_eq!(
        output.check_scoped(&returns_seven(local)),
        Ok(SmtResult::Sat)
    );
    output
        .check_scoped(&returns_seven(GlobalSymbol {
            native: local.native,
            ..foreign
        }))
        .expect_err("a foreign exit scope must not bind a matching local number");
    output
        .check_scoped(&returns_seven(foreign))
        .expect_err("foreign exit action accepted");
}

#[test]
fn repeated_analyses_cannot_reuse_observation_references() {
    let other = std::thread::spawn(|| run(None).query("finish").expect("confirmed observation"));
    let forest = run(None);
    let tree = forest.query("finish").expect("confirmed observation");
    let previous = other.join().unwrap();
    let local = tree.leaves[0].cases[0];
    let foreign = previous.leaves[0].cases[0];
    assert_eq!(
        (local.instance, local.event),
        (foreign.instance, foreign.event)
    );
    assert_ne!(local, foreign);
    assert!(forest.occurrence(foreign).is_none());
    assert!(tree.matching_cases(foreign).is_none());
    assert_eq!(previous.matching_cases(foreign).unwrap(), &[foreign]);
}
