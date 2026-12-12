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
    // Pinning byte 8 shifts byte 9 into the same native slot in the second run.
    let byte8 = input(a, "ctx_8");
    let byte9 = input(b, "ctx_9");
    assert_eq!(b.original["ctx_8"], Val::Bits(B129::new(5, 8)));
    assert_eq!(byte8.native, byte9.native);
    let is_seven = |s| Exp::Eq(Exp::Var(s).into(), bits64(7, 8).into());
    let output = &free.instances[0].output.global;
    assert_eq!(output.check_scoped(&is_seven(byte8)), Ok(SmtResult::Sat));
    assert_eq!(b.check_scoped(&is_seven(byte9)), Ok(SmtResult::Sat));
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
    assert_eq!(local.native, foreign.native);
    let output = &forest.instances[0].output.global;
    let returns_seven = |s| Exp::Eq(Exp::Var(s).into(), bits64(7, 64).into());
    assert_eq!(
        output.check_scoped(&returns_seven(local)),
        Ok(SmtResult::Sat)
    );
    output
        .check_scoped(&returns_seven(foreign))
        .expect_err("foreign exit action accepted");
}

#[test]
fn finite_verification_closes_each_history_over_the_same_logical_bytes() {
    use sailspan::whole_model::inference::finite::{
        Contract, Event, Evidence, Input, Projection, Verdict, verify,
    };

    let mut free = run(None);
    let mut pinned = run(Some(&BTreeMap::from([("ctx_8".into(), 5)])));
    let input = |byte| Input {
        packet: vec![],
        context: [byte, 9, 0, 0, 0, 0, 0, 0],
    };
    let mut contract = Contract {
        inputs: [input(5)].into(),
        projection: Projection::Ordered,
    };
    assert!(matches!(
        verify(&free, &pinned, &contract),
        Verdict::Equivalent { .. }
    ));

    // A pin that covers only a subset cannot restrict the other forest.
    contract.inputs.insert(input(7));
    let all = Evidence::from_forest(&free, &contract).unwrap();
    for byte in [5, 7] {
        let row = &all.histories()[&input(byte)];
        assert_eq!(row.len(), 2);
        assert!(matches!(row[0].event, Event::Access {value, ..} if value == u64::from(byte)));
        assert_eq!(row[1].event, Event::Exit(byte.into()));
    }
    assert!(matches!(
        verify(&free, &pinned, &contract),
        Verdict::Unknown { .. }
    ));

    // An untrusted family label must agree with the object binding.
    contract.inputs.remove(&input(7));
    std::sync::Arc::get_mut(&mut pinned.instances[0].observations[0])
        .unwrap()
        .event
        .kind = "packet_read";
    assert!(matches!(
        verify(&pinned, &pinned, &contract),
        Verdict::Unknown { .. }
    ));

    // Foreign evidence from a run with identical native symbol numbers.
    let other = run(None);
    free.instances[0].observations[1] = other.instances[0].observations[1].clone();
    assert!(matches!(
        verify(&free, &other, &contract),
        Verdict::Unknown { .. }
    ));
}
