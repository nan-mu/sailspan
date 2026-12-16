//! Storage is a property of the loaded model. No instruction or fixture
//! needs to exercise a register for it to have a declaration.
#[path = "common/assembly.rs"]
mod assembly;

use std::collections::BTreeSet;

use assembly::{assemble, xdp};
use isla_lib::{
    bitvector::b129::B129,
    ir::{Def, Name, Symtab, Ty},
    ir_lexer::new_ir_lexer,
    ir_parser::IrParser,
};
use sailspan::whole_model::{
    Binding, Limits, Rv32Format,
    ebpf::xdp_binding,
    inference::{self, Declarations},
};

fn check_inventory(d: &Declarations, ir: &str) {
    let model = d.model();
    // Parse a separate copy to audit the exported inventory. Encoded
    // labels below are presentation metadata, never the access mapping.
    let mut names = Symtab::new();
    let parsed: Vec<Def<Name, B129>> = IrParser::new().parse(&mut names, new_ir_lexer(ir)).unwrap();
    let declarations = parsed
        .iter()
        .filter_map(|d| match d {
            Def::Register(id, ty, _) => Some((names.to_str(*id), ty)),
            _ => None,
        })
        .collect::<Vec<_>>();
    let expected = declarations
        .iter()
        .map(|(label, _)| *label)
        .collect::<BTreeSet<_>>();
    let display = d
        .registers()
        .keys()
        .map(|id| d.names(model, *id).unwrap().0)
        .collect::<BTreeSet<_>>();
    assert_eq!(expected, display);
    assert_eq!(d.registers().len(), declarations.len());
    eprintln!("{} model storage declarations", declarations.len());
    let types = d.type_info();
    for &name in types
        .structs
        .keys()
        .chain(types.structs.values().flat_map(|fields| fields.keys()))
        .chain(types.unions.keys())
        .chain(types.unions.values().flatten().map(|(n, _)| n))
        .chain(types.enums.keys())
        .chain(types.enums.values().flatten())
    {
        let (raw, label) = d.names(model, name).unwrap();
        assert_eq!(label, isla_lib::zencode::decode(raw));
    }
    let Ty::FixedVector(32, element) = root(d, "xdp_regs") else {
        panic!("missing vector bounds");
    };
    assert!(matches!(**element, Ty::Bits(64)));
    // RV32 delegates storage to the Rust environment. Keep the parsed
    // register inventory exact and require a disjoint backing stack.
    let stack = if d.environment().is_empty() {
        root(d, "xdp_stack")
    } else {
        assert!(!expected.contains("zxdp_stack"));
        let mut matches = d.environment().iter().filter(|(name, _)| d.names(model, **name).unwrap().1 == "xdp_stack");
        let (&id, ty) = matches.next().expect("missing Rust stack");
        assert!(matches.next().is_none() && !d.registers().contains_key(&id));
        ty
    };
    let Ty::FixedVector(1024, byte) = stack else {
        panic!("missing stack bounds");
    };
    assert!(matches!(**byte, Ty::Bits(8)));
    assert!(d.register(model, Name::from_u32(u32::MAX)).is_none());
}

fn root<'a>(d: &'a Declarations, label: &str) -> &'a Ty<Name> {
    let n = *d
        .registers()
        .keys()
        .find(|&&n| d.names(d.model(), n).unwrap().1 == label)
        .unwrap();
    d.register(d.model(), n).unwrap()
}

#[test]
fn declarations_include_unaccessed_roots_and_preserve_nested_native_types() {
    let limits = Limits::default();
    let bytes = xdp("r0 = 2\nexit");
    let (binding, _) = xdp_binding(&bytes).unwrap();
    let graph = inference::source_graph(&bytes, None, &binding, &limits).unwrap();
    let d = &graph.decode.declarations;
    check_inventory(d, include_str!("../model/ebpf-typed-xdp.ir"));
    let six = d.access(d.model()).unwrap().gpr(6).unwrap();
    assert!(matches!(
        d.register(d.model(), six.root.unwrap()),
        Some(Ty::Bits(64))
    ));
    let Ty::Enum(endian) = root(d, "host_endian") else {
        panic!()
    };
    let types = d.type_info();
    for (i, member) in types.enums[endian].iter().enumerate() {
        assert_eq!(
            types.enum_members[member],
            (i, types.enums[endian].len(), *endian)
        );
    }
    let Ty::Struct(runtime) = root(d, "runtime_control") else {
        panic!()
    };
    let field = |name| {
        types.structs[runtime]
            .iter()
            .find(|(id, _)| d.names(d.model(), **id).unwrap().1 == name)
            .unwrap()
            .1
    };
    let Ty::Union(choice) = field("current_code_id") else {
        panic!()
    };
    assert!(
        types.unions[choice]
            .iter()
            .any(|(_, t)| matches!(t, Ty::Unit))
    );
    let Ty::List(inner) = field("internal_call_stack") else {
        panic!()
    };
    assert!(matches!(**inner, Ty::Struct(frame) if !types.structs[&frame].is_empty()));

    // Reloading identical model text introduces a distinct symbol table.
    inference::with_sources(&bytes, None, &binding, &limits, None, |sources| {
        let other = &sources.nodes().decode.declarations;
        assert_ne!(other.model(), d.model());
        let (&n, _) = other.registers().iter().next().unwrap();
        assert!(other.register(d.model(), n).is_none());
        assert!(other.names(d.model(), n).is_none());
        let id = other.model();
        assert_eq!(
            sources.build_graph().graph().decode.declarations.model(),
            id
        );
        Ok(())
    })
    .unwrap();

    let bytes = assemble(".option rvc\nc.j 0");
    let rv = Binding::rv32_raw("0".into(), Rv32Format::Imc);
    let graph = inference::source_graph(&bytes, None, &rv, &limits).unwrap();
    let rv = &graph.decode.declarations;
    check_inventory(rv, include_str!("../model/rv32-xdp.ir"));
    let ra = rv.access(rv.model()).unwrap().gpr(1).unwrap();
    assert!(matches!(
        rv.register(rv.model(), ra.root.unwrap()),
        Some(Ty::Bits(32))
    ));
    assert!(matches!(root(rv, "vr0"), Ty::AnyBits));
    assert_ne!(rv.model(), d.model());
    assert!(
        d.register(rv.model(), *d.registers().keys().next().unwrap())
            .is_none()
    );
}
