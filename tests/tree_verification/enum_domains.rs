use super::*;
use isla_lib::{
    ir::Name,
    smt::{EnumId, EnumMember},
};
use sailspan::whole_model::tree_verification::replay;

// A numeric enum ID belongs to one native model. In the two-member
// domain the expression always returns 2. In the three-member domain
// another value of the private selector changes the action to 3.
fn enum_finish(id: u32, count: usize, varied: bool) -> Example {
    let mut index = Example::new();
    let name = Name::from_u32(id);
    let enum_id = EnumId::from_name(name);
    let choice = Sym::from_u32(1101);
    let is = |member| {
        E::Eq(
            E::Var(choice).into(),
            E::Enum(EnumMember { enum_id, member }).into(),
        )
    };
    let predicate = E::Or(is(0).into(), is(1).into());
    let mut cut = index.entry.clone();
    cut.defs.extend([
        Def::DefineEnum(name, count),
        Def::DeclareConst(choice, Ty::Enum(enum_id)),
        Def::DefineConst(
            local(),
            E::Ite(
                predicate.into(),
                bits64(2, 64).into(),
                bits64(if varied { 3 } else { 2 }, 64).into(),
            ),
        ),
    ]);
    index.push(
        site(91, "finish"),
        None,
        cut,
        BTreeMap::from([("action".into(), Value::Symbolic(local()))]),
    );
    index
}

#[test]
fn native_enum_id_cannot_narrow_an_independent_private_domain() {
    let input = InputContract::fixed_length(8);
    let pair = enum_finish(37, 2, true);
    let triple = enum_finish(37, 3, true);
    let other = enum_finish(38, 3, true);
    let fixed = enum_finish(37, 3, false);
    for (x, y, want) in [
        (&pair, &pair, Equivalent),
        (&pair, &other, Unknown),
        (&triple, &pair, Unknown),
        (&pair, &triple, Unknown),
        (&pair, &fixed, Equivalent),
        (&fixed, &pair, Equivalent),
    ] {
        let r = verify(x, y, &input);
        assert_eq!(r.verdict, want, "{r:?}");
        assert_eq!(replay(x, y, &input, &[]).is_ok(), want == Equivalent);
    }
}

#[test]
fn enum_members_in_arrays_replay_at_their_own_cardinality() {
    let domain = InputContract::fixed_length(8);
    let pair = enum_finish(0, 2, true);
    let name = Name::from_u32(0);
    let ty = EnumId::from_name(name);
    let arm = E::Enum(EnumMember {
        enum_id: ty,
        member: 2,
    });
    let array = Sym::from_u32(1200);
    let saved = E::Store(E::Var(array).into(), arm.clone().into(), arm.clone().into());
    let selected = E::Select(saved.into(), arm.clone().into());
    let condition = E::Eq(selected.into(), arm.into());
    let mut index = Example::new();
    index.entry.defs.extend([
        Def::DefineEnum(name, 3),
        Def::DeclareConst(array, Ty::Array(Ty::Enum(ty).into(), Ty::Enum(ty).into())),
        Def::DefineConst(
            local(),
            E::Ite(condition.into(), bits64(3, 64).into(), bits64(2, 64).into()),
        ),
    ]);
    index.append(
        site(80, "finish"),
        BTreeMap::from([("action".into(), Value::Symbolic(local()))]),
    );
    for (a, b) in [(&pair, &index), (&index, &pair)] {
        let report = verify(a, b, &domain);
        assert_eq!(report.verdict, Different, "{report:?}");
        let inputs: Vec<_> = report
            .witnesses
            .iter()
            .map(|w| &report.inputs[w.input_index])
            .collect();
        assert!(!inputs.is_empty());
        assert_eq!(replay(a, b, &domain, &inputs).unwrap().verdict, Different);
    }
}

#[test]
fn enum_declarations_are_required_at_the_actual_prefix() {
    let domain = InputContract::fixed_length(8);
    let name = Name::from_u32(37);
    let ty = EnumId::from_name(name);
    let choice = Sym::from_u32(607);
    for (defs, reason) in [
        (
            vec![
                Def::DefineEnum(name, 2),
                Def::DeclareConst(choice, Ty::Enum(ty)),
                Def::Assert(E::Eq(E::Var(choice).into(), E::Var(choice).into())),
            ],
            "",
        ),
        (vec![Def::DefineEnum(name, 0)], "cardinality"),
        (vec![Def::DefineEnum(name, 3)], "cardinality"),
        (vec![Def::DeclareConst(choice, Ty::Enum(ty))], "undeclared"),
        (
            vec![Def::DefineConst(local(), E::Enum(ty.first_member()))],
            "undeclared",
        ),
        (
            vec![
                Def::DefineEnum(name, 2),
                Def::DefineConst(
                    local(),
                    E::Enum(EnumMember {
                        enum_id: ty,
                        member: 2,
                    }),
                ),
            ],
            "member",
        ),
        (
            vec![Def::DefineConst(local(), E::App(choice, vec![]))],
            "function",
        ),
    ] {
        let mut a = Example::new();
        a.entry.defs.push(Def::DefineEnum(name, 2));
        a.entry.defs.push(Def::DeclareConst(choice, Ty::Enum(ty)));
        // An earlier event uses this type. Even another pass over the
        // same events must reject a later use with no declaration.
        let first = a.push(
            site(8, "packet_read"),
            None,
            a.entry.clone(),
            memory(0, 1, bits(42, 8)),
        );
        let mut cut = Cut::entry();
        cut.defs.extend(defs);
        a.push(site(12, "finish"), Some(first), cut, action(2));
        let result = verify(&a, &a, &domain);
        if reason.is_empty() {
            assert_eq!(result.verdict, Equivalent, "{result:?}");
            continue;
        }
        assert_eq!(result.verdict, Unknown, "{result:?}");
        assert!(
            result.obligations.iter().any(|s| s.contains(reason)),
            "{result:?}"
        );
    }
}
