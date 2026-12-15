//! Static requirements and their own bindings on real native histories.
#[path = "common/assembly.rs"]
mod assembly;
#[path = "common/returns.rs"]
mod returns;
use isla_lib::{
    primop_util::smt_value,
    smt::{
        SmtResult,
        smtlib::{Exp, bits64},
    },
    source_loc::SourceLoc,
};
use sailspan::whole_model::{
    self, AccessTable, Binding, Isa, Limits, Rv32Format,
    ebpf::xdp_binding,
    inference::{self, Arm, ObservationKey, Requirements, Slot, SourceGraph},
};
use std::collections::{BTreeMap, BTreeSet};

fn reg(g: &SourceGraph, i: usize) -> Slot {
    let d = &g.decode.declarations;
    d.access(d.model()).unwrap().live_slot(i).unwrap()
}
fn key(pc: u64, kind: &'static str) -> ObservationKey {
    ObservationKey {
        pc,
        kind,
        ordinal: 0,
    }
}
fn regs(a: &AccessTable, d: &Requirements) -> BTreeMap<usize, u128> {
    a.gprs()
        .iter()
        .filter_map(|g| Some((g.index, *d.slots.get(&a.live_slot(g.index)?)?)))
        .collect()
}
fn local(code: &str, inspect: impl FnOnce(&SourceGraph)) {
    let bytes = assembly::xdp(code);
    let binding = xdp_binding(&bytes).unwrap().0;
    inference::with_sources(&bytes, None, &binding, &Limits::default(), None, |s| {
        let p = s.build_graph();
        p.program().require_prepared()?;
        inspect(p.graph());
        Ok(())
    })
    .unwrap()
}

#[test]
fn independent_values_and_the_exact_observation_cut() {
    local("r0=r6\nr5=r7\nexit", |g| {
        let q = &g.demands.queries[&key(16, "finish")].nodes[&0];
        assert_eq!(
            q.input.value.slots,
            BTreeMap::from([(reg(g, 6), u128::from(u32::MAX))])
        );
        assert!(q.selected[&0].outputs.contains_key(&reg(g, 0)));
        assert!(
            !q.selected
                .get(&8)
                .is_some_and(|s| s.outputs.contains_key(&reg(g, 5)))
        );
        assert!(q.selected[&16].observation);
    });
    local("r0=2\n*(u8 *)(r4+0)=r6\nr6=0\nexit", |g| {
        let write = &g.demands.queries[&key(8, "packet_write")].nodes[&0];
        assert_eq!(write.input.value.slots, BTreeMap::from([(reg(g, 6), 255)]));
        assert!(write.input.address.slots.contains_key(&reg(g, 4)));
        assert!(!write.selected.contains_key(&16));
        let finish = &g.demands.queries[&key(24, "finish")].nodes[&0];
        assert!(finish.selected[&24].observation);
        assert!(finish.selected[&0].outputs.contains_key(&reg(g, 0)));
        assert!(finish.input.value.slots.is_empty());
        assert!(!finish.selected[&0].outputs.contains_key(&reg(g, 6)));
    });
}

#[test]
fn constant_result_does_not_erase_the_guard_or_poison_its_data_slice() {
    local(
        "if r2 == 0 goto taken\nr5=r3\ngoto done\ntaken: r5=r4\ndone: r0=0\nexit",
        |g| {
            let q = &g.demands.queries[&key(40, "finish")];
            assert!(q.nodes[&0].input.value.slots.is_empty());
            assert!(q.nodes[&0].input.condition.slots.contains_key(&reg(g, 2)));
            assert!(q.nodes[&0].selected[&0].condition);
            assert_eq!(q.nodes[&0].directions.len(), 2);
            assert!(q.nodes[&16].selected[&16].condition);
            for pc in [8, 24] {
                assert!(
                    !q.nodes[&pc]
                        .selected
                        .get(&pc)
                        .is_some_and(|s| s.outputs.contains_key(&reg(g, 5)))
                );
            }
            assert!(q.nodes[&32].selected[&32].outputs.contains_key(&reg(g, 0)));
        },
    );
}

#[test]
fn exact_overwrite_kills_only_the_second_byte_and_possible_overlap_keeps_both() {
    for (store, width) in [
        ("*(u8 *)(r10-7)=r7", 0xff),
        ("r3 &= 1\nr2=r10\nr2+=r3\n*(u8 *)(r2-8)=r7", 0xffff),
    ] {
        let code = format!(
            "*(u32 *)(r10-8)=r6\n{store}\nr0=*(u16 *)(r10-8)\n*(u16 *)(r4+0)=r0\nr0=2\nexit"
        );
        let write = (code.lines().count() - 3) as u64 * 8;
        local(&code, |g| {
            let q = &g.demands.queries[&key(write, "packet_write")].nodes[&0];
            let d = &g.decode.declarations;
            let a = d.access(d.model()).unwrap();
            assert_eq!(
                regs(a, &q.input.value),
                BTreeMap::from([(6, width), (7, 255)])
            );
            assert_eq!(q.selected[&0].written, width);
            assert_eq!(q.selected[&(write - 8)].read, 0xffff);
            if width == 0xffff {
                assert_eq!(q.input.address.slots.get(&reg(g, 3)), Some(&1));
            }
            let exit = &g.demands.queries[&key(write + 16, "finish")].nodes[&0];
            assert!(regs(a, &exit.input.value).is_empty());
        });
    }
}

#[test]
fn parallel_directions_with_a_common_target_are_both_bound() {
    let bytes = assembly::xdp("r2=*(u8 *)(r1+8)\nif r2==0 goto same\nsame: r0=2\nexit");
    let g = inference::analyze_xdp(&bytes, &Limits::default(), None).unwrap();
    let site = key(24, "finish");
    let q = &g.graph.demands.queries[&site];
    assert_eq!(q.nodes[&8].directions.len(), 2);
    assert!(
        q.nodes[&8]
            .input
            .condition
            .slots
            .contains_key(&reg(&g.graph, 2))
    );
    let mut seen = BTreeSet::new();
    for leaf in g.trees[&site].references() {
        let steps = g.forest.demand_history(leaf).unwrap();
        let guard = steps.iter().find(|s| s.choice.pc == 8).unwrap();
        seen.insert(guard.direction.unwrap().edge.arm);
        let v = guard.input.demanded_value(site, reg(&g.graph, 2)).unwrap();
        let byte = smt_value(v, SourceLoc::unknown()).unwrap();
        let nonzero = Exp::Neq(byte.into(), bits64(0, 64).into());
        let selected = guard.direction.unwrap();
        let opposite = if selected.edge.arm == Arm::Taken {
            nonzero
        } else {
            Exp::Not(nonzero.into())
        };
        assert_eq!(
            selected.output.global.check(&opposite).unwrap(),
            SmtResult::Unsat
        );
        assert_eq!(steps.last().unwrap().cutoff.unwrap().kind, "finish");
    }
    assert_eq!(seen, BTreeSet::from([Arm::Taken, Arm::Fallthrough]));
}

#[test]
fn a_backedge_demands_every_source_in_the_copy_chain() {
    for isa in [Isa::Ebpf, Isa::Rv32] {
        let mut l = Limits {
            max_steps: 50,
            packet_capacity: 1,
            ..Default::default()
        };
        let (bytes, b, head, back, last, count, chain) = match isa {
            Isa::Ebpf => {
                let p = assembly::xdp(
                    "r0=2\nr6=1\nr7=3\nr8=0\nr4=*(u8 *)(r1+8)\nr4 &= 3\nagain: if r4==0 goto done\nr0=r6\nr6=r7\nr7=r8\nr4+=-1\ngoto again\ndone: exit",
                );
                let b = xdp_binding(&p).unwrap().0;
                (p, b, 48, 88, 96, 4, [0, 6, 7, 8])
            }
            Isa::Rv32 => {
                let p = assembly::assemble(
                    "li a0,2\nli a1,1\nli a2,3\nli a3,0\nandi t0,a4,3\nagain: beqz t0,done\nmv a0,a1\nmv a1,a2\nmv a2,a3\naddi t0,t0,-1\njal zero,again\ndone: ret",
                );
                let mut b = Binding::rv32_raw("0".into(), Rv32Format::Im);
                b.parameter_registers.insert("rounds".into(), 14);
                l.parameters.insert("rounds".into(), 8);
                (
                    p.clone(),
                    returns::leaf(&b, &l, &p, &[44]),
                    20,
                    40,
                    44,
                    5,
                    [10, 11, 12, 13],
                )
            }
        };
        let g = inference::infer(
            &bytes,
            None,
            &b,
            &l,
            &BTreeMap::from([("packet_length".into(), 1)]),
        )
        .unwrap();
        let site = key(last, "finish");
        let q = &g.graph.demands.queries[&site];
        let d = &q.nodes[&head].input;
        for i in chain {
            assert!(
                d.value.slots.contains_key(&reg(&g.graph, i)),
                "{isa:?} {i} {d:?}"
            );
        }
        assert!(d.condition.slots.contains_key(&reg(&g.graph, count)));
        assert!(g.pending.is_empty() && g.faults.is_empty());
        let mut counts = BTreeSet::new();
        for leaf in g.trees[&site].references() {
            let steps = g.forest.demand_history(leaf).unwrap();
            let n = steps.iter().filter(|s| s.choice.pc == back).count();
            let guards = steps
                .iter()
                .filter(|s| s.choice.pc == head)
                .collect::<Vec<_>>();
            assert_eq!(guards.len(), n + 1);
            assert_eq!(
                guards.last().unwrap().direction.unwrap().edge.arm,
                Arm::Taken
            );
            for guard in guards {
                assert!(guard.binding.selected.contains(&guard.choice));
                assert!(
                    guard
                        .input
                        .demanded_value(site, reg(&g.graph, count))
                        .is_some()
                );
            }
            let event = g.forest.occurrence(leaf).unwrap();
            let actual = smt_value(&event.event.fields["action"], SourceLoc::unknown()).unwrap();
            let wrong = Exp::Neq(actual.into(), bits64([2, 1, 3, 0][n], 64).into());
            assert_eq!(
                event.relation.global.check(&wrong).unwrap(),
                SmtResult::Unsat
            );
            counts.insert(n);
        }
        assert_eq!(counts, BTreeSet::from([0, 1, 2, 3]));
    }
}

#[test]
fn high_half_only_contributions_are_absent_from_the_action() {
    local("r0=r6\nr7 <<= 32\nr0 |= r7\nexit", |g| {
        let q = &g.demands.queries[&key(24, "finish")].nodes[&0];
        assert_eq!(
            q.input.value.slots,
            BTreeMap::from([(reg(g, 6), 0xffff_ffff)])
        );
        // The shifted result supplies constant zeros to the low word.
        // It must be selected without demanding the prior R7 value.
        assert_eq!(q.selected[&8].outputs[&reg(g, 7)], 0xffff_ffff);
    });
}

#[test]
fn arrival_bytes_keep_their_own_versions_and_do_not_import_other_lanes() {
    use sailspan::whole_model::access::ObjectId;
    let code = assembly::xdp(
        "r2=*(u32 *)(r1+0)
        goto first
    first:
        r3=*(u8 *)(r2+0)
        r4=*(u8 *)(r2+1)
        r0=r3
        r5=88
        *(u8 *)(r2+1)=r5
        goto again
    again:
        r7=*(u8 *)(r2+1)
        exit",
    );
    let l = Limits {
        packet_capacity: 2,
        ..Default::default()
    };
    let g = inference::analyze_xdp(
        &code,
        &l,
        Some(&BTreeMap::from([("packet_length".into(), 2)])),
    )
    .unwrap();
    let f = &g.forest;
    for (pc, kind, byte) in [
        (16, "packet_read", 0),
        (24, "packet_read", 1),
        (64, "packet_read", 1),
        (72, "finish", 0),
    ] {
        let k = key(pc, kind);
        let leaf = g.trees[&k].references().next().unwrap();
        let story = f.demand_history(leaf).unwrap();
        let owner = if pc == 64 { 64 } else { 16 };
        if pc == 64 {
            let before = story.iter().find(|s| s.choice.pc == 48).unwrap();
            assert_eq!(before.selected.written, 255);
            assert!(
                !before
                    .binding
                    .bytes
                    .keys()
                    .any(|k| k.object == ObjectId::Packet)
            );
        }
        let step = story.iter().find(|s| s.binding.owner == owner).unwrap();
        let binding = step.binding;
        let mut packet = binding
            .bytes
            .keys()
            .filter(|b| b.object == ObjectId::Packet);
        let &at = packet.next().unwrap();
        assert!(packet.next().is_none(), "{pc}: unrelated packet data");
        assert_eq!(at.offsets, Some((byte, byte)));
        let mut parts = step.input.demanded_bytes(k, at).unwrap();
        let term = parts.next().unwrap();
        assert!(parts.next().is_none());
        assert_eq!(term.offset, byte);
        let global = &step.input.global;
        let expected = if pc == 64 {
            bits64(88, 8)
        } else {
            let x = &global.original[&format!("packet_{byte}")];
            let source = smt_value(x, SourceLoc::unknown()).unwrap();
            for sym in source.variables() {
                assert!(binding.symbols.contains(&global.symbols[&sym]));
            }
            source
        };
        for sym in global.original[&format!("packet_{}", 1 - byte)].symbolic_variables() {
            assert!(!binding.symbols.contains(&global.symbols[&sym]));
        }
        assert_eq!(global.check(&Exp::Bool(true)).unwrap(), SmtResult::Sat);
        assert_eq!(
            global
                .check(&Exp::Neq(term.expression.into(), expected.into()))
                .unwrap(),
            SmtResult::Unsat
        );
    }
}

#[test]
fn whole_native_requests_give_the_same_byte_masks_across_jump_boundaries() {
    let p = assembly::assemble(
        "lw t2,0(a0)
        jal zero,4
        addi sp,sp,-16
        sw t0,8(sp)
        jal zero,4
        sb t1,9(sp)
        jal zero,4
        lhu a0,8(sp)
        jal zero,4
        sh a0,0(t2)
        jal zero,4
        addi sp,sp,16
        li a0,2
        ret",
    );
    let mut b = Binding::rv32_raw("0".into(), Rv32Format::Im);
    b.stack_top = 0x4000;
    b.parameter_registers = BTreeMap::from([("from".into(), 5), ("overwrite".into(), 6)]);
    let l = Limits {
        packet_capacity: 2,
        parameters: BTreeMap::from([("from".into(), 32), ("overwrite".into(), 32)]),
        ..Default::default()
    };
    let b = returns::leaf(&b, &l, &p, &[52]);
    let r = inference::infer(
        &p,
        None,
        &b,
        &l,
        &BTreeMap::from([("packet_length".into(), 2)]),
    )
    .unwrap();
    assert!(r.pending.is_empty() && r.faults.is_empty());
    let site = key(36, "packet_write");
    let q = &r.graph.demands.queries[&site];
    let decl = &r.graph.decode.declarations;
    let access = decl.access(decl.model()).unwrap();
    let need = &q.nodes[&8].input;
    assert_eq!(
        regs(access, &need.value),
        BTreeMap::from([(5, 255), (6, 255)])
    );
    assert!(need.address.slots.contains_key(&reg(&r.graph, 2)));
    assert!(need.address.slots.contains_key(&reg(&r.graph, 7)));
    let leaf = r.trees[&site].references().next().unwrap();
    let obs = r.forest.occurrence(leaf).unwrap();
    let g = &obs.relation.global;
    let byte = |name: &str| {
        Exp::Extract(
            7,
            0,
            smt_value(&g.original[name], SourceLoc::unknown())
                .unwrap()
                .into(),
        )
    };
    let expected = Exp::Concat(byte("arg_overwrite").into(), byte("arg_from").into());
    let actual = smt_value(&obs.event.fields["value"], SourceLoc::unknown()).unwrap();
    assert_eq!(g.check(&Exp::Bool(true)).unwrap(), SmtResult::Sat);
    assert_eq!(
        g.check(&Exp::Neq(
            Exp::Extract(15, 0, actual.into()).into(),
            expected.into()
        ))
        .unwrap(),
        SmtResult::Unsat
    );
    let steps = r.forest.demand_history(leaf).unwrap();
    let read = steps.iter().find(|x| x.choice.pc == 28).unwrap();
    for (&at, binding) in &read.binding.bytes {
        if at.object != whole_model::access::ObjectId::Stack {
            continue;
        }
        let part = read.input.demanded_bytes(site, at).unwrap().next().unwrap();
        assert_eq!(binding.mask, 255);
        let name = match part.offset {
            -8 => "arg_from",
            -7 => "arg_overwrite",
            other => panic!("unexpected stack offset {other}"),
        };
        assert_eq!(
            read.input
                .global
                .check(&Exp::Neq(part.expression.into(), byte(name).into()))
                .unwrap(),
            SmtResult::Unsat
        );
    }
}

#[test]
fn a_common_definition_can_carry_multiple_offsets_and_objects() {
    let limits = Limits {
        packet_capacity: 2,
        ..Default::default()
    };
    for (alternative, expected) in [
        ("r4=1", vec![("packet_read", 2)]),
        ("r2=r1\nr4=8", vec![("context_read", 1), ("packet_read", 1)]),
    ] {
        let bytes = assembly::xdp(&format!(
            "r2=*(u32 *)(r1+0)
            r3=*(u8 *)(r1+8)
            r4=0
            if r3==0 goto merge
            {alternative}
        merge:
            r2+=r4
            r4=0
            goto load
        load:
            r0=*(u8 *)(r2+0)
            r0&=3
            exit"
        ));
        let (b, _) = xdp_binding(&bytes).unwrap();
        let r = whole_model::inference::infer(
            &bytes,
            None,
            &b,
            &limits,
            &BTreeMap::from([("packet_length".into(), 2)]),
        )
        .unwrap();
        assert!(r.pending.is_empty() && r.faults.is_empty());
        let roles = r
            .trees
            .iter()
            .filter(|(k, _)| k.pc > 8 && k.kind.ends_with("_read"))
            .map(|(k, t)| (k.kind, t.leaves.len()))
            .collect::<Vec<_>>();
        assert_eq!(roles, expected);
    }
}

#[test]
fn direct_operands_are_local_to_the_marker_and_not_the_entry_closure() {
    let code = assembly::xdp("r0=r6\nr5=r7\nexit");
    let (b, _) = xdp_binding(&code).unwrap();
    inference::with_sources(&code, None, &b, &Limits::default(), None, |mut sources| {
        // Materializing a source already exposes its observation roots.
        // The backward closure is computed on the graph only afterwards.
        sources.compile_all();
        let source = &sources.program().sources[&0];
        let [exit] = source.observations.as_slice() else {
            panic!("one exit root")
        };
        assert_eq!(exit.site, key(16, "finish"));
        assert!(exit.missing.is_none() && !exit.direct.is_empty());
        let decl = &sources.nodes().decode.declarations;
        let access = decl.access(decl.model()).unwrap();
        for (&choice, d) in &exit.direct {
            let step = source.factors.last().unwrap();
            let e = &step.relation.as_ref().unwrap().cases[&choice.case].exits[choice.exit];
            let c = &e.candidates[d.candidate];
            assert_eq!(
                (d.at.event, d.at.prefix_definitions),
                (c.event, c.prefix_definitions)
            );
            assert_eq!(
                regs(access, &d.at.inputs.value),
                BTreeMap::from([(0, 0xffff_ffff)])
            );
            assert!(matches!(d.key_read, inference::KeyRead::NotApplicable));
            assert!(!d.at.free.is_empty());
        }
        let marker = exit.site;
        let plan = sources.build_graph();
        let decl = &plan.graph().decode.declarations;
        let access = decl.access(decl.model()).unwrap();
        let q = &plan.graph().demands.queries[&marker].nodes[&0];
        assert_eq!(
            regs(access, &q.input.value),
            BTreeMap::from([(6, 0xffff_ffff)])
        );
        Ok(())
    })
    .unwrap();
}

#[test]
fn direct_operations_are_scoped_even_when_the_model_is_reused() {
    use inference::{DirectDemand, LocalProgram, NativeExit};
    fn select(p: &LocalProgram) -> (&DirectDemand, &NativeExit) {
        let seed = p
            .observations()
            .find(|x| x.site.kind == "context_read")
            .unwrap();
        let arm = &p.sites[&seed.site][0];
        (&seed.direct[&arm.choice], p.site_prefix(arm).unwrap().0)
    }
    let make = |n| assembly::xdp(&format!("r2=*(u8 *)(r1+8)\nr0={n}\nexit"));
    let compile = |a: &whole_model::Architecture, bytes: &[u8]| {
        let (b, _) = xdp_binding(bytes).unwrap();
        a.with_sources(bytes, None, &b, &Limits::default(), None, |s| {
            Ok(s.into_parts().1)
        })
    };
    let (p, q) = whole_model::with_architecture(Isa::Ebpf, |a| {
        Ok((compile(a, &make(2))?, compile(a, &make(3))?))
    })
    .unwrap();
    let r = whole_model::with_architecture(Isa::Ebpf, |a| compile(a, &make(2))).unwrap();
    let (seed, own) = select(&p);
    let op = seed.at.storage(own).unwrap();
    assert!(seed.at.definitions(own).is_some());
    for other in [&q, &r] {
        let (next, foreign) = select(other);
        let original = &p.sites[&key(0, "context_read")][0];
        let unrelated = &other.sites[&key(0, "context_read")][0];
        assert_eq!(original.choice.pc, unrelated.choice.pc);
        assert!(
            p.site_prefix(unrelated).is_none(),
            "foreign static prefix accepted"
        );
        assert!(
            other.site_prefix(original).is_none(),
            "reverse lookup accepted a foreign static prefix"
        );
        assert_eq!(op.at, next.at.storage(foreign).unwrap().at);
        assert!(seed.at.storage(foreign).is_none());
        assert!(seed.at.definitions(foreign).is_none());
        assert!(next.at.storage(own).is_none());
    }
}
