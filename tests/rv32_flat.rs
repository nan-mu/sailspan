use isla_lib::smt::Event;
use sailspan::whole_model::{
    Binding, Limits, MapBinding, MapContract, MapKind, Rv32Format,
    inference::{self, PreparationEvent},
};
use std::collections::{BTreeMap, HashSet};

// Image offsets 288..300. End the isolated source with an independent self-jump.
fn prepare(n: usize) -> Result<(), String> {
    let bytes = [12, 65, 133, 5, 12, 193, 2, 69, 131, 69, 5, 0];
    let mut code = bytes[..if n == 4 { 8 } else { 12 }].to_vec();
    code.extend_from_slice(&0x6fu32.to_le_bytes());
    let mut b = Binding::rv32_raw("0".into(), Rv32Format::Imc);
    b.code_base = 0x8000;
    b.packet_base = 131072;
    b.ctx_base = 196608;
    b.stack_top = 262144;
    b.map = Some(MapBinding {
        handle: 408,
        symbol: None,
        values_base: 24576,
    });
    let l = Limits {
        packet_capacity: 82,
        max_steps: 2048,
        max_paths: 16384,
        map: Some(MapContract {
            id: 12,
            kind: MapKind::Array,
            entries: 256,
            value_bytes: 4,
        }),
        ..Default::default()
    };
    let pins = BTreeMap::from([("packet_length".into(), 82u64)]);
    inference::with_sources(&code, None, &b, &l, Some(&pins), |mut prepared| {
        let mut paths = 0;
        prepared.compile_reporting(|e| match e {
            PreparationEvent::Executed {
                pc: 0x8000,
                paths: p,
                elapsed,
            } => {
                paths = p;
                println!("N={n} paths={p} Isla={elapsed:?}");
            }
            PreparationEvent::Extracted {
                pc: 0x8000,
                exits,
                elapsed,
            } => println!("N={n} exits={exits} extraction={elapsed:?}"),
            _ => (),
        });
        let (_, program) = prepared.into_parts();
        let src = &program.sources[&0x8000];
        assert_eq!(src.factors.len(), n);
        let mut forks = HashSet::new();
        let mut raw = HashSet::new();
        let mut sites = BTreeMap::new();
        let mut reads = 0;
        let mut writes = 0;
        for step in &src.factors {
            let rel = step
                .relation
                .as_ref()
                .ok_or_else(|| format!("unresolved {:?}", step.unresolved))?;
            for case in rel.cases.values() {
                for exit in &case.exits {
                    for e in exit.origin.operations() {
                        if let Event::Fork(_, _, _, loc) = e
                            && raw.insert(std::ptr::from_ref(e))
                        {
                            *sites.entry(format!("{loc:?}")).or_insert(0) += 1;
                        }
                    }
                    for e in case.events(exit) {
                        match e {
                            Event::Fork(..) => {
                                forks.insert(std::ptr::from_ref(e));
                            }
                            Event::ReadMem { .. } => reads += 1,
                            Event::WriteMem { .. } => writes += 1,
                            _ => (),
                        }
                    }
                }
            }
        }
        println!(
            "N={n} fork_events={} reads={reads} writes={writes}",
            forks.len()
        );
        println!("raw={} locations={sites:?}", raw.len());
        assert!(paths > 0 && reads > 0 && writes > 0);
        Ok(())
    })
}
#[test]
fn four() -> Result<(), String> {
    prepare(4)
}
#[test]
fn five() -> Result<(), String> {
    prepare(5)
}

#[path = "common/assembly.rs"]
mod assembly;
#[test]
fn deterministic_workers() -> Result<(), String> {
    let code = assembly::assemble(
        ".option norvc\nlw t0,0(a0)\nbeq t0,zero,other\nlbu t1,0(t0)\nj done\nother: addi t1,zero,3\ndone: jal zero,0",
    );
    let binding = Binding::rv32_raw("0".into(), Rv32Format::Imc);
    let limits = Limits {
        packet_capacity: 2,
        ..Default::default()
    };
    let prepare = |workers| {
        inference::with_sources(&code, None, &binding, &limits, None, |mut x| {
            let mut rows = Vec::new();
            x.compile_with_workers(workers, |ev| {
                rows.push(match ev {
                    PreparationEvent::Started { pc, instructions } => {
                        format!("start {pc} {instructions}")
                    }
                    PreparationEvent::Executed { pc, paths, .. } => format!("run {pc} {paths}"),
                    PreparationEvent::Extracted { pc, exits, .. } => format!("end {pc} {exits}"),
                })
            });
            let (_, p) = x.into_parts();
            assert!(p.sources.len() + p.migrations.len() >= 4);
            for step in p
                .sources
                .values()
                .flat_map(|s| s.factors.iter())
                .chain(p.migrations.values())
            {
                let rel = step
                    .relation
                    .as_ref()
                    .ok_or_else(|| format!("{:?}", step.unresolved))?;
                for (case, branch) in &rel.cases {
                    for e in &branch.exits {
                        rows.push(format!(
                            "{} {case} {:?} {:?} {:?} {:?} {:?} {:?} {:?}",
                            step.instruction.pc,
                            e.origin.parent,
                            e.target,
                            e.taken,
                            e.fault,
                            e.disposition,
                            e.reads,
                            e.writes
                        ));
                        for d in &e.definitions {
                            rows.push(format!("{d:?}"));
                        }
                        for c in &e.candidates {
                            rows.push(format!(
                                "{} {} {} {} {:?} {:?}",
                                c.event, c.kind, c.ordinal, c.prefix_definitions, c.payload, c.key
                            ));
                        }
                    }
                }
            }
            for (site, alts) in &p.sites {
                for a in alts {
                    assert!(p.site_prefix(a).is_some());
                    rows.push(format!(
                        "{site:?} {} {:?} {:?} {}",
                        a.source, a.from, a.choice, a.candidate
                    ));
                }
            }
            Ok(rows)
        })
    };
    let one = prepare(1)?;
    let four = prepare(4)?;
    assert_eq!(one.len(), four.len());
    for (i, (a, b)) in one.iter().zip(&four).enumerate() {
        assert_eq!(a, b, "row {i}");
    }
    Ok(())
}

#[test]
fn rv32_environment_is_disjoint_from_the_complete_ir_inventory() -> Result<(), String> {
    use isla_lib::{
        bitvector::b129::B129,
        ir::{Def, Name, Symtab, Ty},
        ir_lexer::new_ir_lexer,
        ir_parser::IrParser,
    };
    use sailspan::whole_model::{Isa, with_architecture};
    use std::collections::BTreeSet;
    let mut symbols = Symtab::new();
    let defs: Vec<Def<Name, B129>> = IrParser::new()
        .parse(
            &mut symbols,
            new_ir_lexer(include_str!("../model/rv32-xdp.ir")),
        )
        .map_err(|e| e.to_string())?;
    let declared = defs
        .iter()
        .filter_map(|d| match d {
            Def::Register(id, ..) => Some(symbols.to_str(*id)),
            _ => None,
        })
        .collect::<BTreeSet<_>>();
    for name in [
        "zxdp_access",
        "zxdp_lookup",
        "zxdp_lookup_hash",
        "zxdp_packet",
        "zxdp_stack",
        "zxdp_ctx_extra",
        "zxdp_map_values",
    ] {
        assert!(
            symbols.get(name).is_none(),
            "{name} survived in the ISA model"
        );
    }
    with_architecture(Isa::Rv32, |a| {
        let d = a.declarations();
        assert_eq!(
            declared,
            d.registers()
                .keys()
                .map(|id| d.names(d.model(), *id).unwrap().0)
                .collect()
        );
        assert!(
            d.environment()
                .keys()
                .all(|id| !d.registers().contains_key(id))
        );
        for (label, n, w) in [
            ("xdp_stack", 1024, 8),
            ("xdp_stack_initialized", 1024, 1),
            ("xdp_ctx_extra", 16, 8),
            ("xdp_packet", 8258, 8),
            ("xdp_rodata", 512, 8),
            ("xdp_map_values", 256, 64),
            ("xdp_map_present", 256, 1),
            ("xdp_map_keys", 256, 32),
        ] {
            let ty = d
                .environment()
                .iter()
                .find(|(id, _)| d.names(d.model(), **id).unwrap().1 == label)
                .unwrap()
                .1;
            assert!(
                matches!(ty,Ty::FixedVector(size,elem) if *size==n && matches!(**elem,Ty::Bits(width) if width==w)),
                "{label}"
            );
        }
        Ok(())
    })
}
