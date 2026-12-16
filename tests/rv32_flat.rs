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
