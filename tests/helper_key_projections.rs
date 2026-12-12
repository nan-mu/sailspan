use isla_lib::{
    primop_util::smt_value,
    smt::{SmtResult, smtlib::bits64},
    source_loc::SourceLoc,
};
use object::{
    Architecture, BinaryFormat, Endianness, RelocationFlags, SectionKind, SymbolFlags, SymbolKind,
    SymbolScope,
    elf::R_BPF_64_64,
    write::{Object, Relocation, Symbol, SymbolSection},
};
use sailspan::whole_model::{
    Limits,
    ebpf::LogicalObject,
    inference::{Arm, Expression as E, ObservationRef, analyze_xdp},
};
use std::ptr;

fn lookup_elf() -> Vec<u8> {
    // Two paths reach the same call. A partial store at the join and a full
    // overwrite after the call distinguish the key from both segment endpoints.
    let code = [
        0x0008_1071,           // r0 = ctx[8]
        0x1122_3344_fffc_0a62, // *(u32 *)(r10 - 4) = 0x11223344
        0x0001_0015,           // if r0 == 0 skip the next store
        0x5566_7788_fffc_0a62, // *(u32 *)(r10 - 4) = 0x55667788
        0x00aa_fffd_0a72,      // *(u8 *)(r10 - 3) = 0xaa
        0x1118,                // r1 = map (two slots)
        0,
        0xa2bf,                // r2 = r10
        0xffff_fffc_0000_0207, // r2 -= 4
        0x0001_0000_0085,      // map_lookup_elem
        0xdead_beef_fffc_0a62, // overwrite the key
        0x0002_0000_00b7,      // r0 = XDP_PASS
        0x95,
    ]
    .map(u64::to_le_bytes);
    let mut elf = Object::new(BinaryFormat::Elf, Architecture::Bpf, Endianness::Little);
    let text = elf.add_section(vec![], b"xdp".to_vec(), SectionKind::Text);
    elf.append_section_data(text, code.as_flattened(), 8);
    let maps = elf.add_section(vec![], b"maps".to_vec(), SectionKind::Data);
    let hash = [1, 4, 4, 1, 0].map(u32::to_le_bytes);
    elf.append_section_data(maps, hash.as_flattened(), 4);
    let map = elf.add_symbol(Symbol {
        name: b"M".to_vec(),
        value: 0,
        size: 20,
        kind: SymbolKind::Data,
        scope: SymbolScope::Linkage,
        weak: false,
        section: SymbolSection::Section(maps),
        flags: SymbolFlags::None,
    });
    elf.add_relocation(
        text,
        Relocation {
            offset: 5 * 8,
            symbol: map,
            addend: 0,
            flags: RelocationFlags::Elf {
                r_type: R_BPF_64_64,
            },
        },
    )
    .unwrap();
    elf.write().unwrap()
}

#[test]
fn helper_key_projections_follow_the_shared_request() {
    let limits = Limits {
        packet_capacity: 0,
        ..Limits::default()
    };
    let f = analyze_xdp(&lookup_elf(), &limits, None).unwrap().forest;
    assert!(f.pending.is_empty());
    let requests = f.query("helper_call");
    assert_eq!(requests.leaves.len(), 2);
    let lookups = f.query("map_lookup");
    assert_eq!(lookups.cases.len(), 2);
    let expr = |v| smt_value(v, SourceLoc::unknown()).unwrap();
    let mut keys = Vec::new();
    for cases in lookups.cases {
        let [a, b] = cases[..] else {
            panic!("expected a hit and a miss")
        };
        assert_ne!(
            f.observation(a).unwrap().fields["hit"],
            f.observation(b).unwrap().fields["hit"]
        );
        // Both results have the same helper request at event zero. Only one
        // owns the occurrence, independently of which result was visited first.
        let [first, second] = [a, b].map(|lookup| {
            assert!(f.helper_key_projections(lookup).is_empty());
            ObservationRef { event: 0, ..lookup }
        });
        let call = f.occurrence(first).unwrap();
        assert!(ptr::eq(call, f.occurrence(second).unwrap()));
        assert!(requests.leaves.contains(&call.reference));
        let projections = f.helper_key_projections(call.reference);
        let [projection] = projections else {
            panic!("expected one key read")
        };
        for slot in [first, second] {
            assert!(
                ptr::eq(f.helper_key_projections(slot), projections),
                "{slot:?}"
            );
            let reads = f.read_history(slot).unwrap();
            assert_eq!(reads.len(), 1);
            assert!(ptr::eq(reads[0].prefix, &*projection.relation.global));
        }

        let g = &projection.relation.global;
        let (map, key) = projection.logical_arguments();
        assert_eq!(expr(map), bits64(1, 64));
        assert_eq!(projection.read.key.object, LogicalObject::Stack);
        assert_eq!(projection.read.key.width, 4);
        let zero = E::Eq(expr(&g.original["ctx_8"]).into(), bits64(0, 8).into());
        let (expected, wrong_path) = match f.migration_history(first).unwrap()[0].edge.arm {
            Arm::Taken => (0x1122_aa44, E::Not(zero.into())),
            Arm::Fallthrough => (0x5566_aa88, zero),
            arm => panic!("unexpected direction {arm:?}"),
        };
        keys.push(expected);
        assert_eq!(expr(key), bits64(expected, 32));
        assert_eq!(g.check(&wrong_path).unwrap(), SmtResult::Unsat);

        // The read precedes the membership decision, so both outcomes must
        // remain possible in this exact checkpoint.
        let present = E::Eq(
            expr(&g.original["map_present_0"]).into(),
            bits64(1, 1).into(),
        );
        let matches = E::Eq(
            expr(&g.original["map_key_0"]).into(),
            bits64(expected, 32).into(),
        );
        let hit = E::And(present.into(), matches.into());
        assert_eq!(g.check(&hit).unwrap(), SmtResult::Sat);
        assert_eq!(g.check(&E::Not(hit.into())).unwrap(), SmtResult::Sat);
    }
    keys.sort_unstable();
    assert_eq!(keys, [0x1122_aa44, 0x5566_aa88]);
    assert!(
        f.helper_key_projections(ObservationRef {
            instance: f.instances.len(),
            event: 0
        })
        .is_empty()
    );
}
