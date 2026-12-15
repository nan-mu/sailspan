use super::*;
use object::{Architecture, BinaryFormat, Endianness, SectionKind, write::Object};

fn pass_elf() -> Vec<u8> {
    let mut elf = Object::new(BinaryFormat::Elf, Architecture::Bpf, Endianness::Little);
    let code = elf.add_section(vec![], b"xdp".to_vec(), SectionKind::Text);
    let words = [0x0000_0002_0000_00b7u64, 0x95]; // r0 = XDP_PASS; exit
    elf.append_section_data(code, words.map(u64::to_le_bytes).as_flattened(), 8);
    elf.write().unwrap()
}

#[test]
fn native_loader_reserves_the_full_packet_extent() {
    let elf = pass_elf();
    for (capacity, ctx_base, valid) in [
        (0, 0x1fff, false),
        (1, 0x1010, false),
        (1, 0x2000, true),
        (4097, 0x2000, false),
        (4097, 0x2001, true),
    ] {
        let mut binding = Binding::new(Isa::Ebpf, "xdp".into());
        binding.ctx_base = ctx_base;
        let limits = Limits {
            packet_capacity: capacity,
            ..Limits::default()
        };
        let loaded = checked_image(&elf, &binding, &limits, None);
        if valid {
            assert_eq!(loaded.unwrap().instructions.len(), 2);
        } else {
            assert!(matches!(loaded,Err(e) if e.contains("overlap")));
        }
    }
}

#[test]
fn ebpf_cannot_bind_a_native_image_base_or_dispatcher() {
    let elf = pass_elf();
    let good = Binding::new(Isa::Ebpf, "xdp".into());
    let limits = Limits::default();
    assert!(checked_image(&elf, &good, &limits, None).is_ok());
    for (base, target) in [(0x8000, None), (0, Some(0)), (0, Some(0x8000))] {
        let mut binding = good.clone();
        binding.code_base = base;
        binding.lookup_target = target;
        assert!(checked_image(&elf, &binding, &limits, None).is_err());
    }
}

const RET: [u8; 2] = 0x8082u16.to_le_bytes(); // c.jr ra
const RV32_END: u64 = 1 << 32;

fn rv32_map() -> (Binding, Limits) {
    let mut binding = Binding::rv32_raw("0".into(), Rv32Format::Imc);
    binding.map = Some(MapBinding {
        symbol: Some("entries".into()),
        handle: 0x8000,
        values_base: 0x9000,
    });
    let limits = Limits {
        map: Some(MapContract {
            id: 1,
            kind: MapKind::Array,
            entries: 1,
            value_bytes: 8,
        }),
        ..Limits::default()
    };
    (binding, limits)
}

#[test]
fn rv32_last_byte_is_addressable_but_entry_pointers_must_fit() {
    let (mut binding, mut limits) = rv32_map();
    binding.ctx_base = RV32_END - 16;
    checked_image(&RET, &binding, &limits, None).unwrap();
    binding.ctx_base += 1;
    assert!(checked_image(&RET, &binding, &limits, None).is_err());
    binding.ctx_base = ctx_base();
    binding.stack_top = RV32_END;
    assert!(checked_image(&RET, &binding, &limits, None).is_err());
    binding.stack_top = stack_top();
    binding.map.as_mut().unwrap().values_base = RV32_END - 8;
    checked_image(&RET, &binding, &limits, None).unwrap();
    // Even four-byte values occupy slots at an eight-byte stride.
    limits.map.as_mut().unwrap().value_bytes = 4;
    limits.map.as_mut().unwrap().entries = 2;
    assert!(checked_image(&RET, &binding, &limits, None).is_err());
    binding.map.as_mut().unwrap().values_base = RV32_END - 16;
    checked_image(&RET, &binding, &limits, None).unwrap();
    binding.map.as_mut().unwrap().handle = RV32_END;
    assert!(checked_image(&RET, &binding, &limits, None).is_err());
}

#[test]
fn packet_reservation_and_context_data_end_have_distinct_bounds() {
    for mut binding in [
        Binding::new(Isa::Ebpf, "0".into()),
        Binding::rv32_raw("0".into(), Rv32Format::Imc),
    ] {
        binding.packet_base = RV32_END - 4096;
        let mut limits = Limits {
            packet_capacity: 4095,
            ..Limits::default()
        };
        validate_binding(&binding, &limits, RET.len()).unwrap();
        limits.packet_capacity = 4096;
        assert!(validate_binding(&binding, &limits, RET.len()).is_err());
        limits.packet_capacity = 1;
        binding.packet_base += 1;
        assert!(validate_binding(&binding, &limits, RET.len()).is_err());
    }
}

#[test]
fn ebpf_stack_reserves_both_frames_and_keeps_64_bit_addresses() {
    let mut binding = Binding::new(Isa::Ebpf, "xdp".into());
    let limits = Limits::default();
    for top in [1023, 1024, 0x240f] {
        binding.stack_top = top;
        assert!(validate_binding(&binding, &limits, 0).is_err());
    }
    binding.stack_top = 0x2410;
    validate_binding(&binding, &limits, 0).unwrap();
    binding.ctx_base += RV32_END;
    binding.stack_top += RV32_END;
    validate_binding(&binding, &limits, 0).unwrap();
}

#[test]
fn rv32_code_and_helper_respect_object_edges_and_return_sentinel() {
    let (mut binding, limits) = rv32_map();
    // A two-byte image can end at the packet base or the return sentinel.
    for base in [0xffe, 0x2010, 0x9008, 0xffff_fffc] {
        binding.code_base = base;
        checked_image(&RET, &binding, &limits, None).unwrap();
    }
    for address in [
        0x1010,
        0x200e,
        0x3c00,
        0x9006,
        0xffff_fffe,
        RV32_END,
        u64::MAX,
    ] {
        binding.code_base = address;
        assert!(checked_image(&RET, &binding, &limits, None).is_err());
        binding.code_base = 0;
        binding.lookup_target = Some(address);
        assert!(checked_image(&RET, &binding, &limits, None).is_err());
        binding.lookup_target = None;
    }
}

#[test]
fn rv32_raw_code_and_dispatcher_cannot_double_as_map_handles() {
    let (mut binding, limits) = rv32_map();
    binding.code_base = 0x8000;
    assert!(checked_image(&RET, &binding, &limits, None).is_err());
    binding.code_base -= 2;
    binding.lookup_target = Some(0x8000);
    assert!(checked_image(&RET, &binding, &limits, None).is_err());
    binding.lookup_target = Some(0x8002);
    checked_image(&RET, &binding, &limits, None).unwrap();
}

#[test]
fn portable_map_placeholder_and_relocated_zero_dispatcher_remain_valid() {
    let (mut binding, limits) = rv32_map();
    binding.map.as_mut().unwrap().handle = 8;
    binding.lookup_target = Some(0);
    let mut image = [0; 24];
    // lui t1,0; jalr ra,0(t1)
    image[..8].copy_from_slice(&0x0003_00e7_0000_0337u64.to_le_bytes());
    let layout = r#"{
        "schema":"libbpf-mcu.portable-image.v1","program":"test","mode":"jit",
        "base":0,"entry_offset":0,"alignment":4,
        "regions":[
            {"name":"text","kind":"code","offset":0,"size":8,"alignment":4},
            {"name":"maps","kind":"maps","offset":8,"size":16,"alignment":4}
        ],
        "maps":[{"name":"entries","map_type":2,"len":1,"offset":8,
                 "placeholder_bytes":16,"value_layout":[64]}],
        "fixups":[{"offset":0,"kind":"call-abs","target":"helper_dispatcher","addend":0}]
    }"#;
    binding.rv32 = Some(Rv32Input::Jit {
        format: Rv32Format::Im,
        image_sha256: format!("{:x}", Sha256::digest(image)),
        layout_sha256: format!("{:x}", Sha256::digest(layout.as_bytes())),
        internal_jumps: Vec::new(),
    });
    let loaded = checked_image(&image, &binding, &limits, Some(layout)).unwrap();
    assert!(loaded.zero_helper_calls.contains(&4));
    let mut missing: serde_json::Value = serde_json::from_str(layout).unwrap();
    missing["fixups"] = serde_json::json!([]);
    let missing = missing.to_string();
    if let Some(Rv32Input::Jit { layout_sha256, .. }) = &mut binding.rv32 {
        *layout_sha256 = format!("{:x}", Sha256::digest(missing.as_bytes()));
    }
    assert!(
        matches!(checked_image(&image, &binding, &limits, Some(&missing)),
        Err(e) if e.contains("validated dispatcher relocation"))
    );
}

mod relocation {
    use super::*;
    use crate::whole_model::inference::analyze_xdp;
    use object::{
        Architecture, BinaryFormat, Endianness, RelocationFlags, SectionKind,
        elf::R_BPF_64_64,
        write::{Object, Relocation},
    };

    // Both LDDWs load the same address after linking. Move the only relocation
    // between r2 and r3 so both images still have the same read-only object.
    fn read_only_elf(relocate_r2: bool) -> Vec<u8> {
        let mut elf = Object::new(BinaryFormat::Elf, Architecture::Bpf, Endianness::Little);
        let code = elf.add_section(vec![], b"xdp".to_vec(), SectionKind::Text);
        let data = elf.add_section(vec![], b".rodata".to_vec(), SectionKind::ReadOnlyData);
        elf.append_section_data(data, &[2], 1);
        let symbol = elf.section_symbol(data);
        // LDDW r2, LDDW r3, r0 = *(u8 *)(r2 + 0), EXIT.
        let mut words = [0x0218u64, 0, 0x0318, 0, 0x2071, 0x95];
        let (offset, literal_slot) = if relocate_r2 { (0, 2) } else { (16, 0) };
        // The automatic binding places the read-only object above the packet.
        words[literal_slot] |= (0x10000u64 + MAX_PACKET_LENGTH as u64).next_multiple_of(8) << 32;
        elf.append_section_data(code, words.map(u64::to_le_bytes).as_flattened(), 8);
        elf.add_relocation(
            code,
            Relocation {
                offset,
                symbol,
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
    fn equal_linked_words_do_not_turn_a_scalar_into_a_read_only_pointer() {
        let limits = Limits {
            packet_capacity: 0,
            ..Limits::default()
        };
        let pointer = read_only_elf(true);
        let scalar = read_only_elf(false);
        let binding = ebpf::xdp_binding(&pointer).unwrap().0;
        let words = |b: &[u8]| {
            checked_image(b, &binding, &limits, None)
                .unwrap()
                .instructions
                .into_values()
                .map(|i| (i.word, i.extra))
                .collect::<Vec<_>>()
        };
        assert_eq!(words(&pointer), words(&scalar));
        let loaded = analyze_xdp(&pointer, &limits, None).unwrap();
        assert!(loaded.pending.is_empty() && loaded.faults.is_empty());
        use crate::whole_model::inference::Expression as E;
        use isla_lib::{
            primop_util::smt_value,
            smt::{SmtResult, smtlib::bits64},
            source_loc::SourceLoc,
        };
        let refused = analyze_xdp(&scalar, &limits, None).unwrap();
        for (kind, field, width) in [("rodata_read", "value", 8), ("finish", "action", 64)] {
            let tree = loaded.forest.query(kind).expect("confirmed observation");
            assert_eq!(tree.references().count(), 1);
            let event = loaded
                .forest
                .occurrence(tree.references().next().unwrap())
                .unwrap();
            let value = smt_value(&event.event.fields[field], SourceLoc::unknown()).unwrap();
            let guard = &event.relation.global;
            assert_eq!(guard.check(&E::Bool(true)).unwrap(), SmtResult::Sat);
            let wrong = E::Not(E::Eq(value.into(), bits64(2, width).into()).into());
            assert_eq!(guard.check(&wrong).unwrap(), SmtResult::Unsat);
            assert!(refused.forest.query(kind).is_none());
            let sites = refused
                .forest
                .program
                .sites
                .keys()
                .filter(|k| k.kind == kind)
                .collect::<Vec<_>>();
            assert_eq!(sites.len(), 1);
            assert_eq!(refused.forest.pending_for(*sites[0]), refused.pending);
            assert!(!refused.trees.contains_key(sites[0]));
        }
        assert!(
            refused
                .forest
                .pending
                .iter()
                .any(|p| p.detail.contains("no XDP pointer provenance for r2"))
        );
    }
}
