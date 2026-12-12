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
fn equal_steps_and_execution_reserve_the_same_packet_extent() {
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
        let side = (ebpf::IR, elf.as_slice(), &binding, None);
        let proof = equal_ebpf_steps(side, side, &limits);
        let run = execute(ebpf::IR, &elf, &binding, &limits, None);
        if valid {
            assert_eq!(proof.unwrap().instructions, 2);
            let result = run.unwrap();
            assert!(result.obligations.is_empty());
            assert_eq!(result.paths.len(), 1);
        } else {
            let error = run.unwrap_err();
            assert!(error.contains("overlap"));
            assert_eq!(proof.unwrap_err(), error);
        }
    }
}

#[test]
fn ebpf_cannot_bind_a_native_image_base_or_dispatcher() {
    let elf = pass_elf();
    let good = Binding::new(Isa::Ebpf, "xdp".into());
    let limits = Limits::default();
    let left = (ebpf::IR, elf.as_slice(), &good, None);
    for (base, target) in [(0x8000, None), (0, Some(0)), (0, Some(0x8000))] {
        let mut binding = good.clone();
        binding.code_base = base;
        binding.lookup_target = target;
        let error = execute(ebpf::IR, &elf, &binding, &limits, None).unwrap_err();
        let right = (ebpf::IR, elf.as_slice(), &binding, None);
        assert_eq!(equal_ebpf_steps(left, right, &limits).unwrap_err(), error);
    }
}

const RET: [u8; 2] = 0x8082u16.to_le_bytes(); // c.jr ra
const RV32_END: u64 = 1 << 32;

fn rv32_map() -> (Binding, Limits) {
    let mut binding = Binding::new(Isa::Rv32, "0".into());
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
    for isa in [Isa::Ebpf, Isa::Rv32] {
        let mut binding = Binding::new(isa, "0".into());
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
    let loaded = checked_image(&image, &binding, &limits, Some(layout)).unwrap();
    assert!(loaded.zero_helper_calls.contains(&4));
    let mut missing: serde_json::Value = serde_json::from_str(layout).unwrap();
    missing["fixups"] = serde_json::json!([]);
    assert!(checked_image(&image, &binding, &limits, Some(&missing.to_string())).is_err());
}
