use object::{Architecture, BinaryFormat, Endianness, SectionKind, write::Object};
use sailspan::whole_model::{self, Binding, Isa, Limits};

#[test]
fn reserved_bpf_operands_leave_an_obligation() {
    let test_cases = [
        // Each legal instruction is paired with the index of a reserved byte.
        ("immediate mov", [0xb7, 0, 0, 0, 2, 0, 0, 0], 1, 0x10),
        ("register mov", [0xbf, 0, 0, 0, 0, 0, 0, 0], 4, 1),
        ("negate", [0x87, 0, 0, 0, 0, 0, 0, 0], 4, 1),
        ("load context", [0x61, 0x10, 0, 0, 0, 0, 0, 0], 4, 1),
        ("store immediate", [0x62, 10, 252, 255, 0, 0, 0, 0], 1, 0x10),
        ("store register", [0x63, 10, 252, 255, 0, 0, 0, 0], 4, 1),
        ("short jump", [0x05, 0, 0, 0, 0, 0, 0, 0], 4, 1),
        ("long jump", [0x06, 0, 0, 0, 0, 0, 0, 0], 2, 1),
        ("register comparison", [0x1d, 0, 0, 0, 0, 0, 0, 0], 4, 1),
    ];
    for (name, canonical, index, reserved) in test_cases {
        for invalid in [false, true] {
            let mut instruction = canonical;
            if invalid {
                instruction[index] |= reserved;
            }
            let mut elf = Object::new(BinaryFormat::Elf, Architecture::Bpf, Endianness::Little);
            let section = elf.add_section(vec![], b"xdp".to_vec(), SectionKind::Text);
            let words = [instruction, [0x95, 0, 0, 0, 0, 0, 0, 0]];
            elf.append_section_data(section, words.as_flattened(), 8);
            let result = whole_model::execute(
                include_str!("../model/xdp.ir"),
                &elf.write().unwrap(),
                &Binding::new(Isa::Ebpf, "xdp".into()),
                &Limits {
                    packet_capacity: 0,
                    ..Default::default()
                },
                None,
            )
            .unwrap();
            assert_eq!(result.paths.is_empty(), invalid, "{name}: {result:?}");
            assert_eq!(
                result.obligations.is_empty(),
                !invalid,
                "{name}: {result:?}"
            );
        }
    }
}
