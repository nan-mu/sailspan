use object::{Architecture, BinaryFormat, Endianness, SectionKind, write::Object};
use sailspan::{
    checker::{CheckerReport, CheckerVerdict, check},
    whole_model::{Binding, Isa},
};

const MODEL: &str = include_str!("../model/checker.ir");

fn insn(code: u8, dst: u8, src: u8, off: i16, imm: i32) -> [u8; 8] {
    let [o0, o1] = off.to_le_bytes();
    let [i0, i1, i2, i3] = imm.to_le_bytes();
    [code, dst | src << 4, o0, o1, i0, i1, i2, i3]
}

fn run(insns: &[[u8; 8]]) -> CheckerReport {
    let mut object = Object::new(BinaryFormat::Elf, Architecture::Bpf, Endianness::Little);
    let section = object.add_section(vec![], b"xdp".to_vec(), SectionKind::Text);
    object.append_section_data(section, insns.as_flattened(), 8);
    check(
        MODEL,
        &object.write().unwrap(),
        &Binding::new(Isa::Ebpf, "xdp".into()),
        128,
    )
}

const PASS: [u8; 8] = [0xb7, 0, 0, 0, 2, 0, 0, 0];
const EXIT: [u8; 8] = [0x95, 0, 0, 0, 0, 0, 0, 0];

#[test]
fn xdp_packet_check_marks_existing_aliases_on_the_correct_edge() {
    // Each row independently identifies the edge that implies data + 2 <= end
    // and whether the edge in fact implies data + 2 < end.
    for (opcode, reverse, taken, strict) in [
        (0x2d, false, false, false),
        (0x3d, false, false, true),
        (0xad, false, true, true),
        (0xbd, false, true, false),
        (0x2d, true, true, true),
        (0x3d, true, true, false),
        (0xad, true, false, false),
        (0xbd, true, false, true),
    ] {
        let (dst, src) = if reverse { (3, 4) } else { (4, 3) };
        let mut words = vec![
            PASS,
            insn(0x61, 2, 1, 0, 0), // r2 = data
            insn(0x61, 3, 1, 4, 0), // r3 = data_end
            insn(0xbf, 4, 2, 0, 0), // r4 = r2
            insn(0x07, 4, 0, 0, 2), // r4 += 2
            insn(opcode, dst, src, 2, 0),
        ];
        let access = insn(0x71, 5, 2, if strict { 2 } else { 1 }, 0);
        if taken {
            words.extend([EXIT, EXIT, access, EXIT]);
        } else {
            words.extend([access, EXIT, EXIT]);
        }
        let report = run(&words);
        assert_eq!(report.verdict, CheckerVerdict::Accepted, "{report:#?}");
        let comparison = report
            .transitions
            .iter()
            .find(|step| step.slot == 5)
            .unwrap();
        let expected = if strict { 3 } else { 2 };
        let ranges = comparison
            .successors
            .iter()
            .map(|e| e.packet_range)
            .collect::<Vec<_>>();
        assert_eq!(
            ranges,
            if taken {
                vec![0, expected]
            } else {
                vec![expected, 0]
            }
        );
    }
}

#[test]
fn reloading_a_packet_pointer_does_not_inherit_an_old_bound() {
    let report = run(&[
        PASS,
        insn(0x61, 2, 1, 0, 0),
        insn(0x61, 3, 1, 4, 0),
        insn(0x07, 2, 0, 0, 1),
        insn(0x2d, 2, 3, 2, 0),
        insn(0x61, 4, 1, 0, 0),
        insn(0x71, 5, 4, 0, 0),
        EXIT,
    ]);
    assert_eq!(report.verdict, CheckerVerdict::Rejected, "{report:#?}");
    assert_eq!(report.transitions.last().unwrap().slot, 6);
    assert!(report.diagnostics[0].detail.contains("proven range"));
}

#[test]
fn stack_initialization_and_unknown_calls_have_distinct_results() {
    let read = insn(0x61, 0, 10, -4, 0);
    let checked = run(&[insn(0x62, 10, 0, -4, 2), read, EXIT]);
    assert_eq!(checked.verdict, CheckerVerdict::Accepted, "{checked:#?}");
    let rejected = run(&[read, EXIT]);
    assert_eq!(rejected.verdict, CheckerVerdict::Rejected, "{rejected:#?}");
    assert!(
        rejected.diagnostics[0]
            .detail
            .contains("uninitialized stack")
    );
    let unknown = run(&[insn(0x85, 0, 0, 0, 1), EXIT]);
    assert_eq!(unknown.verdict, CheckerVerdict::Undecided, "{unknown:#?}");
}

#[test]
fn strict_zero_offset_comparison_does_not_grant_packet_range() {
    let report = run(&[
        PASS,
        insn(0x61, 2, 1, 0, 0),
        insn(0x61, 3, 1, 4, 0),
        insn(0x3d, 2, 3, 1, 0),
        insn(0x71, 4, 2, 0, 0),
        EXIT,
    ]);
    assert_eq!(report.verdict, CheckerVerdict::Rejected, "{report:#?}");
}
