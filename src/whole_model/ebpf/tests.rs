use super::*;
use crate::{
    equivalence::{Contract, Verdict, verify_with_replay},
    relation::{Relation, tests::solve_path, value_expr},
    whole_model::{execute_with_pins, inputs},
};
use object::{Architecture, BinaryFormat, Endianness, SectionKind};
use std::fmt::Write;

fn logical_scope(relation: &Relation, limits: &Limits) -> Relation {
    let mut relation = relation.clone();
    for input in inputs(limits) {
        if let Some(symbol) = relation.inputs.get(&input.name)
            && symbol != &input.name
        {
            writeln!(
                relation.smtlib,
                "(define-fun {} () (_ BitVec {}) {symbol})",
                input.name, input.width
            )
            .unwrap();
        }
    }
    relation
}

fn ebpf_object(
    instructions: &[(u8, u8, i16, i32)],
) -> (object::write::Object<'static>, object::write::SectionId) {
    let mut object =
        object::write::Object::new(BinaryFormat::Elf, Architecture::Bpf, Endianness::Little);
    let section = object.add_section(Vec::new(), b"xdp".to_vec(), SectionKind::Text);
    let bytes: Vec<_> = instructions
        .iter()
        .flat_map(|&(opcode, registers, offset, immediate)| {
            let [a, b] = offset.to_le_bytes();
            let [c, d, e, f] = immediate.to_le_bytes();
            [opcode, registers, a, b, c, d, e, f]
        })
        .collect();
    object.append_section_data(section, &bytes, 8);
    (object, section)
}

pub(crate) fn elf(instructions: &[(u8, u8, i16, i32)]) -> Vec<u8> {
    ebpf_object(instructions).0.write().unwrap()
}

fn proves(relation: &Relation, equation: String) {
    assert_eq!(
        solve_path(relation, &[format!("(not {equation})")]),
        "unsat",
        "{equation}"
    );
}

fn compare_original(
    machine: &[u8],
    limits: &Limits,
    pins: &BTreeMap<String, u64>,
    typed: &TypedExecution,
) {
    let (binding, map) = xdp_binding(machine).unwrap();
    let mut limits = limits.clone();
    limits.map = map;
    let original = execute_with_pins(IR, machine, &binding, &limits, Some(pins), None).unwrap();
    let vocabulary = inputs(&limits);
    let mut conditions = vec![format!(
        "(bvule packet_length (_ bv{} 64))",
        limits.packet_capacity
    )];
    if let Some(map) = &limits.map {
        conditions.push(map.predicate());
    }
    conditions.extend(vocabulary.iter().filter_map(|input| {
        pins.get(&input.name)
            .map(|value| format!("(= {} (_ bv{value} {}))", input.name, input.width))
    }));
    let contract = Contract {
        inputs: vocabulary,
        predicate: format!("(and {})", conditions.join(" ")),
    };
    let report = verify_with_replay(&contract, &original, &typed.execution, |_| {
        Err("differential found a potential counterexample".into())
    });
    assert!(matches!(report.verdict, Verdict::Equivalent), "{report:?}");

    use crate::whole_model::{
        ExecutionProfile, execute_for, execute_typed_recording, verify::packet_delivery,
    };
    let original = execute_for(
        IR,
        machine,
        &binding,
        &limits,
        Some(pins),
        None,
        ExecutionProfile::PacketDelivery,
    )
    .unwrap();
    let (transformed, _) =
        execute_typed_recording(machine, &binding, &limits, Some(pins), true).unwrap();
    let offsets = packet_delivery::changed_offsets(&original, &transformed);
    let report = verify_with_replay(
        &contract,
        &packet_delivery::project(&original, true, Some(&offsets)),
        &packet_delivery::project(&transformed, true, Some(&offsets)),
        |_| Err("terminal state comparison found a potential counterexample".into()),
    );
    assert!(matches!(report.verdict, Verdict::Equivalent), "{report:?}");
}

pub(crate) const INFERENCE_STAGES_ELF: &[u8] =
    include_bytes!("../../../tests/fixtures/upstream_xdp/inference_stages.o");

#[test]
fn uninitialized_stack_fault_matches_raw_sail_in_both_directions() {
    let load = (0x61, 0xa0, -4, 0);
    let exit = (0x95, 0, 0, 0);
    let limits = Limits {
        packet_capacity: 1,
        ..Limits::default()
    };
    let pins = BTreeMap::new();
    for (prefix, kind) in [
        (None, "runtime_uninitialized_stack"),
        (Some((0x72, 0x0a, -4, 7)), "runtime_uninitialized_stack"),
        (Some((0x62, 0x0a, -4, 7)), "finish"),
    ] {
        let machine = elf(&prefix.into_iter().chain([load, exit]).collect::<Vec<_>>());
        let typed = execute_xdp(&machine, &limits, Some(&pins)).unwrap();
        let [path] = typed.execution.paths.as_slice() else {
            panic!("{:#?}", typed.execution);
        };
        let [terminal] = path.observations.as_slice() else {
            panic!("{:#?}", path.observations);
        };
        assert_eq!(terminal.kind, kind);
        if kind == "finish" {
            proves(
                &path.relation,
                format!("(= {} (_ bv7 64))", terminal.fields["action"]),
            );
        } else {
            proves(
                &path.relation,
                format!("(= {} (_ bv4 8))", terminal.fields["width"]),
            );
            proves(
                &path.relation,
                format!(
                    "(= {} (_ bv{} 64))",
                    terminal.fields["offset"],
                    (-4i64) as u64
                ),
            );
        }
        compare_original(&machine, &limits, &pins, &typed);
    }

    let conditional = elf(&[
        (0x61, 0x16, 0, 0),
        (0x61, 0x17, 4, 0),
        (0xbf, 0x62, 0, 0),
        (0x07, 0x02, 0, 1),
        (0xb7, 0, 0, 0),
        (0x2d, 0x72, 4, 0), // short packet returns zero
        (0x71, 0x63, 0, 0),
        (0x15, 0x03, 1, 0), // packet[0] == 0 leaves the stack uninitialized
        (0x62, 0x0a, -4, 7),
        load,
        exit,
    ]);
    let pins = BTreeMap::from([("packet_length".into(), 1)]);
    let typed = execute_xdp(&conditional, &limits, Some(&pins)).unwrap();
    assert_eq!(typed.execution.paths.len(), 2);
    for path in &typed.execution.paths {
        let zero = "(= packet_0 #x00)";
        let terminal = path.observations.last().unwrap();
        let condition = match terminal.kind.as_str() {
            "runtime_uninitialized_stack" => zero.to_owned(),
            "finish" => format!(
                "(and (not {zero}) (= {} (_ bv7 64)))",
                terminal.fields["action"]
            ),
            kind => panic!("unexpected stack outcome {kind}"),
        };
        proves(&logical_scope(&path.relation, &limits), condition);
    }
    compare_original(&conditional, &limits, &pins, &typed);
}

#[test]
fn linked_read_only_operand_matches_the_raw_sail_execution() {
    let machine = INFERENCE_STAGES_ELF;
    let limits = Limits {
        packet_capacity: 10,
        ..Limits::default()
    };
    for (length, rounds) in [(9, 1), (10, 0), (10, 1), (10, 2), (10, 3)] {
        let pins = BTreeMap::from([
            ("packet_length".into(), length),
            ("packet_0".into(), rounds),
            ("packet_8".into(), 5),
            ("packet_9".into(), 7),
        ]);
        let typed = execute_xdp(machine, &limits, Some(&pins)).unwrap();
        assert!(typed.execution.obligations.is_empty());
        let [accesses] = typed.accesses.as_slice() else {
            panic!("expected one completed path for length {length}, rounds {rounds}");
        };
        let read_only: Vec<_> = accesses
            .iter()
            .filter(|access| access.object == ObjectId::ReadOnly)
            .collect();
        if length < 10 {
            assert!(read_only.is_empty());
        } else {
            let [read] = read_only.as_slice() else {
                panic!("expected one read-only access for rounds {rounds}");
            };
            assert_eq!(read.instruction, 72);
            assert_eq!(read.constant_offset, 1);
            assert_eq!(read.rule.direction, Direction::Read);
            assert_eq!(read.rule.width, 1);
            assert_eq!(
                read.data.as_ref().and_then(super::super::as_u64),
                Some(0x83)
            );
            assert!(matches!(
                read.origin.as_ref(),
                PointerOrigin::ReadOnlyRelocation { instruction: 56 }
            ));
        }
        compare_original(machine, &limits, &pins, &typed);
    }
}

pub(crate) fn same_store_elf() -> Vec<u8> {
    elf(&[
        (0x61, 0x16, 0, 0), // r6 = ctx->data
        (0x61, 0x17, 4, 0), // r7 = ctx->data_end
        (0xbf, 0x62, 0, 0),
        (0x07, 0x02, 0, 1),
        (0x2d, 0x72, 6, 0), // if data + 1 > end, return
        (0x71, 0x63, 0, 0), // r3 = packet[0]
        (0xbf, 0xa4, 0, 0),
        (0x07, 0x04, 0, -1), // r4 = stack - 1
        (0x15, 0x03, 1, 0),  // if r3 == 0, keep the stack pointer
        (0xbf, 0x64, 0, 0),  // r4 = packet
        (0x72, 0x04, 0, 7),  // *(u8 *)r4 = 7
        (0xb7, 0, 0, 2),
        (0x95, 0, 0, 0),
    ])
}

#[test]
fn same_store_uses_the_arriving_packet_or_stack_pointer() {
    let machine = same_store_elf();
    let limits = Limits {
        packet_capacity: 1,
        ..Limits::default()
    };
    let pins = BTreeMap::from([("packet_length".into(), 1)]);
    let typed = execute_xdp(&machine, &limits, Some(&pins)).unwrap();
    assert!(
        typed.execution.obligations.is_empty(),
        "{:?}",
        typed.execution.obligations
    );
    assert_eq!(typed.execution.paths.len(), 2);
    let mut store_locations = Vec::new();
    for (path, accesses) in typed.execution.paths.iter().zip(&typed.accesses) {
        let relation = logical_scope(&path.relation, &limits);
        let stores: Vec<_> = accesses
            .iter()
            .filter(|access| access.rule.direction == Direction::Write)
            .collect();
        let [store] = stores.as_slice() else {
            panic!("{stores:?}")
        };
        store_locations.push((store.instruction, store.file_offset));
        assert_eq!(store.rule.width, 1);
        let packet_writes = path
            .observations
            .iter()
            .filter(|event| event.kind == "packet_write")
            .count();
        let offset = match (store.object, store.origin.as_ref()) {
            (ObjectId::Stack, PointerOrigin::EntryRegister(10)) => {
                assert_eq!(packet_writes, 0);
                proves(&relation, "(= packet_0 #x00)".into());
                -1i64
            }
            (
                ObjectId::Packet,
                PointerOrigin::ContextField {
                    instruction: 0,
                    offset: 0,
                },
            ) => {
                assert_eq!(packet_writes, 1);
                proves(&relation, "(distinct packet_0 #x00)".into());
                0
            }
            _ => panic!("{store:?}"),
        };
        assert_eq!(store.constant_offset, offset);
        proves(
            &path.relation,
            format!(
                "(= {} (_ bv{} 64))",
                value_expr(&store.offset).unwrap(),
                offset as u64
            ),
        );
        proves(
            &path.relation,
            format!(
                "(= {} (_ bv7 64))",
                value_expr(store.data.as_ref().unwrap()).unwrap()
            ),
        );
    }
    assert_eq!(store_locations[0], store_locations[1]);
    assert_eq!(store_locations[0].0, 80);
    compare_original(&machine, &limits, &pins, &typed);
}

pub(crate) fn dynamic_offset_elf() -> Vec<u8> {
    elf(&[
        (0x61, 0x16, 0, 0),
        (0x61, 0x17, 4, 0),
        (0xbf, 0x63, 0, 0),
        (0x07, 0x03, 0, 10),
        (0x2d, 0x73, 5, 0),
        (0x71, 0x62, 0, 0), // r2 = packet[0]
        (0x57, 0x02, 0, 1), // r2 &= 1
        (0x0f, 0x26, 0, 0), // r6 += r2
        (0x71, 0x60, 8, 0), // r0 = *(u8 *)(r6 + 8)
        (0x95, 0, 0, 0),
        (0xb7, 0, 0, 2),
        (0x95, 0, 0, 0),
    ])
}

#[test]
fn variable_packet_offset_keeps_the_index_and_both_possible_bytes() {
    let machine = dynamic_offset_elf();
    let limits = Limits {
        packet_capacity: 16,
        ..Limits::default()
    };
    let pins = BTreeMap::from([("packet_length".into(), 16)]);
    let typed = execute_xdp(&machine, &limits, Some(&pins)).unwrap();
    assert!(
        typed.execution.obligations.is_empty(),
        "{:?}",
        typed.execution.obligations
    );
    let [path] = typed.execution.paths.as_slice() else {
        panic!("{:?}", typed.execution.paths)
    };
    let relation = logical_scope(&path.relation, &limits);
    let read = typed.accesses[0]
        .iter()
        .find(|access| access.instruction == 64)
        .unwrap();
    assert_eq!(read.object, ObjectId::Packet);
    assert_eq!(read.constant_offset, 8);
    let [term] = read.variable_offset.as_slice() else {
        panic!("{read:?}")
    };
    assert_eq!(
        (term.instruction, term.register, term.subtract),
        (56, 2, false)
    );
    let index = "((_ zero_extend 56) (bvand packet_0 #x01))";
    proves(
        &relation,
        format!("(= {} {index})", value_expr(&term.operand).unwrap()),
    );
    proves(
        &relation,
        format!(
            "(= {} (bvadd (_ bv8 64) {index}))",
            value_expr(&read.offset).unwrap()
        ),
    );
    for (bit, selected, unused) in [(0, 8, 9), (1, 9, 8)] {
        let expected = format!("((_ zero_extend 56) packet_{selected})");
        let action = &path.observations.last().unwrap().fields["action"];
        let read_data = value_expr(read.data.as_ref().unwrap()).unwrap();
        proves(
            &relation,
            format!(
                "(=> (= (bvand packet_0 #x01) #x0{bit}) (and (= {read_data} {expected}) (= {action} {expected})))"
            ),
        );
        assert_eq!(
            solve_path(
                &relation,
                &[
                    format!("(= (bvand packet_0 #x01) #x0{bit})"),
                    format!("(distinct packet_{selected} packet_{unused})"),
                    format!("(distinct {action} ((_ zero_extend 56) packet_{unused}))"),
                ]
            ),
            "sat"
        );
    }
    compare_original(&machine, &limits, &pins, &typed);
}

pub(crate) fn map_lookup_elf() -> Vec<u8> {
    map_lookup_elf_with_observations(false, false)
}

pub(crate) fn map_lookup_elf_with_observations(prefix_write: bool, post_move: bool) -> Vec<u8> {
    let mut instructions = vec![
        (0x61, 0x16, 0, 0), // r6 = ctx->data
        (0x61, 0x17, 4, 0), // r7 = ctx->data_end
        (0xbf, 0x62, 0, 0),
        (0x07, 0x02, 0, 4),
        (0xb7, 0, 0, 0), // default return on short packet
        (0x2d, 0x72, 6, 0),
        (0xbf, 0x62, 0, 0), // fixed packet key address
        (0x18, 0x01, 0, 0), // relocated map handle
        (0, 0, 0, 0),       // LDDW continuation
        (0x85, 0, 0, 1),    // bpf_map_lookup_elem
        (0x15, 0, 1, 0),
        (0x61, 0, 0, 0),
        (0x95, 0, 0, 0),
    ];
    if post_move {
        instructions[5].2 += 1;
        instructions.insert(10, (0xb7, 0x08, 0, 41));
    }
    if prefix_write {
        instructions[5].2 += 1;
        instructions.insert(6, (0x72, 0x06, 0, 0x33));
    }
    map_elf(&instructions, 7 + u64::from(prefix_write))
}

pub(crate) fn stack_key_elf(store: Option<u8>) -> Vec<u8> {
    stack_key_program(store, None)
}

pub(crate) fn stack_key_overwrite_elf(check_null: bool) -> Vec<u8> {
    stack_key_program(Some(0x63), Some(check_null))
}

fn stack_key_program(store: Option<u8>, overwrite: Option<bool>) -> Vec<u8> {
    let mut instructions = vec![
        (0x61, 0x16, 0, 0),  // r6 = ctx->data
        (0x61, 0x17, 4, 0),  // r7 = ctx->data_end
        (0xbf, 0x60, 0, 0),  // r0 = r6
        (0x07, 0x00, 0, 1),  // r0++
        (0x2d, 0x70, 0, 0),  // skip body if short
        (0x71, 0x68, 0, 0),  // r8 = packet[0]
        (0x04, 0x08, 0, 1),  // w8++
        (0xbf, 0xa2, 0, 0),  // r2 = r10
        (0x07, 0x02, 0, -4), // r2 -= 4
    ];
    if let Some(opcode) = store {
        instructions.push((opcode, 0x82, 0, 0));
    }
    if overwrite.is_some() {
        instructions.push((0x72, 0x02, 1, 0x12));
    }
    instructions.push((0x72, 0x06, 0, 0x33)); // mutate packet after the load
    let lddw = instructions.len();
    instructions.extend([(0x18, 0x01, 0, 0), (0, 0, 0, 0), (0x85, 0, 0, 1)]);
    if let Some(check_null) = overwrite {
        instructions.extend([
            if check_null {
                (0x15, 0, 2, 0)
            } else {
                (0xb7, 0x03, 0, 0)
            },
            (0x62, 0x0a, -4, 0x00200400), // reuse the stack buffer
            (0x61, 0x09, 0, 0),           // r9 = *(u32 *)r0, using the lookup's saved key
        ]);
    }
    instructions.extend([(0xb7, 0, 0, 2), (0x95, 0, 0, 0)]);
    instructions[4].2 = (instructions.len() - 7) as i16;
    map_elf(&instructions, lddw as u64)
}

fn map_elf(instructions: &[(u8, u8, i16, i32)], lddw: u64) -> Vec<u8> {
    use object::{
        RelocationFlags, SymbolFlags, SymbolKind, SymbolScope,
        write::{Relocation, Symbol, SymbolSection},
    };

    let (mut object, xdp) = ebpf_object(instructions);
    let maps = object.add_section(Vec::new(), b"maps".to_vec(), SectionKind::Data);
    let shape: Vec<_> = [1u32, 4, 4, 2]
        .into_iter()
        .flat_map(u32::to_le_bytes)
        .collect();
    object.append_section_data(maps, &shape, 4);
    let map = object.add_symbol(Symbol {
        name: b"by_packet_key".to_vec(),
        value: 0,
        size: shape.len() as u64,
        kind: SymbolKind::Data,
        scope: SymbolScope::Linkage,
        weak: false,
        section: SymbolSection::Section(maps),
        flags: SymbolFlags::None,
    });
    object
        .add_relocation(
            xdp,
            Relocation {
                offset: lddw * 8,
                symbol: map,
                addend: 0,
                flags: RelocationFlags::Elf {
                    r_type: object::elf::R_BPF_64_64,
                },
            },
        )
        .unwrap();
    object.write().unwrap()
}

#[test]
fn fixed_packet_slice_supplies_a_symbolic_hash_key() {
    let machine = map_lookup_elf();
    let limits = Limits {
        packet_capacity: 4,
        ..Limits::default()
    };
    let pins = BTreeMap::from([("packet_length".into(), 4)]);
    let typed = execute_xdp(&machine, &limits, Some(&pins)).unwrap();
    assert!(typed.execution.obligations.is_empty());
    assert_eq!(typed.execution.paths.len(), 2);
    let (_, map) = xdp_binding(&machine).unwrap();
    let scope_limits = Limits {
        map,
        ..limits.clone()
    };
    let key = "(concat packet_3 (concat packet_2 (concat packet_1 packet_0)))";
    let mut value_reads = 0;
    for (path, accesses) in typed.execution.paths.iter().zip(&typed.accesses) {
        let relation = logical_scope(&path.relation, &scope_limits);
        let lookup = accesses
            .iter()
            .find(|access| access.rule.direction == Direction::LookupKey)
            .unwrap();
        assert_eq!(lookup.instruction, 9 * 8);
        assert_eq!(lookup.object, ObjectId::Packet);
        assert_eq!(lookup.rule.width, 4);
        assert_eq!(lookup.constant_offset, 0);
        assert!(lookup.variable_offset.is_empty());
        proves(
            &relation,
            format!(
                "(= {} {key})",
                value_expr(lookup.key.as_ref().unwrap()).unwrap()
            ),
        );
        if let Some(read) = accesses.iter().find(|access| access.instruction == 11 * 8) {
            value_reads += 1;
            assert!(matches!(read.object, ObjectId::MapValue(_)));
            assert!(matches!(
                read.origin.as_ref(),
                PointerOrigin::Lookup {
                    instruction: 72,
                    ..
                }
            ));
            proves(
                &relation,
                format!(
                    "(= {} {key})",
                    value_expr(read.key.as_ref().unwrap()).unwrap()
                ),
            );
        }
    }
    assert_eq!(value_reads, 1);
    compare_original(&machine, &limits, &pins, &typed);
}

pub(crate) fn xpost_objects() -> [(&'static str, &'static [u8], usize); 3] {
    [
        (
            "just_tx",
            include_bytes!("../../../tests/fixtures/xdp/v0.1.3/just_tx/objects/just_tx_bpf.o"),
            12,
        ),
        (
            "case_mark",
            include_bytes!("../../../tests/fixtures/xdp/v0.1.3/case_mark/objects/case_mark_bpf.o"),
            19,
        ),
        (
            "case_swap",
            include_bytes!("../../../tests/fixtures/xdp/v0.1.3/case_swap/objects/case_swap_bpf.o"),
            19,
        ),
    ]
}

pub(crate) fn xpost_pins(name: &str) -> BTreeMap<String, u64> {
    let mut pins: BTreeMap<_, _> = [
        (12, 8),
        (13, 0),
        (14, 0x45),
        (16, 0),
        (17, 60),
        (20, 0),
        (21, 0),
        (23, 17),
        (36, 0x1f),
        (37, 0x90),
        (38, 0),
        (39, 40),
        (42, 0x4a),
        (43, 0x54),
        (44, 0x58),
        (45, 0x31),
        (46, 1),
        (47, 0),
        (48, 0),
        (49, 32),
        (74, 0),
        (75, 0),
        (76, 0),
        (77, 0),
    ]
    .into_iter()
    .map(|(i, byte)| (format!("packet_{i}"), byte))
    .chain([("packet_length".into(), 82)])
    .collect();
    if name != "just_tx" {
        pins.insert("packet_17".into(), 68);
        pins.insert("packet_39".into(), 48);
    }
    pins
}

#[test]
fn released_xpost_elfs_preserve_bound_object_and_data_dependencies() {
    let limits = Limits {
        packet_capacity: 82,
        ..Limits::default()
    };
    for (name, machine, expected_writes) in xpost_objects() {
        let pins = xpost_pins(name);
        let typed = execute_xdp(machine, &limits, Some(&pins)).unwrap();
        assert!(
            typed.execution.obligations.is_empty(),
            "{name}: {:?}",
            typed.execution.obligations
        );
        let [path] = typed.execution.paths.as_slice() else {
            panic!("{name}: {:?}", typed.execution.paths)
        };
        let accesses = &typed.accesses[0];
        let writes: Vec<_> = accesses
            .iter()
            .filter(|access| {
                access.object == ObjectId::Packet && access.rule.direction == Direction::Write
            })
            .collect();
        assert_eq!(writes.len(), expected_writes, "{name}");
        let (_, map) = xdp_binding(machine).unwrap();
        let relation = logical_scope(
            &path.relation,
            &Limits {
                map: map.clone(),
                ..limits.clone()
            },
        );
        for (destination, source) in [(0, 6), (6, 0)] {
            let store = writes
                .iter()
                .find(|access| access.constant_offset == destination)
                .unwrap();
            assert_eq!(store.rule.width, 1);
            assert!(matches!(
                store.origin.as_ref(),
                PointerOrigin::ContextField { offset: 0, .. }
            ));
            proves(
                &relation,
                format!(
                    "(= {} ((_ zero_extend 56) packet_{source}))",
                    value_expr(store.data.as_ref().unwrap()).unwrap()
                ),
            );
        }
        proves(
            &relation,
            format!(
                "(= {} (_ bv3 64))",
                path.observations.last().unwrap().fields["action"]
            ),
        );
        if let Some(map) = map {
            let at = |slot: u64| {
                accesses
                    .iter()
                    .find(|access| access.instruction == slot * 8)
                    .unwrap()
            };
            let spill = at(59);
            let lookup = at(64);
            let read = at(68);
            let write = at(70);
            for access in [spill, lookup] {
                assert_eq!(access.object, ObjectId::Stack);
                assert_eq!(access.constant_offset, -4);
                assert_eq!(access.rule.width, 4);
                assert!(matches!(
                    access.origin.as_ref(),
                    PointerOrigin::EntryRegister(10)
                ));
            }
            assert_eq!(lookup.rule.direction, Direction::LookupKey);
            for access in [read, write] {
                assert_eq!(access.object, ObjectId::MapValue(map.id));
                assert_eq!(access.constant_offset, 0);
                assert_eq!(access.rule.width, 4);
                assert!(matches!(
                    access.origin.as_ref(),
                    PointerOrigin::Lookup {
                        instruction: 512,
                        ..
                    }
                ));
                proves(
                    &relation,
                    format!(
                        "(= {} (_ bv17 32))",
                        value_expr(access.key.as_ref().unwrap()).unwrap()
                    ),
                );
            }
            proves(
                &relation,
                format!(
                    "(= {} ((_ zero_extend 32) map_value_17))",
                    value_expr(read.data.as_ref().unwrap()).unwrap()
                ),
            );
            proves(
                &relation,
                format!(
                    "(= {} ((_ zero_extend 32) (bvadd map_value_17 (_ bv1 32))))",
                    value_expr(write.data.as_ref().unwrap()).unwrap()
                ),
            );
        }
        compare_original(machine, &limits, &pins, &typed);
    }
}
