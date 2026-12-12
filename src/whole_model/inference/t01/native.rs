//! Formal T01 interfaces. Expectations use the Sail register names and effects,
//! independently of the instruction decoder, trace collector and path search.
use super::*;
use crate::{model::name, relation::value_smt};
use ebpf::{AccessRule, Direction, LogicalObject, ObjectId, PointerOrigin, Register};
use isla_lib::{
    bitvector::b129::B129,
    smt::{
        self, Solver,
        smtlib::{Def, Exp, Ty, bits64},
    },
    source_loc::SourceLoc,
};

#[path = "native/effects.rs"]
mod effects;
#[path = "native/versions.rs"]
mod versions;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Field(&'static str, Option<usize>, u32, bool);

const fn r(i: usize) -> Field {
    Field("xdp_regs", Some(i), 64, false)
}
const D: Field = Field("ebpf_dirty_gprs", None, 16, false);
const L: Field = Field("xdp_len", None, 64, false);
const P: Field = Field("xdp_packet", None, 8, true);
const CTX: Field = Field("xdp_ctx_extra", None, 8, true);
const STACK: Field = Field("xdp_stack", None, 8, true);
const INIT: Field = Field("xdp_stack_initialized", None, 1, true);
const BASE: Field = Field("xdp_hash_base", None, 64, true);
const FILLED: Field = Field("xdp_hash_filled", None, 64, true);
const KEY: Field = Field("xdp_last_map_key", None, 32, false);
const HIT: Field = Field("xdp_last_map_hit", None, 1, false);
const PTR: Field = Field("xdp_last_map_ptr", None, 64, false);
const RESULT: Field = Field("xdp_ebpf_map_pointer", None, 64, false);
const BUSINESS: Field = Field("sailspan_lookup_key", None, 32, false);
const VALUES: Field = Field("xdp_map_values", None, 64, true);

#[derive(Clone, Copy, Debug)]
struct Row {
    slot: usize,
    tag: u64,
    reads: &'static [Field],
    writes: &'static [Field],
}

const fn row(slot: usize, tag: u64, reads: &'static [Field], writes: &'static [Field]) -> Row {
    Row {
        slot,
        tag,
        reads,
        writes,
    }
}

// One row per instruction, with both storage bindings for the same C store.
// D is the 16-bit dirty mask, independent of the numeric contents of a GPR.
const ROWS: &[Row] = &[
    row(0, 2, &[D, r(1), CTX], &[D, r(6)]),
    row(1, 2, &[D, r(1), CTX], &[D, r(7)]),
    row(2, 0, &[D, r(7), r(6)], &[D, r(7)]),
    row(3, 0, &[D, r(7)], &[]),
    row(4, 1, &[D, r(6), L, P], &[D, r(7)]),
    row(5, 1, &[D, r(6), L, P], &[D, r(8)]),
    row(6, 0, &[D, r(7)], &[D, r(7)]),
    row(7, 0, &[D, r(8)], &[D, r(8)]),
    row(8, 1, &[D, r(6), L, P], &[P]),
    row(9, 0, &[D, r(8)], &[]),
    row(10, 0, &[D, r(6)], &[D, r(9)]),
    row(11, 0, &[D, r(9)], &[D, r(9)]),
    row(12, 0, &[], &[]),
    row(13, 0, &[D, r(10)], &[D, r(9)]),
    row(14, 0, &[D, r(9)], &[D, r(9)]),
    row(15, 1, &[D, r(9), L, P], &[P]),
    row(15, 3, &[D, r(9), r(10), STACK, INIT], &[STACK, INIT]),
    row(16, 0, &[D], &[D, r(9)]),
    row(17, 0, &[D, r(9), r(7)], &[]),
    row(18, 1, &[D, r(6), r(9), L, P], &[P]),
    row(19, 0, &[D, r(9)], &[D, r(9)]),
    row(20, 0, &[D, r(9), r(7)], &[]),
    row(21, 0, &[D, r(6), r(8)], &[D, r(8)]),
    row(22, 1, &[D, r(8), L, P], &[D, r(8)]),
    row(23, 0, &[D, r(6)], &[D, r(2)]),
    row(24, 0, &[D], &[D, r(1)]),
    row(
        26,
        1,
        &[
            D,
            r(1),
            r(2),
            r(3),
            r(4),
            r(5),
            r(10),
            STACK,
            L,
            P,
            BASE,
            FILLED,
        ],
        &[D, r(0), KEY, HIT, PTR],
    ),
    row(27, 0, &[D, r(0)], &[]),
    row(28, 5, &[D, r(0), RESULT, BUSINESS, VALUES], &[D, r(1)]),
    row(29, 0, &[D, r(1)], &[D, r(1)]),
    row(30, 5, &[D, r(0), r(1), RESULT, BUSINESS, VALUES], &[VALUES]),
    row(31, 0, &[D, r(8)], &[D, r(0)]),
    row(32, 0, &[D, r(0)], &[D, r(0)]),
    row(33, 0, &[D, r(0)], &[D, r(0)]),
    row(34, 0, &[], &[]),
    row(35, 0, &[D], &[D, r(0)]),
    row(36, 0, &[D, r(0)], &[]),
];

type Slots = BTreeMap<Field, Slot>;

// Bind names using the Sail symbol table, never by asking the mapping under test.
fn sail_slots() -> Slots {
    let (image, binding, limits) = loaded();
    with_initial(
        ebpf::IR,
        &image,
        &binding,
        &limits,
        None,
        InitialMode::VectorBranches,
        |shared, _, _, _, _| {
            let mut slots = Slots::new();
            for &field @ Field(label, index, width, array) in ROWS
                .iter()
                .flat_map(|row| row.reads.iter().chain(row.writes))
            {
                slots.insert(
                    field,
                    Slot {
                        register: name(shared, label)?,
                        index,
                        width,
                        array,
                    },
                );
            }
            Ok(slots)
        },
    )
    .unwrap()
    .0
}

fn operand(field: Field, slot: Slot) -> InputOperand {
    let lookup = match field {
        RESULT => LookupField::Result,
        BUSINESS => LookupField::BusinessKey,
        _ => return InputOperand::Frame(slot),
    };
    InputOperand::Lookup {
        slot,
        pointer: LookupOperand {
            register: 0,
            field: lookup,
        },
    }
}

fn retired(case: &NativeCase) -> impl Iterator<Item = (usize, &NativeExit)> {
    case.exits
        .iter()
        .enumerate()
        .filter(|(_, e)| e.fault.is_none() && matches!(e.disposition, Some(0 | 1)))
}

fn slots_for(fields: &[Field], slots: &Slots) -> BTreeSet<Slot> {
    fields.iter().map(|f| slots[f]).collect()
}

fn verify_slots(label: &str, row: Row, slots: &Slots, case: &NativeCase, e: &NativeExit) {
    assert_eq!(
        case.inputs.keys().copied().collect::<BTreeSet<_>>(),
        slots_for(row.reads, slots),
        "{label} formals"
    );
    let lookups = row
        .reads
        .iter()
        .filter_map(|&field| {
            let slot = slots[&field];
            match operand(field, slot) {
                InputOperand::Lookup { pointer, .. } => Some((slot, pointer)),
                _ => None,
            }
        })
        .collect::<BTreeMap<_, _>>();
    assert_eq!(case.lookup_operands, lookups, "{label} lookup provenance");
    assert_eq!(
        e.reads.keys().copied().collect::<BTreeSet<_>>(),
        slots_for(row.reads, slots),
        "{label} reads"
    );
    assert_eq!(
        e.writes.keys().copied().collect::<BTreeSet<_>>(),
        slots_for(row.writes, slots),
        "{label} writes"
    );
    assert_eq!(
        e.reads
            .values()
            .collect::<std::collections::HashSet<_>>()
            .len(),
        row.reads.len(),
        "{label} aliased formals"
    );
    for &f in row.reads {
        let slot = slots[&f];
        assert_eq!(
            case.inputs.get(&slot),
            e.reads.get(&slot),
            "{label} {f:?} formal"
        );
        assert_eq!(
            case.input_operand(slot),
            operand(f, slot),
            "{label} {f:?} binding"
        );
    }
    for f in row.reads.iter().chain(row.writes) {
        assert_eq!(case.entity(slots[f]), Some(f.0), "{label} {f:?} entity");
    }
}

impl Row {
    fn access(self) -> Option<AccessRule> {
        use Direction::*;
        let (base_register, displacement, width, direction) = match self.slot {
            0 => (1, 0, 4, Read),
            1 => (1, 4, 4, Read),
            4 => (6, 0, 1, Read),
            5 => (6, 1, 1, Read),
            8 => (6, 4, 1, Write),
            15 => (9, 0, 1, Write),
            18 => (6, 3, 1, Write),
            22 => (8, 8, 1, Read),
            26 => (2, 0, 4, LookupKey),
            28 => (0, 0, 4, Read),
            30 => (0, 0, 4, Write),
            _ => return None,
        };
        Some(AccessRule {
            base_register,
            displacement,
            width,
            direction,
        })
    }
}

// Fixed factor lists, in execution order. H has one projection per lookup result.
const SEGMENTS: &[&[usize]] = &[
    &[0, 1, 2],
    &[4, 5, 6, 7, 8],
    &[10, 11],
    &[13, 14],
    &[15, 16],
    &[18, 19],
    &[21, 22, 23, 24, 26],
    &[28, 29, 30],
    &[31, 32, 33],
    &[35],
    &[36],
];

fn source_row(slot: usize, stack: bool) -> Row {
    *ROWS
        .iter()
        .find(|row| row.slot == slot && (slot != 15 || (row.tag == 3) == stack))
        .unwrap()
}

/// #93 whole_model::inference::SourceRelation::project(&self, path: &[FactorChoice])
/// -> Option<SourceProjection<'_>>. Its p factors expose NativeExit::output_expression
/// (&self, output: Slot) -> Option<Exp<Sym>> and free_inputs(&self, &Exp<Sym>)
/// -> Option<BTreeSet<Slot>> in whole_model::local::native. Symbols are local
/// to each choice. ReachingDefinition links them across writes in the segment.
#[test]
fn native_io_table() {
    let (program, _) = compiled();
    let slots = sail_slots();
    for &segment in SEGMENTS {
        let src = &program.sources[&pc(segment[0])];
        for &second in if matches!(segment[0], 15 | 21) {
            &[false, true][..]
        } else {
            &[false][..]
        } {
            let rows: Vec<_> = segment.iter().map(|&s| source_row(s, second)).collect();
            let choices: Vec<_> = rows
                .iter()
                .zip(&src.factors)
                .map(|(&row, step)| {
                    let case = &step.relation.as_ref().unwrap().cases[&row.tag];
                    let exits: Vec<_> = retired(case)
                        .filter(|(_, e)| {
                            row.slot != 26 || e.candidates.last().unwrap().hit == Some(second)
                        })
                        .collect();
                    assert_eq!(exits.len(), 1, "#93 {row:?} result {second}");
                    FactorChoice {
                        pc: pc(row.slot),
                        case: row.tag,
                        exit: exits[0].0,
                    }
                })
                .collect();
            let projection = src.project(&choices).expect("#93 source projection");
            verify_projection("#93", &slots, src, &rows, &choices, &projection);
            for (&row, factor) in rows.iter().zip(&projection.p) {
                effects::verify("#93", row, &slots, factor.native);
            }
        }
    }
}

// Check which guarded alternative was selected even when two exits
// expose the same operands (notably the two lookup outcomes).
fn same_exit(a: &NativeExit, b: &NativeExit, label: &str) {
    assert_eq!(
        (a.target, a.taken, &a.fault, a.disposition),
        (b.target, b.taken, &b.fault, b.disposition),
        "{label} direction"
    );
    assert_eq!(a.reads, b.reads, "{label} reads");
    assert_eq!(a.writes, b.writes, "{label} writes");
    assert_eq!(
        a.definitions.len(),
        b.definitions.len(),
        "{label} definitions"
    );
    assert!(
        a.definitions
            .iter()
            .zip(&b.definitions)
            .all(|(x, y)| same_def(x, y)),
        "{label} guarded definitions"
    );
    fn memory(m: &NativeMemory) -> (&MemoryKey, AccessRule, &Value, &Value, Option<u64>) {
        (&m.key, m.rule, &m.address, &m.value, m.lookup_map)
    }
    assert_eq!(
        a.memory.as_ref().map(memory),
        b.memory.as_ref().map(memory),
        "{label} access"
    );
    assert_eq!(
        a.candidates.len(),
        b.candidates.len(),
        "{label} observations"
    );
    for (x, y) in a.candidates.iter().zip(&b.candidates) {
        assert_eq!(
            (
                x.kind,
                x.ordinal,
                x.prefix_definitions,
                x.marker,
                &x.payload,
                &x.key,
                x.hit
            ),
            (
                y.kind,
                y.ordinal,
                y.prefix_definitions,
                y.marker,
                &y.payload,
                &y.key,
                y.hit
            ),
            "{label} observation"
        );
    }
}

// A descendant may retain a separate copy of any earlier migration. Use
// the hand-derived edge to select the instruction, then check the actual
// case and guarded exit, even if the factor number itself is unchanged.
pub(super) fn check_migration(
    program: &LocalProgram,
    step: &MigrationStep,
    edge: Edge,
    label: &str,
) {
    assert_eq!(step.edge, edge, "{label} edge");
    let taken = match edge.arm {
        Arm::Sequential => {
            assert!(
                step.relation.is_none() && step.factor.is_none(),
                "{label} sequential edge with a native jump"
            );
            return;
        }
        Arm::Taken => Some(true),
        Arm::Fallthrough => Some(false),
        Arm::Jump => None,
        Arm::Unresolved => panic!("{label} unresolved edge"),
    };
    let choice = step
        .factor
        .unwrap_or_else(|| panic!("{label} missing migration choice"));
    assert_eq!(
        (choice.pc, choice.case),
        (edge.source, 0),
        "{label} migration choice"
    );
    let expected = &program.migrations[&edge.source]
        .relation
        .as_ref()
        .unwrap()
        .cases[&0];
    let case = step
        .relation
        .as_ref()
        .and_then(|r| r.cases.get(&choice.case))
        .unwrap_or_else(|| panic!("{label} missing migration relation or case"));
    assert_eq!(case.inputs, expected.inputs, "{label} migration inputs");
    assert_eq!(
        case.lookup_operands, expected.lookup_operands,
        "{label} lookup bindings"
    );
    for &slot in expected.inputs.keys() {
        assert_eq!(
            case.entity(slot),
            expected.entity(slot),
            "{label} entity {slot:?}"
        );
    }
    let (index, reference) = retired(expected)
        .find(|(_, e)| e.disposition == Some(0) && e.target == edge.target && e.taken == taken)
        .unwrap_or_else(|| panic!("{label} no matching native exit"));
    assert_eq!(choice.exit, index, "{label} migration exit");
    let exit = case
        .exits
        .get(choice.exit)
        .unwrap_or_else(|| panic!("{label} missing exit {}", choice.exit));
    same_exit(exit, reference, label);
}

fn verify_projection(
    issue: &str,
    slots: &Slots,
    src: &SourceRelation,
    rows: &[Row],
    choices: &[FactorChoice],
    projection: &SourceProjection,
) {
    assert_eq!(projection.p.len(), rows.len(), "{issue} rows {rows:?}");
    assert_eq!(choices.len(), rows.len(), "{issue} length");
    let mut entry = BTreeSet::from([InputOperand::Provenance]);
    let mut output = BTreeMap::new();
    let mut previous = None;
    for (index, &row) in rows.iter().enumerate() {
        let factor = &projection.p[index];
        let label = format!("{issue} {row:?}");
        let choice = choices[index];
        assert_eq!(factor.choice, choice, "{label} order");
        assert_eq!(
            (choice.pc, choice.case),
            (pc(row.slot), row.tag),
            "{label} choice"
        );
        let case = &src.factors[index].relation.as_ref().unwrap().cases[&row.tag];
        same_exit(factor.native, &case.exits[choice.exit], &label);
        verify_slots(&label, row, slots, case, factor.native);
        assert_eq!(factor.provenance_from, previous, "{label} provenance");
        let mut bindings = BTreeMap::new();
        for &field in row.reads {
            let slot = slots[&field];
            let input = operand(field, slot);
            let producer = if let Some(&prior) = output.get(&slot) {
                ReachingDefinition::Write(prior)
            } else {
                entry.insert(input);
                match input {
                    InputOperand::Lookup { pointer, .. } => ReachingDefinition::Lookup {
                        operand: pointer,
                        pointer_write: None,
                    },
                    _ => ReachingDefinition::Entry,
                }
            };
            bindings.insert(slot, producer);
        }
        assert_eq!(factor.bindings, bindings, "{label} reaching versions");
        for field in row.writes {
            output.insert(slots[field], choice);
        }
        previous = Some(choice);
    }
    assert_eq!(projection.i, entry, "{issue} source {:?} inputs", rows[0]);
    assert_eq!(projection.o, output, "{issue} source {:?} outputs", rows[0]);
}

pub(super) fn check_stage1_actions(program: &LocalProgram) {
    let slots = sail_slots();
    for &row in ROWS {
        let step = program
            .sources
            .values()
            .flat_map(|s| &s.factors)
            .chain(program.migrations.values())
            .find(|step| step.instruction.pc == pc(row.slot))
            .unwrap();
        let case = &step.relation.as_ref().unwrap().cases[&row.tag];
        let exits: Vec<_> = retired(case).map(|(_, e)| e).collect();
        let directions: Vec<_> = exits.iter().map(|e| (e.target, e.taken)).collect();
        match row.slot {
            3 | 9 | 17 | 20 | 27 => {
                let target = match row.slot {
                    3 => 35,
                    9 => 13,
                    17 => 21,
                    20 => 18,
                    _ => 31,
                };
                assert_eq!(directions.len(), 2, "#66 {row:?} {directions:?}");
                assert!(
                    directions.contains(&(Some(pc(target)), Some(true))),
                    "#66 {row:?} {directions:?}"
                );
                assert!(
                    directions.contains(&(Some(pc(row.slot + 1)), Some(false))),
                    "#66 {row:?} {directions:?}"
                );
            }
            12 | 34 => assert_eq!(
                directions,
                [(Some(pc(if row.slot == 12 { 15 } else { 36 })), None)],
                "#66 {row:?}"
            ),
            26 => {
                assert_eq!(exits.len(), 2);
                for hit in [false, true] {
                    assert!(
                        exits
                            .iter()
                            .any(|e| e.candidates.last().unwrap().hit == Some(hit)),
                        "#66 H {hit}"
                    );
                }
            }
            _ => assert_eq!(exits.len(), 1, "#66 {row:?} {directions:?}"),
        }
        for e in exits {
            verify_slots(&format!("#66 {row:?}"), row, &slots, case, e);
            effects::verify("#66", row, &slots, e);
        }
    }
}

/// #94 whole_model::local::native::NativeCase::input_operand(&self, slot: Slot)
/// -> InputOperand, with entity(&self, slot: Slot) -> Option<&str>. The same
/// operand is resolved by InputRelation::operand_value(&self, operand: InputOperand)
/// -> Option<&Value> at each arrival. Check the pre-call evidence there too.
#[test]
fn mapping_table() {
    let (image, binding, limits) = loaded();
    let forest = analyze_linked(&linked(), &image, &binding, &limits, None).unwrap();
    let slots = sail_slots();
    assert!(forest.pending.is_empty(), "#94 unresolved input");
    for &row in ROWS {
        let step = forest
            .program
            .sources
            .values()
            .flat_map(|s| &s.factors)
            .chain(forest.program.migrations.values())
            .find(|step| step.instruction.pc == pc(row.slot))
            .unwrap();
        let case = &step.relation.as_ref().unwrap().cases[&row.tag];
        let label = format!("#94 {row:?}");
        let mut n = 0;
        for (_, e) in retired(case) {
            verify_slots(&label, row, &slots, case, e);
            effects::verify("#94", row, &slots, e);
            n += 1;
        }
        assert_ne!(n, 0, "{label}");
    }
    versions::check(&forest, &slots);
}
