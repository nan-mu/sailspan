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
pub(super) struct Field(&'static str, Option<usize>, u32, bool);

const fn r(i: usize) -> Field {
    Field("xdp_regs", Some(i), 64, false)
}
const D: Field = Field("ebpf_dirty_gprs", None, 16, false);
const L: Field = Field("xdp_len", None, 64, false);
const P: Field = Field("xdp_packet", None, 8, true);
const CTX: Field = Field("xdp_ctx_extra", None, 8, true);
const STACK: Field = Field("xdp_stack", None, 8, true);
const INIT: Field = Field("xdp_stack_initialized", None, 1, true);
const SLOT_KEY: Field = Field("xdp_map_keys", Some(0), 32, false);
const PRESENT: Field = Field("xdp_map_present", Some(0), 1, false);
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
        &[D, r(1), r(2), L, P, SLOT_KEY, PRESENT],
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

pub(super) type Slots = BTreeMap<Field, Slot>;

// Bind names using the Sail symbol table, never by asking the mapping under test.
pub(super) fn sail_slots() -> Slots {
    let (image, binding, limits) = loaded();
    with_initial(&image, &binding, &limits, None, |shared, _, _, _, _, _| {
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
    })
    .unwrap()
}

pub(super) fn vector_name(slots: &Slots, slot: Slot) -> &'static str {
    slots
        .iter()
        .find_map(|(field, &known)| (known == slot && field.1.is_some()).then_some(field.0))
        .unwrap_or_else(|| panic!("unexpected vector operand {slot:?}"))
}

fn operand(field: Field, slots: &Slots) -> InputOperand {
    let slot = slots[&field];
    let lookup = match field {
        RESULT => LookupField::Result,
        BUSINESS => LookupField::BusinessKey,
        _ => return InputOperand::Frame(slot),
    };
    InputOperand::Lookup {
        slot,
        pointer: LookupOperand {
            source: slots[&r(0)],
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
    assert_eq!(case.inputs, slots_for(row.reads, slots), "{label} formals");
    let lookups = row
        .reads
        .iter()
        .filter_map(|&field| {
            let slot = slots[&field];
            match operand(field, slots) {
                InputOperand::Lookup { pointer, .. } => Some((slot, pointer)),
                _ => None,
            }
        })
        .collect::<BTreeMap<_, _>>();
    assert_eq!(case.lookup_operands, lookups, "{label} lookup provenance");
    for &slot in lookups.keys() {
        let pointer = case.input_operand(slot);
        // A fresh table slot and R0 are distinct even at the same index.
        assert!(pointer.inherited(&BTreeSet::from([slots[&SLOT_KEY], slots[&PRESENT]])));
        assert!(!pointer.inherited(&BTreeSet::from([slots[&r(0)]])));
    }
    assert_eq!(
        e.operands.keys().copied().collect::<BTreeSet<_>>(),
        slots_for(row.reads, slots),
        "{label} reads"
    );
    assert_eq!(
        e.writes.keys().copied().collect::<BTreeSet<_>>(),
        slots_for(row.writes, slots),
        "{label} writes"
    );
    for &f in row.reads {
        let slot = slots[&f];
        assert_eq!(
            case.input_operand(slot),
            operand(f, slots),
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
            let mut parent = None;
            let choices: Vec<_> = rows
                .iter()
                .zip(&src.factors)
                .map(|(&row, step)| {
                    let case = &step.relation.as_ref().unwrap().cases[&row.tag];
                    let exits: Vec<_> = retired(case)
                        .filter(|(_, e)| e.origin.parent == parent)
                        .filter(|(_, e)| {
                            row.slot != 26 || e.candidates.last().unwrap().hit == Some(second)
                        })
                        .collect();
                    assert_eq!(exits.len(), 1, "#93 {row:?} result {second}");
                    let choice = FactorChoice {
                        pc: pc(row.slot),
                        case: row.tag,
                        exit: exits[0].0,
                    };
                    parent = Some(choice);
                    choice
                })
                .collect();
            let projection = src.project(&choices).expect("#93 source projection");
            verify_projection("#93", &slots, src, &rows, &choices, &projection);
        }
    }
}

// A descendant may retain a separate copy of any earlier migration. Use
// the hand-derived edge to select the instruction, then check the actual
// case and guarded exit, even if the factor number itself is unchanged.
pub(super) fn check_migration(slots: &Slots, step: &MigrationStep, edge: Edge, label: &str) {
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
    };
    let choice = step
        .factor
        .unwrap_or_else(|| panic!("{label} missing migration choice"));
    assert_eq!(
        (choice.pc, choice.case),
        (edge.source, 0),
        "{label} migration choice"
    );
    let case = step
        .relation
        .as_ref()
        .and_then(|r| r.cases.get(&choice.case))
        .unwrap_or_else(|| panic!("{label} missing migration relation or case"));
    let exit = case
        .exits
        .get(choice.exit)
        .unwrap_or_else(|| panic!("{label} missing exit {}", choice.exit));
    assert_eq!(
        (exit.target, exit.taken),
        (edge.target, taken),
        "{label} destination"
    );
    assert!(
        exit.fault.is_none() && exit.disposition == Some(0),
        "{label} failed jump"
    );
    assert!(
        exit.candidates.is_empty(),
        "{label} spurious jump observation"
    );
    // Use this copy's own formal names. Even a jump with the right target
    // must implement the hand-derived predicate for *all* formal inputs.
    let row = source_row((edge.source / 8) as usize, false);
    verify_slots(label, row, slots, case, exit);
    effects::verify(label, row, slots, exit);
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
    // The producer is the last instruction in the hand table writing
    // this field strictly before the use, or the segment entry.
    let writer = |field: Field, before: usize| {
        rows[..before]
            .iter()
            .rposition(|row| row.writes.contains(&field))
            .map(|i| choices[i])
    };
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
        let selected = &case.exits[choice.exit];
        let projected = factor.native;
        assert_eq!(
            (
                projected.target,
                projected.taken,
                projected.disposition,
                &projected.fault
            ),
            (
                selected.target,
                selected.taken,
                selected.disposition,
                &selected.fault
            ),
            "{label} control effect"
        );
        assert!(
            projected
                .candidates
                .iter()
                .map(|c| (c.kind, c.ordinal, c.hit, c.marker))
                .eq(selected
                    .candidates
                    .iter()
                    .map(|c| (c.kind, c.ordinal, c.hit, c.marker))),
            "{label} selected observations"
        );
        verify_slots(&label, row, slots, case, projected);
        effects::verify(issue, row, slots, projected);
        // Every operand must consume the actual value defined by its
        // nearest predecessor, or the corresponding segment input.
        for &field in row.reads {
            let slot = slots[&field];
            let expected = match writer(field, index) {
                Some(write) => projection.p[..index]
                    .iter()
                    .find(|f| f.choice == write)
                    .unwrap()
                    .native
                    .writes[&slot]
                    .clone(),
                None => Value::Symbolic(projected.origin.formal_inputs()[&slot]),
            };
            assert_eq!(
                projected.operands[&slot], expected,
                "{label} incoming {field:?}"
            );
        }
        assert_eq!(
            factor.provenance_from,
            choices[..index].last().copied(),
            "{label} provenance"
        );
        let mut bindings = BTreeMap::new();
        for &field in row.reads {
            let slot = slots[&field];
            let input = operand(field, slots);
            let producer = if let Some(prior) = writer(field, index) {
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
    }
    let output = rows
        .iter()
        .flat_map(|row| row.writes)
        .map(|&field| (slots[&field], writer(field, rows.len()).unwrap()))
        .collect();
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
        let mut parents = vec![];
        for (_, e) in retired(case) {
            if !parents.contains(&e.origin.parent) {
                parents.push(e.origin.parent);
            }
        }
        assert!(!parents.is_empty(), "#66 no retired arm for {row:?}");
        for parent in parents {
            let exits: Vec<_> = retired(case)
                .map(|(_, e)| e)
                .filter(|e| e.origin.parent == parent)
                .collect();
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
