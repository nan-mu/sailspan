//! Check one deterministic, independently recorded execution. The caller
//! supplies the complete input, native directions and unprojected fields.
//! This check cannot establish that a recorder or an ISA model is faithful.
use super::{
    InputContract, ObservationIndex, StopPoint,
    solver::{Engine, Imported, Scope, eq, not},
};
use crate::whole_model::{
    Value,
    inference::{Arm, Edge, GlobalRelation, Inference, MigrationStep, ObservationKey},
};
use isla_lib::smt::{self, smtlib::bits64};
use std::collections::BTreeMap;

/// In execution order. Omit silent straight-line instructions and internal
/// segment connectors. Keep every branch (even to the following PC) and
/// every occurrence, including finish. Stop locations are file offsets.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Step {
    Direction(Edge),
    Observe {
        site: ObservationKey,
        fields: BTreeMap<String, u64>,
    },
    Fault {
        location: u64,
        kind: &'static str,
        fields: BTreeMap<String, u64>,
    },
    Pending {
        location: u64,
        edge: Option<Edge>,
    },
}

fn active(engine: &mut Engine<'_>, cut: &Imported) -> Result<bool, String> {
    if !engine.sat(&cut.guard)? {
        return Ok(false);
    }
    engine.exclude(not(cut.guard.clone()), "ambiguous guard on replay input")?;
    Ok(true)
}

fn fields(
    engine: &mut Engine<'_>,
    cut: &Imported,
    actual: &BTreeMap<String, Value>,
    expected: &BTreeMap<String, u64>,
) -> Result<(), String> {
    if !actual.keys().eq(expected.keys()) {
        return Err("different native field names".into());
    }
    for (name, value) in actual {
        let term = cut.value(engine, value)?;
        let width = engine.width(&term)?;
        let v = expected[name];
        if width < 64 && v >= 1 << width {
            return Err(format!("reference {name} does not fit {width} bits"));
        }
        engine.exclude(
            not(eq(term, bits64(v, width))),
            &format!("different native field {name}"),
        )?;
    }
    Ok(())
}

struct Record<'a> {
    remaining: &'a [Step],
    directions: Vec<Edge>,
}

impl<'a> Record<'a> {
    fn next<'s>(
        &mut self,
        tail: Option<&'s MigrationStep>,
        scope: &mut Scope<'s, GlobalRelation>,
        engine: &mut Engine<'_>,
    ) -> Result<&'a Step, String> {
        while let [Step::Direction(d), rest @ ..] = self.remaining {
            self.directions.push(*d);
            self.remaining = rest;
        }
        let mut expected = self.directions.iter().rev();
        for step in std::iter::successors(tail, |s| s.previous.as_deref()) {
            if step.edge.arm != Arm::Sequential && expected.next() != Some(&step.edge) {
                return Err("different incoming native directions".into());
            }
            let branch = scope.import(engine, &step.output.global)?;
            engine.exclude(not(branch.guard), "inactive incoming migration")?;
        }
        if expected.next().is_some() {
            return Err("different incoming native directions".into());
        }
        let (step, rest) = self
            .remaining
            .split_first()
            .ok_or("extra extracted occurrence")?;
        self.remaining = rest;
        Ok(step)
    }
}

/// Require a bijection with the active canonical references and exactly one
/// finish, fault or pending cut. Success on a pending record certifies only
/// the prefix. Private choices, missing provenance and solver unknowns fail
/// closed. The check is local to this assignment, never a coverage claim.
pub fn check(
    index: &Inference,
    contract: &InputContract,
    input: &BTreeMap<String, u64>,
    steps: &[Step],
) -> Result<(), String> {
    index.validate()?;
    let ctx = smt::Context::new(smt::Config::new());
    let mut engine = Engine::new(&ctx, contract)?;
    engine.select(input)?;
    let root = index.entry().ok_or("missing entry")?;
    let mut scope = Scope::new(root);
    let entry = scope.import(&mut engine, root)?;
    engine.exclude(not(entry.guard), "replay input absent at entry")?;

    // Select at each issuing cut, before looking at successors or stops.
    let mut next = BTreeMap::new();
    for r in index.references() {
        let event = index.occurrence(r).ok_or("missing canonical occurrence")?;
        let cut = scope.import(&mut engine, Inference::prefix(event))?;
        if active(&mut engine, &cut)? && next.insert(index.previous(r)?, (r, cut)).is_some() {
            return Err("multiple active successors on replay input".into());
        }
    }

    let mut record = Record {
        remaining: steps,
        directions: vec![],
    };
    let mut history = vec![];
    let mut ended = false;
    let forest = &index.forest;
    while let Some((r, cut)) = next.remove(&history.last().copied()) {
        if ended {
            return Err("active occurrence after finish".into());
        }
        let event = index.occurrence(r).ok_or("missing occurrence")?;
        let actual = event.observation_key();
        let step = record.next(
            forest.instances[r.instance].migrations.as_deref(),
            &mut scope,
            &mut engine,
        )?;
        let Step::Observe {
            site,
            fields: expected,
        } = step
        else {
            return Err(format!("unexpected occurrence {actual:?} before {step:?}"));
        };
        if *site != actual {
            return Err(format!("expected {site:?}, found {actual:?}"));
        }
        fields(&mut engine, &cut, &event.event.fields, expected)
            .map_err(|e| format!("{actual:?}: {e}"))?;
        history.push(r);
        ended = actual.kind == "finish";
    }
    if !next.is_empty() {
        return Err("active occurrence disconnected from its input prefix".into());
    }

    for (position, (prefix, _)) in index.stops().enumerate() {
        let cut = scope.import(&mut engine, prefix)?;
        if !active(&mut engine, &cut)? {
            continue;
        }
        if ended {
            return Err("multiple active outcomes on replay input".into());
        }
        let trace = index
            .stop_trace(position)?
            .ok_or("missing stop provenance")?;
        if trace.history.as_ref() != Some(&history) {
            return Err("missing or different stop history".into());
        }
        match trace.point {
            StopPoint::Pending {
                reference,
                location,
            } => {
                let p = &forest.pending[reference];
                let step = record.next(p.migrations.as_deref(), &mut scope, &mut engine)?;
                let pending = Step::Pending {
                    location,
                    edge: p.edge,
                };
                if *step != pending {
                    return Err(format!("unexpected pending cut at {location:#x}"));
                }
            }
            StopPoint::Fault { instance, location } => {
                let node = &forest.instances[instance];
                let fault = node.fault.as_ref().ok_or("missing native fault")?;
                match record.next(node.migrations.as_deref(), &mut scope, &mut engine)? {
                    Step::Fault {
                        location: at,
                        kind,
                        fields: expected,
                    } if *at == location && *kind == fault.kind => {
                        fields(&mut engine, &cut, &fault.fields, expected)?;
                    }
                    _ => return Err(format!("unexpected fault at {location:#x}")),
                }
            }
        }
        ended = true;
    }
    if !ended || !record.remaining.is_empty() {
        return Err("missing outcome or unconsumed independent steps".into());
    }
    Ok(())
}
