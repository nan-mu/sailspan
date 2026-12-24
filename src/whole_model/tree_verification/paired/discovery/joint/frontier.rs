//! Reachable native stops explain an incomplete import. No tree is counted
//! here, and no decision depends on how an unfinished suffix might continue.
use super::*;
use crate::whole_model::tree_verification::{StopPoint, solver::Scope};

#[derive(Debug, Serialize)]
pub struct Blocked {
    pub point: StopPoint,
    pub reason: String,
    pub input: Input,
    pub history: Option<Vec<PrefixEvent>>,
}

#[derive(Debug, Serialize)]
pub struct PrefixEvent {
    /// Position in the original canonical reference list for this side.
    pub case: usize,
    pub site: Site,
    pub fields: Input,
}

pub(super) fn diagnose(
    left: &impl ObservationIndex,
    right: &impl ObservationIndex,
    contract: &InputContract,
    saved: Option<&serde_json::Value>,
) -> Result<Option<ResultSet>, String> {
    if left.stops().next().is_none() && right.stops().next().is_none() {
        return Ok(None);
    }
    // Enum declarations live in the context. Keep the diagnostic import
    // isolated from the later complete-history import.
    let ctx = context();
    let mut engine = Engine::new(&ctx, contract)?;
    let a = capture(&mut engine, left, saved.map(|v| &v["blocked"][0]))
        .map_err(|e| format!("left: {e}"))?;
    let b = capture(&mut engine, right, saved.map(|v| &v["blocked"][1]))
        .map_err(|e| format!("right: {e}"))?;
    let reason = if let Some(stop) = a.first() {
        format!("left: {}", stop.reason)
    } else if let Some(stop) = b.first() {
        format!("right: {}", stop.reason)
    } else {
        return Ok(None);
    };
    Ok(Some(ResultSet {
        reason: Some(reason),
        blocked: Some([a, b]),
        ..ResultSet::empty()
    }))
}

fn capture<I: ObservationIndex>(
    engine: &mut Engine<'_>,
    index: &I,
    saved: Option<&serde_json::Value>,
) -> Result<Vec<Blocked>, String> {
    index.validate()?;
    let Some(root) = index.entry() else {
        return Err("missing entry".into());
    };
    let mut scope = Scope::new(root);
    let entry = scope.import(engine, root)?;
    engine.exclude(not(entry.guard), "incomplete entry")?;
    let saved = saved
        .filter(|v| !v.is_null())
        .map(|v| v.as_array().ok_or("invalid stop samples"))
        .transpose()?;
    let mut out = vec![];
    let mut ids = BTreeMap::new();
    for (id, r) in index.references().enumerate() {
        if ids.insert(r, id).is_some() {
            return Err("duplicate native reference".into());
        }
    }
    let mut room = 1_000_000;
    for (i, (prefix, reason)) in index.stops().enumerate() {
        let guard = scope.import(engine, prefix)?.guard;
        if !engine.residual(&guard)? {
            continue;
        }
        if out.len() >= ROUND_LIMIT {
            return Err("stop sample limit".into());
        }
        let info = index
            .stop_trace(i)?
            .ok_or_else(|| format!("{reason} (missing native stop provenance)"))?;
        let input = match saved {
            Some(v) => serde_json::from_value(
                v.get(out.len()).ok_or("missing stop sample")?["input"].clone(),
            )
            .map_err(|e| e.to_string())?,
            None => engine.assignment(engine.model().free_input()?)?,
        };
        engine.select(&input)?;
        let mut cases = vec![];
        let mut previous = None;
        if let Some(refs) = &info.history {
            spend(&mut room, refs.len())?;
            for &r in refs {
                if index.previous(r)? != previous {
                    return Err("broken stop history".into());
                }
                let id = *ids.get(&r).ok_or("foreign stop reference")?;
                let event = index.occurrence(r).ok_or("missing prefix event")?;
                if I::site(event).kind == "finish" {
                    return Err("stop follows a finish".into());
                }
                // Only the fields present at this cut are evidence. A helper
                // request can stop before the key read, so the projection
                // used on completed histories is not available here.
                let prefix = scope.import(engine, I::prefix(event))?;
                let fields = I::fields(event)
                    .iter()
                    .map(|(k, v)| Ok((k.clone(), prefix.value(engine, v)?)))
                    .collect::<Result<BTreeMap<_, _>, String>>()?;
                engine.exclude(
                    and(guard.clone(), not(prefix.guard)),
                    "inactive stop predecessor",
                )?;
                cases.push((I::site(event), id, fields));
                previous = Some(r);
            }
        }
        // A shared input may admit multiple private completions. During
        // replay, require one completion realizing all saved fields, not
        // whichever completion the solver happens to return this time.
        let mut terms = vec![guard];
        if let Some(saved) = saved {
            for (pos, (_, _, raw)) in cases.iter().enumerate() {
                let fields = &saved[out.len()]["history"][pos]["fields"];
                for (name, term) in raw {
                    let n = fields[name].as_u64().ok_or("missing stop field")?;
                    let width = engine.width(term)?;
                    if width < 64 && n >= 1 << width {
                        return Err("invalid saved stop field".into());
                    }
                    terms.push(eq(term.clone(), bits64(n, width)));
                }
            }
        }
        if !engine.sat(&combine(terms, true))? {
            return Err("unreachable saved stop".into());
        }
        let mut model = engine.model();
        let mut history = Vec::new();
        for (site, case, raw) in cases {
            let fields = raw
                .iter()
                .map(|(k, v)| Ok((k.clone(), model.scalar(v)?)))
                .collect::<Result<_, String>>()?;
            history.push(PrefixEvent { case, site, fields });
        }
        drop(model);
        engine.clear_selection();
        out.push(Blocked {
            point: info.point,
            reason,
            input,
            history: info.history.map(|_| history),
        });
    }
    if saved.is_some_and(|v| v.len() != out.len()) {
        return Err("unused stop sample".into());
    }
    Ok(out)
}
