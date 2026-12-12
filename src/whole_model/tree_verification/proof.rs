//! Prove that every legal input admits exactly one observation chain before
//! making any per-tree comparisons. The chain comes from prefix references.
//! A later exit condition is never used to narrow an earlier observation.
use std::collections::{BTreeMap, BTreeSet};

use isla_lib::smt::smtlib::bits64;

use super::{
    Observation, ObservationIndex, ObservationKey as Site,
    solver::{Engine, Scope, Values, and, combine, eq, not, or},
};
use crate::whole_model::inference::Expression as E;

pub(super) struct ProofIndex {
    pub trees: Vec<Tree>,
}

pub(super) struct Tree {
    pub site: Site,
    pub guard: E,
    pub cases: Vec<CaseProof>,
}

pub(super) struct CaseProof {
    pub guard: E,
    pub fields: BTreeMap<String, E>,
    pub prior: BTreeSet<Site>,
    id: usize,
    pointer: Result<E, String>,
}

// At every cut, prove both absence of an uncovered continuation and
// exclusivity. This also rejects a child outside its parent's condition.
fn partition(engine: &mut Engine<'_>, parent: &E, children: &[E], cut: &str) -> Result<(), String> {
    let mut seen = E::Bool(false);
    let mut overlap = Vec::new();
    for (i, child) in children.iter().enumerate() {
        if i > 0 {
            overlap.push(and(seen.clone(), child.clone()));
        }
        seen = engine.bind(or(seen, child.clone()));
    }
    engine.exclude(
        not(eq(parent.clone(), seen)),
        &format!("incomplete or inconsistent coverage at {cut}"),
    )?;
    if !overlap.is_empty() {
        engine.exclude(
            combine(overlap, false),
            &format!("non-deterministic alternatives at {cut}"),
        )?;
    }
    Ok(())
}

fn validate_fields(
    engine: &mut Engine<'_>,
    site: Site,
    guard: &E,
    fields: &mut BTreeMap<String, E>,
) -> Result<(), String> {
    let required: &[(&str, u32)] = match site.kind {
        "finish" => &[("action", 64)],
        "helper_call" => &[("helper_id", 64), ("map_id", 64), ("key", 32)],
        "map_lookup" => &[("map_id", 64), ("key", 32), ("hit", 8)],
        "map_read" | "map_write" => &[
            ("map_id", 64),
            ("key", 32),
            ("offset", 64),
            ("width", 8),
            ("value", 0),
        ],
        "packet_read" | "packet_write" | "context_read" | "context_write" | "rodata_read" => {
            &[("offset", 64), ("width", 8), ("value", 0)]
        }
        _ => return Err(format!("unsupported observation kind {}", site.kind)),
    };
    for &(name, width) in required {
        let term = fields
            .get(name)
            .ok_or_else(|| format!("missing {name} at {site:?}"))?;
        if width != 0 && engine.width(term)? != width {
            return Err(format!("invalid {name} width at {site:?}"));
        }
    }
    let fields_width = fields.get("width").cloned();
    if let Some(value) = fields.get_mut("value") {
        let bytes = fields_width.ok_or("value without access width")?;
        let bits = engine.width(value)?;
        if !matches!(bits, 8 | 16 | 32 | 64) {
            return Err(format!("unsupported payload sort at {site:?}"));
        }
        // Some native events carry the accessed bytes in a zero-extended
        // register. Require a lossless comparison at the reported width.
        let mut widths = Vec::new();
        for n in [8, 16, 32, 64].into_iter().filter(|&n| n <= bits) {
            let declared = eq(bytes.clone(), bits64(u64::from(n / 8), 8));
            let fits = if n == bits {
                E::Bool(true)
            } else {
                eq(
                    E::Extract(bits - 1, n, value.clone().into()),
                    bits64(0, bits - n),
                )
            };
            widths.push(and(declared, fits));
        }
        engine.exclude(
            and(guard.clone(), not(combine(widths, false))),
            &format!("unproved payload width at {site:?}"),
        )?;
        if bits < 64 {
            *value = engine.bind(E::ZeroExtend(64 - bits, value.clone().into()));
        }
    }
    Ok(())
}

// Context words at byte offsets zero and four name the packet and its end.
// Only compare them by role after establishing the actual address read in
// each layout. Raw fields stay available to witnesses and determinacy checks.
fn pointer_role(
    engine: &mut Engine<'_>,
    layout: Option<(u64, u64)>,
    site: Site,
    guard: &E,
    fields: &BTreeMap<String, E>,
) -> Result<E, String> {
    if site.kind != "context_read" {
        return Ok(E::Bool(false));
    }
    let offset = fields["offset"].clone();
    let pointer = E::Bvult(offset.clone().into(), bits64(8, 64).into());
    let selected = and(guard.clone(), pointer.clone());
    if !engine.sat(&selected)? {
        return Ok(E::Bool(false));
    }
    let (base, ctx) = layout.ok_or("missing XDP entry layout for context pointer")?;
    let end = base
        .checked_add(engine.packet_capacity)
        .ok_or("packet layout overflow")?;
    let limit = ctx.checked_add(16).ok_or("context layout overflow")?;
    if base == 0
        || ctx == 0
        || end > u32::MAX.into()
        || limit > 1u64 << 32
        || (base < limit && ctx < end)
    {
        return Err("invalid or overlapping XDP entry regions".into());
    }
    let data = eq(offset.clone(), bits64(0, 64));
    let data_end = eq(offset, bits64(4, 64));
    let address = E::Ite(
        data.clone().into(),
        bits64(base, 64).into(),
        E::Bvadd(bits64(base, 64).into(), engine.packet_length().into()).into(),
    );
    let valid = and(
        or(data, data_end),
        and(
            eq(fields["width"].clone(), bits64(4, 8)),
            eq(fields["value"].clone(), address),
        ),
    );
    engine.exclude(
        and(selected, not(valid)),
        &format!("unproved context pointer role at {site:?}"),
    )?;
    Ok(pointer)
}

impl CaseProof {
    fn import<I: ObservationIndex>(
        engine: &mut Engine<'_>,
        scope: &mut Scope<'_, I::Scope>,
        id: usize,
        index: &I,
        event: &I::Event,
        prior: BTreeSet<Site>,
    ) -> Result<Self, String> {
        let prefix = scope.import(engine, I::prefix(event))?;
        let mut fields = I::fields(event)
            .iter()
            .map(|(name, value)| Ok((name.clone(), prefix.value(engine, value)?)))
            .collect::<Result<BTreeMap<_, _>, String>>()?;
        if I::site(event).kind == "helper_call" {
            // A request precedes its successful key read. Guard the logical
            // arguments at their own cut and prove they cover the request.
            let mut guards = Vec::new();
            for (cut, map_id, key) in index.helper_keys(event) {
                let read = scope.import(engine, cut)?;
                guards.push(read.guard.clone());
                for (name, value, width) in [("map_id", map_id, 64), ("key", key, 32)] {
                    let term = read.value(engine, value)?;
                    if engine.width(&term)? != width {
                        return Err(format!("invalid helper {name} width"));
                    }
                    let alt = fields.remove(name).unwrap_or_else(|| bits64(0, width));
                    fields.insert(
                        name.into(),
                        engine.bind(E::Ite(read.guard.clone().into(), term.into(), alt.into())),
                    );
                }
            }
            partition(engine, &prefix.guard, &guards, "helper key read")?;
        } else if index.helper_keys(event).next().is_some() {
            return Err("key projections on a non-helper event".into());
        }
        validate_fields(engine, I::site(event), &prefix.guard, &mut fields)?;
        let pointer = pointer_role(
            engine,
            index.xdp_layout(),
            I::site(event),
            &prefix.guard,
            &fields,
        );
        Ok(Self {
            id,
            pointer,
            guard: prefix.guard,
            fields,
            prior,
        })
    }

    pub fn same_payload(
        &self,
        engine: &mut Engine<'_>,
        other: &Self,
        by_role: bool,
    ) -> Result<E, String> {
        if !self.fields.keys().eq(other.fields.keys()) {
            return Ok(E::Bool(false));
        }
        let mut tests = Vec::new();
        for (name, value) in &self.fields {
            let rhs = &other.fields[name];
            if engine.width(value)? != engine.width(rhs)? {
                return Ok(E::Bool(false));
            }
            let same = eq(value.clone(), rhs.clone());
            tests.push(if by_role && name == "value" {
                or(same, and(self.pointer.clone()?, other.pointer.clone()?))
            } else {
                same
            });
        }
        Ok(combine(tests, true))
    }
}

impl ProofIndex {
    pub fn prove<I: ObservationIndex>(engine: &mut Engine<'_>, index: &I) -> Result<Self, String> {
        index.validate()?;
        let root = index.entry().ok_or("missing entry")?;
        let mut scope = Scope::new(root);
        let entry = scope.import(engine, root)?;
        engine.exclude(
            not(entry.guard.clone()),
            "entry does not cover the legal input contract",
        )?;
        for (prefix, reason) in index.stops() {
            let stop = scope.import(engine, prefix)?;
            engine.exclude(stop.guard, &reason)?;
        }

        // Keys stay local to this inference. The only new bindings below
        // are solver terms and proof indices for checking the partitions.
        let mut predecessors = BTreeMap::new();
        for (id, reference) in index.references().enumerate() {
            let previous = index.previous(reference)?;
            if predecessors.insert(reference, (id, previous)).is_some() {
                return Err("duplicate canonical reference".into());
            }
        }
        let mut atoms = BTreeMap::new();
        let mut children = BTreeMap::<_, Vec<E>>::new();
        for (&reference, &(id, previous)) in &predecessors {
            let event = index
                .occurrence(reference)
                .ok_or("missing canonical occurrence")?;
            let site = I::site(event);
            let mut prior = BTreeSet::new();
            let mut at = previous;
            while let Some(parent) = at {
                let ancestor = I::site(index.occurrence(parent).ok_or("unresolved predecessor")?);
                if ancestor == site || !prior.insert(ancestor) {
                    return Err(format!(
                        "repeated static observation in history at {site:?}"
                    ));
                }
                if ancestor.kind == "finish" {
                    return Err("observation after finish".into());
                }
                at = predecessors
                    .get(&parent)
                    .ok_or("predecessor is not a canonical reference")?
                    .1;
            }
            let atom = CaseProof::import(engine, &mut scope, id, index, event, prior)
                .map_err(|e| format!("case {reference:?} {site:?}: {e}"))?;
            children
                .entry(previous)
                .or_default()
                .push(atom.guard.clone());
            atoms.insert(reference, atom);
        }
        partition(
            engine,
            &entry.guard,
            children.entry(None).or_default(),
            "entry",
        )?;
        for (&reference, atom) in &atoms {
            let event = index.occurrence(reference).ok_or("missing occurrence")?;
            if I::site(event).kind != "finish" {
                partition(
                    engine,
                    &atom.guard,
                    children.entry(Some(reference)).or_default(),
                    &format!("case {reference:?}"),
                )?;
            }
        }
        // Private declarations (e.g. the base array of a hash index) must
        // never choose another case or change its payload. Two independent
        // copies of the native bindings share only the contract inputs.
        if scope.private {
            let mut other = Scope::new(root);
            for (&reference, a) in &atoms {
                let event = index.occurrence(reference).ok_or("missing occurrence")?;
                let b = CaseProof::import(engine, &mut other, a.id, index, event, BTreeSet::new())?;
                let same = a.same_payload(engine, &b, false)?;
                engine.exclude(
                    or(
                        not(eq(a.guard.clone(), b.guard)),
                        and(a.guard.clone(), not(same)),
                    ),
                    &format!("case {reference:?} depends on private symbols"),
                )?;
            }
        }

        let mut trees = Vec::new();
        let mut sites = BTreeSet::new();
        for (site, tree) in index.trees() {
            if !sites.insert(site) {
                return Err(format!("duplicate static site {site:?}"));
            }
            let mut cases = Vec::new();
            for leaf in index.leaves(tree) {
                if leaf.is_empty() {
                    return Err(format!("empty leaf at {site:?}"));
                }
                for &r in leaf {
                    let atom = atoms
                        .remove(&r)
                        .ok_or_else(|| format!("invalid or reused case {r:?} at {site:?}"))?;
                    if index.occurrence(r).map(I::site) != Some(site) {
                        return Err(format!("case {r:?} belongs to a different tree"));
                    }
                    cases.push(atom);
                }
            }
            if cases.is_empty() {
                return Err(format!("empty tree at {site:?}"));
            }
            let guard = engine.bind(combine(
                cases.iter().map(|a| a.guard.clone()).collect(),
                false,
            ));
            trees.push(Tree { site, guard, cases });
        }
        if let Some(id) = atoms.keys().next() {
            return Err(format!("tree index omits case {id:?}"));
        }
        Ok(Self { trees })
    }

    pub fn observe(
        &self,
        model: &mut Values<'_>,
        indices: &[usize],
    ) -> Result<Vec<Observation>, String> {
        let mut events = Vec::new();
        for &index in indices {
            let tree = &self.trees[index];
            for atom in &tree.cases {
                if model.scalar(&atom.guard)? == 0 {
                    continue;
                }
                let fields = atom
                    .fields
                    .iter()
                    .map(|(k, v)| Ok((k.clone(), model.scalar(v)?)))
                    .collect::<Result<_, String>>()?;
                events.push((
                    atom.prior.len(),
                    Observation {
                        site: tree.site,
                        case: atom.id,
                        fields,
                    },
                ));
            }
        }
        events.sort_by_key(|(position, _)| *position);
        Ok(events.into_iter().map(|(_, event)| event).collect())
    }
}
