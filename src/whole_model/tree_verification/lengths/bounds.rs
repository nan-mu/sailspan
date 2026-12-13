use super::{
    Class, E, Engine, Gap, InputContract, ObservationIndex, Target, and, bits64, context, eq,
    matching, or, prepare,
};

/// Inclusive hull of the lengths at which a *single* concrete source
/// example can be represented. There can be holes between the endpoints.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Hull {
    pub first: usize,
    pub last: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Bound {
    /// One hull for each input example, in caller order.
    pub hulls: Vec<Hull>,
    /// Pairwise disjoint hull indices. Every cover needs at least this many lengths.
    pub disjoint: Vec<usize>,
}

/// Recheck each supplied example in the original domain. Compute the
/// smallest and largest possible representative length by existential
/// interval queries, allowing every completion consistent with the common
/// bytes. Select a pairwise disjoint subfamily. A matching positive cover
/// proves minimum cardinality even for non-convex supports.
pub fn lower_bound<'a, I: ObservationIndex, K: Ord>(
    index: &'a I,
    contract: &InputContract,
    examples: &[Gap<I::Ref>],
    classify: impl Fn(&'a I, I::Ref) -> Class<'a, I::Scope, K>,
) -> Result<Bound, String> {
    let context = context();
    let engine = &mut Engine::new(&context, contract)?;
    let (classes, original) = prepare(engine, index, classify)?;
    let mut hulls = Vec::new();
    for gap in examples {
        let group = classes
            .groups
            .iter()
            .find(|g| g.contains(&gap.origin))
            .ok_or("unknown bound witness")?;
        let label = matching(engine, gap, group, &original)?;
        let legal = engine.compatible(&gap.source, Target::Any)?;
        let support = engine.bind(and(legal, label));
        let midpoint = gap.source["packet_length"] as usize;
        // The source assignment itself is a witness. Search only the
        // two outer intervals. No convexity is assumed inside the hull.
        let mut low = contract.min_packet_length;
        let mut high = midpoint;
        while low < high {
            let split = low + (high - low) / 2;
            let le = E::Bvule(
                engine.packet_length().into(),
                bits64(split as u64, 64).into(),
            );
            if engine.sat(&and(support.clone(), le))? {
                high = split
            } else {
                low = split + 1
            }
        }
        let first = low;
        low = midpoint;
        high = contract.packet_capacity;
        while low < high {
            let split = low + (high - low).div_ceil(2);
            let ge = E::Bvule(
                bits64(split as u64, 64).into(),
                engine.packet_length().into(),
            );
            if engine.sat(&and(support.clone(), ge))? {
                low = split
            } else {
                high = split - 1
            }
        }
        let hull = Hull { first, last: high };
        // Independently check both endpoints and the exclusion on the
        // exterior. Interior lengths need not be attainable.
        check_hull(engine, support, hull)?;
        hulls.push(hull);
    }
    let mut order: Vec<_> = (0..hulls.len()).collect();
    order.sort_unstable_by_key(|&i| (hulls[i].last, i));
    let mut disjoint = Vec::new();
    let mut previous = None;
    for i in order {
        if previous.is_none_or(|end| end < hulls[i].first) {
            disjoint.push(i);
            previous = Some(hulls[i].last);
        }
    }
    Ok(Bound { hulls, disjoint })
}

fn check_hull(engine: &mut Engine<'_>, support: E, hull: Hull) -> Result<(), String> {
    let length = engine.packet_length();
    let lo = bits64(hull.first as u64, 64);
    let hi = bits64(hull.last as u64, 64);
    for point in [lo.clone(), hi.clone()] {
        if !engine.sat(&and(support.clone(), eq(length.clone(), point)))? {
            return Err("unattainable length support endpoint".into());
        }
    }
    let outside = or(
        E::Bvult(length.clone().into(), lo.into()),
        E::Bvult(hi.into(), length.into()),
    );
    engine.exclude(
        and(support, outside),
        "representative outside the computed hull",
    )
}
