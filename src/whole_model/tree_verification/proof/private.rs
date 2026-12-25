//! Cover each high-bit slice of the private tuple by whole native instances.
//! The representative may depend on the shared input. It must realize every
//! guard and every enabled payload at once, with the same predecessor links.
use super::*;
use serde::Serialize;

const CHUNK_BITS: u32 = 8;
const MAX_BITS: u32 = 16;
const MAX_INSTANCES: usize = 1024;
const MAX_CASES: usize = 65_536;

#[derive(Clone, Debug, Serialize)]
pub enum Residual {
    #[serde(rename = "UNSAT")]
    Unsat,
}

impl Residual {
    fn prove(engine: &mut Engine<'_>, gap: E, reason: &str) -> Result<Self, String> {
        engine.exclude(gap, reason)?;
        Ok(Self::Unsat)
    }
}

#[derive(Clone, Debug, Serialize)]
pub struct PrivateChunk {
    /// Half-open interval of masks, first declaration in the low bits.
    pub start: u64,
    pub end: u64,
    /// This prefix of the representative list covers the entire interval.
    pub representatives: usize,
    pub residual: Residual,
}

#[derive(Clone, Debug, Serialize)]
pub struct PrivateCoverage {
    /// Batch i is the complete native instance at representatives[i].
    pub representatives: Vec<u64>,
    pub chunks: Vec<PrivateChunk>,
    pub residual: Residual,
}

fn widths<K>(slots: &Slots<K>) -> Result<Vec<u32>, String> {
    let mut room = MAX_BITS;
    slots
        .iter()
        .map(|(_, ty, _)| {
            let bits = match ty {
                Ty::Bool => 1,
                Ty::BitVec(n) if *n > 0 => *n,
                _ => return Err("private symbols outside finite enumeration budget".into()),
            };
            room = room
                .checked_sub(bits)
                .ok_or("private bit budget exceeded")?;
            Ok(bits)
        })
        .collect()
}

fn pack<K>(slots: &Slots<K>) -> E {
    slots
        .iter()
        .map(|(_, ty, id)| match ty {
            Ty::Bool => E::Ite(E::Var(*id).into(), bits64(1, 1).into(), bits64(0, 1).into()),
            _ => E::Var(*id),
        })
        .reduce(|low, high| E::Concat(high.into(), low.into()))
        .expect("private declarations")
}

fn unpack<K>(slots: &Slots<K>, widths: &[u32], mut mask: u64) -> (E, Vec<E>) {
    let mut conditions = vec![];
    let mut values = vec![];
    for ((_, ty, original), &bits) in slots.iter().zip(widths) {
        let part = mask & ((1u64 << bits) - 1);
        mask >>= bits;
        let value = if matches!(ty, Ty::Bool) {
            E::Bool(part == 1)
        } else {
            bits64(part, bits)
        };
        conditions.push(eq(E::Var(*original), value.clone()));
        values.push(value);
    }
    (combine(conditions, true), values)
}

// Try the next mask first for dense domains. For sparse domains, bisect the
// remaining interval to get the least witness independently of model order.
fn first_missing(
    engine: &mut Engine<'_>,
    packed: &E,
    bits: u32,
    gap: E,
    mut lo: u64,
    mut hi: u64,
) -> Result<Option<u64>, String> {
    if engine.sat(&and(gap.clone(), eq(packed.clone(), bits64(lo, bits))))? {
        return Ok(Some(lo));
    }
    if !engine.sat(&gap)? {
        return Ok(None);
    }
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        let below = E::Bvule(packed.clone().into(), bits64(mid, bits).into());
        if engine.sat(&and(gap.clone(), below))? {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    Ok(Some(lo))
}

pub(super) fn expand<I: ObservationIndex>(
    engine: &mut Engine<'_>,
    index: &I,
    refs: &[I::Ref],
    slots: Slots<<I::Scope as NativeScope>::Id>,
    proof: ProofIndex,
    parents: Vec<Option<usize>>,
) -> Result<Batches, String> {
    let widths = widths(&slots)?;
    let bits = widths.iter().sum::<u32>();
    let count = 1u64 << bits;
    // Preserve the original numbering and full expansion of small domains.
    if bits <= CHUNK_BITS && parents.len().saturating_mul(count as usize) > MAX_CASES {
        return Err("private expansion budget exceeded".into());
    }
    let packed = (bits > CHUNK_BITS).then(|| engine.bind(pack(&slots)));
    let mut entries = vec![];
    let mut representatives = vec![];
    let mut chunks = vec![];
    let mut guards = vec![];
    let mut missing = E::Bool(true);
    for start in (0..count).step_by(1 << CHUNK_BITS) {
        let end = count.min(start + (1 << CHUNK_BITS));
        let chunk = packed.as_ref().map(|word| {
            let high = E::Extract(bits - 1, CHUNK_BITS, word.clone().into());
            eq(high, bits64(start >> CHUNK_BITS, bits - CHUNK_BITS))
        });
        let mut next = start;
        while next < end {
            let mask = if let (Some(word), Some(guard)) = (&packed, &chunk) {
                let gap = and(guard.clone(), missing.clone());
                let Some(mask) = first_missing(engine, word, bits, gap, next, end - 1)? else {
                    break;
                };
                mask
            } else {
                next
            };
            next = mask + 1;
            if entries.len() >= MAX_INSTANCES
                || parents.len().saturating_mul(entries.len() + 1) > MAX_CASES
            {
                return Err("private expansion budget exceeded".into());
            }
            let (assignment, values) = unpack(&slots, &widths, mask);
            let assignment = engine.bind(assignment);
            let mut fixed = Choices::Fixed(slots.clone(), values);
            let mut ids = vec![];
            let copy = ProofIndex::build(engine, index, Some(&mut ids), &mut fixed, refs)?;
            if ids != parents {
                return Err("private expansion changed occurrence links".into());
            }
            let same = proof.same_instance(engine, &copy)?;
            engine.exclude(
                and(assignment, not(same.clone())),
                "private instance changes a native observation",
            )?;
            if chunk.is_some() {
                missing = engine.bind(and(missing, not(same)));
                representatives.push(mask);
            }
            entries.push(copy);
        }
        if let Some(guard) = chunk {
            let residual = Residual::prove(
                engine,
                and(guard.clone(), missing.clone()),
                "uncovered private chunk",
            )?;
            guards.push(guard);
            chunks.push(PrivateChunk {
                start,
                end,
                representatives: entries.len(),
                residual,
            });
        }
    }
    let coverage = if packed.is_some() {
        // Independently close both the partition and the observation cover.
        let residual = Residual::prove(
            engine,
            or(not(combine(guards, false)), missing),
            "nonempty private residual",
        )?;
        Some(PrivateCoverage {
            representatives,
            chunks,
            residual,
        })
    } else {
        None
    };
    Ok(Batches {
        entries,
        parents,
        widths,
        coverage,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::whole_model::tree_verification::InputContract;
    use isla_lib::smt::{Config, Context};

    #[test]
    fn a_missing_chunk_or_single_omitted_assignment_cannot_claim_unsat() {
        let ctx = Context::new(Config::new());
        let mut engine = Engine::new(&ctx, &InputContract::fixed_length(1)).unwrap();
        let E::Var(low) = engine.packet_byte(0) else {
            unreachable!()
        };
        let E::Var(high) = engine.selector() else {
            unreachable!()
        };
        let slots = vec![((0, low), Ty::BitVec(8), low), ((0, high), Ty::Bool, high)];
        let word = pack(&slots);
        let low_chunk = E::Bvule(word.clone().into(), bits64(255, 9).into());
        assert!(Residual::prove(&mut engine, not(low_chunk), "missing chunk").is_err());
        let last = unpack(&slots, &[8, 1], 511).0;
        assert_eq!(
            first_missing(&mut engine, &word, 9, last.clone(), 256, 511).unwrap(),
            Some(511)
        );
        assert!(Residual::prove(&mut engine, last.clone(), "missing mask").is_err());
        let covered = not(eq(word, bits64(511, 9)));
        Residual::prove(&mut engine, and(last, covered), "wrong packing").unwrap();
    }
}
