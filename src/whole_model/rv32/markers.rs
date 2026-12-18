//! Index possible observation sites at the physical ABI boundary.
use super::*;
/// Index the same markers in an unbound native template. This uses the
/// original register references and the expressions at the marker, never
/// the final result as evidence for an earlier observation.
pub(in crate::whole_model) fn index(
    engine: &Engine,
    _pc: u64,
    _before: &Frame,
    _after: &Frame,
    ids: &[usize],
    events: &[Event<B129>],
    first_marker: &mut Option<usize>,
) -> Result<
    (
        Vec<crate::whole_model::inference::NativeCandidate>,
        Option<crate::whole_model::inference::NativeMemory>,
    ),
    String,
> {
    let shared = engine.shared;
    let call = name(shared, "rv32_call_boundary")?;
    let finish = name(shared, "xdp_action")?;
    super::super::xdp::sites::index(call, finish, ids, events, first_marker)
}
