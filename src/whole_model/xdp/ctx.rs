use super::*;
pub(super) fn read(r: &mut Arrival, at: E, packet: u64, len: &E) -> Result<E, String> {
    if !r.decide(lt(at.clone(), c(8)))? {
        return term(&r.read(Field::CtxExtra, at)?);
    }
    let (word, index) = if r.decide(lt(at.clone(), c(4)))? {
        (c(packet), at)
    } else {
        (add(c(packet), len.clone()), sub(at, c(4)))
    };
    Ok(low(
        E::Bvlshr(word.into(), E::Bvshl(index.into(), c(3).into()).into()),
        8,
    ))
}
