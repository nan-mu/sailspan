use super::*;
pub(super) fn access(
    r: &mut Arrival,
    offset: E,
    len: E,
    extent: u64,
    n: u32,
    helper: bool,
) -> Result<bool, String> {
    if r.decide(lt(len, add(offset.clone(), c(n.into()))))?
        || !r.decide(fits(offset.clone(), extent, n))?
    {
        if helper {
            return Err("packet key out of bounds".into());
        }
        let at = r.value(offset);
        r.fault(4, at, n)?;
        return Ok(false);
    }
    Ok(true)
}
