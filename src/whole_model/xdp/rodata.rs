use super::*;
pub(super) fn access(r: &mut Arrival, off: E, n: u32, writing: bool) -> Result<bool, String> {
    let hit = r.decide(fits(off, r.num(Field::RodataLen)?, n))?;
    if hit && writing {
        return Err("write to read-only data".into());
    }
    Ok(hit)
}
