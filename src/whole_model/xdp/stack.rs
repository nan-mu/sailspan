use super::*;
pub(super) fn initialized(r: &mut Arrival, base: &E, n: u32) -> Result<bool, String> {
    for j in 0..n {
        let bit = r.read(Field::StackInitialized, add(base.clone(), c(j.into())))?;
        if !r.decide(eq(term(&bit)?, bits64(1, 1)))? {
            return Ok(false);
        }
    }
    Ok(true)
}
