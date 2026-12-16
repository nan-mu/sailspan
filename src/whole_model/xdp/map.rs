use super::*;
pub(super) fn locate(r: &mut Arrival, a: E, n: u32, helper: bool) -> Result<(E, E, Value), String> {
    let m = sub(a.clone(), c(r.num(Field::MapValuesBase)?));
    if r.num(Field::MapBase)? == 0 || !r.decide(lt(m.clone(), c(2048)))? {
        return Err("unmapped XDP address".into());
    }
    let slot = E::Bvlshr(m.clone().into(), c(3).into());
    let off = E::Bvand(m.into(), c(7).into());
    let ptr = term(&r.get(Field::LastMapPtr)?)?;
    // A helper dereference needs the live slot, even when the
    // addressed slot independently permits an ordinary load.
    if helper {
        let relative = sub(ptr.clone(), c(r.num(Field::MapValuesBase)?));
        let aligned = eq(low(ptr.clone(), 3), bits64(0, 3));
        if !r.decide(and(aligned, lt(relative, c(2048))))? {
            return Err("stale map key".into());
        }
    }
    let recent = r.decide(and(
        not(eq(ptr.clone(), c(0))),
        lt(sub(a.clone(), ptr.clone()), c(8)),
    ))?;
    if !r.decide(fits(off.clone(), r.num(Field::MapValueWidth)?, n))? {
        return Err("map value width".into());
    }
    let business = if !recent || helper {
        if !r.decide(lt(slot.clone(), c(r.num(Field::MapEntries)?)))? {
            return Err("map slot outside contract".into());
        }
        let present = r.read(Field::MapPresent, slot.clone())?;
        if !r.decide(eq(term(&present)?, bits64(1, 1)))? {
            return Err("map slot absent".into());
        }
        let key = r.read(Field::MapKeys, slot.clone())?;
        if helper && (!recent || !r.decide(eq(term(&key)?, term(&r.get(Field::LastMapKey)?)?))?) {
            return Err("stale map key".into());
        }
        key
    } else {
        r.get(Field::LastMapKey)?
    };
    Ok((slot, off, business))
}
pub(super) fn lookup(r: &mut Arrival, key: &Value) -> Result<Option<E>, String> {
    let entries = r.num(Field::MapEntries)?;
    let slot = if matches!(r.get(Field::MapIsArray)?, Value::Bool(true)) {
        let key = ext(term(key)?, 32);
        r.decide(lt(key.clone(), c(entries)))?.then_some(key)
    } else {
        let mut found = None;
        for i in 0..entries {
            let member = term(&r.read(Field::MapPresent, c(i))?)?;
            let entry = term(&r.read(Field::MapKeys, c(i))?)?;
            if r.decide(and(eq(member, bits64(1, 1)), eq(entry, term(key)?)))? {
                if found.is_some() {
                    return Err("duplicate hash key".into());
                }
                found = Some(c(i));
            }
        }
        found
    };
    Ok(slot)
}
