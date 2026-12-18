//! Translate eBPF's typed authority, 512-byte frame and r0 result.
use super::*;
use crate::whole_model::xdp::{Call, Request};
use isla_lib::smt::Event;

pub(in crate::whole_model) fn request(
    shared: &State,
    event: &Event<B129>,
    top: u64,
) -> Result<Request, String> {
    match event {
        Event::ReadMem { address, bytes, .. } => Ok(Request::Read {
            address: address.clone(),
            bytes: *bytes,
        }),
        Event::WriteMem {
            address,
            bytes,
            data,
            ..
        } => Ok(Request::Write {
            address: address.clone(),
            bytes: *bytes,
            data: data.clone(),
        }),
        Event::WriteReg(_, _, Value::Struct(fields)) => {
            let get = |k| {
                fields
                    .get(&name(shared, k)?)
                    .cloned()
                    .ok_or_else(|| format!("missing eBPF call field {k}"))
            };
            Ok(Request::Lookup(Call {
                id: get("id")?,
                handle: get("handle")?,
                address: get("key_addr")?,
                base: bv(top.checked_sub(512).ok_or("eBPF frame underflow")?, 64),
                top: get("frame_top")?,
                result_bits: 64,
            }))
        }
        _ => Err("invalid eBPF boundary".into()),
    }
}
