//! The producer and the standalone checker share only the wire encoding.
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

pub const FORMAT: &str = "sailspan-cert-v2";

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Envelope<T> {
    pub format: String,
    pub sha256: String,
    pub certificate: T,
}

/// Sort object keys recursively so that independent producers need not
/// know Rust struct field order. Arrays retain their original order.
pub fn canonical(certificate: impl Serialize) -> serde_json::Result<serde_json::Value> {
    let mut payload = serde_json::to_value(certificate)?;
    payload.sort_all_objects();
    Ok(payload)
}

pub fn digest(policy: &str, payload: &serde_json::Value) -> serde_json::Result<String> {
    let mut hash = Sha256::new();
    hash.update(format!("{FORMAT}\n{policy}\n"));
    serde_json::to_writer(&mut hash, payload)?;
    Ok(hex::encode(hash.finalize()))
}

pub fn encode(policy: &str, certificate: impl Serialize) -> serde_json::Result<Vec<u8>> {
    let payload = canonical(certificate)?;
    serde_json::to_vec(&Envelope {
        format: FORMAT.into(),
        sha256: digest(policy, &payload)?,
        certificate: payload,
    })
}
