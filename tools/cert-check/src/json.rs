use super::{Certificate, Mode, cert_check};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

const FORMAT: &str = "sailspan-cert-v1";

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Envelope {
    format: String,
    sha256: String,
    certificate: Certificate,
}

/// Digest the version, caller-selected mode and canonical compact typed JSON.
/// A digest supplied independently can pin a particular input and both words.
pub fn sha256(mode: Mode, c: &Certificate) -> Result<String, serde_json::Error> {
    let policy = match mode {
        Mode::Strict => "strict",
        Mode::Isolated => "isolated",
    };
    let mut hash = Sha256::new();
    hash.update(format!("{FORMAT}\n{policy}\n"));
    serde_json::to_writer(&mut hash, c)?;
    Ok(hex::encode(hash.finalize()))
}

/// Exporting binds the payload without making an assertion that it is valid.
pub fn export_json(mode: Mode, certificate: Certificate) -> Result<Vec<u8>, serde_json::Error> {
    serde_json::to_vec(&Envelope {
        format: FORMAT.into(),
        sha256: sha256(mode, &certificate)?,
        certificate,
    })
}

pub fn check_json(mode: Mode, bytes: &[u8], pin: Option<&str>) -> Result<Certificate, String> {
    let envelope: Envelope = serde_json::from_slice(bytes).map_err(|e| e.to_string())?;
    if envelope.format != FORMAT {
        return Err("unsupported certificate format".into());
    }
    let digest = sha256(mode, &envelope.certificate).map_err(|e| e.to_string())?;
    if envelope.sha256 != digest || pin.is_some_and(|p| p != digest) {
        return Err("certificate SHA-256 mismatch".into());
    }
    if !cert_check(mode, &envelope.certificate) {
        return Err("invalid finite certificate".into());
    }
    Ok(envelope.certificate)
}
