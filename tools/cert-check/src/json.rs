use super::{Certificate, Mode, cert_check, wire};

fn policy(mode: Mode) -> &'static str {
    match mode {
        Mode::Strict => "strict",
        Mode::Isolated => "isolated",
    }
}

/// Digest the version, caller-selected mode and canonical compact typed JSON.
/// A digest supplied independently can pin a particular input and both words.
pub fn sha256(mode: Mode, c: &Certificate) -> Result<String, serde_json::Error> {
    wire::digest(policy(mode), &wire::canonical(c)?)
}

/// Exporting binds the payload without making an assertion that it is valid.
pub fn export_json(mode: Mode, certificate: Certificate) -> Result<Vec<u8>, serde_json::Error> {
    wire::encode(policy(mode), certificate)
}

pub fn check_json(mode: Mode, bytes: &[u8], pin: Option<&str>) -> Result<Certificate, String> {
    let envelope: wire::Envelope<Certificate> =
        serde_json::from_slice(bytes).map_err(|e| e.to_string())?;
    if envelope.format != wire::FORMAT {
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
