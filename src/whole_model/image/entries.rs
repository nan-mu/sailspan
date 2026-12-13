//! Additional instruction starts come from a checked producer premise.
//! Decoding a direct target is never evidence for such a premise.
use super::{Binding, Image, Isa, MapContract};
use crate::whole_model::{Limits, validate_binding};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;

/// Verify the producer's records for exactly these bytes, layout and
/// encoding. Return image-relative byte offsets and an auditable basis.
/// The loader checks placement, format, decoding and all control transfers.
/// It cannot prove that an untrusted implementation has seen the producer.
pub trait TrustedRv32Entries {
    fn certify(
        &self,
        binding: &Binding,
        machine: &[u8],
        layout: Option<&str>,
    ) -> Result<BTreeMap<u64, String>, String>;
}

#[derive(Clone, Debug)]
pub(in crate::whole_model) struct EntryRecord {
    identity: [u8; 32],
    pub(super) offsets: BTreeMap<u64, String>,
}

fn identity(
    binding: &Binding,
    machine: &[u8],
    layout: Option<&str>,
    map: Option<&MapContract>,
) -> Result<[u8; 32], String> {
    // Include all inputs to relocation. The two trusted grants themselves
    // are never deserialized or included in the public binding.
    let subject = serde_json::to_vec(&(
        "rv32imc-xdp-entries-v1",
        binding,
        binding.isa.model_sha256(),
        Sha256::digest(machine).as_slice(),
        layout,
        map,
    ))
    .map_err(|e| e.to_string())?;
    Ok(Sha256::digest(subject).into())
}

impl EntryRecord {
    pub(super) fn check(
        &self,
        binding: &Binding,
        machine: &[u8],
        layout: Option<&str>,
        map: Option<&MapContract>,
    ) -> Result<(), String> {
        if self.identity != identity(binding, machine, layout, map)? {
            return Err("additional entry subject changed; recheck the binding".into());
        }
        Ok(())
    }
}

impl Binding {
    /// Bind all supplementary starts before certifying outer exits. This
    /// operation always revokes the previous return and entry evidence,
    /// including on failure. Normal instruction streams cannot be removed.
    pub fn bind_rv32_entries(
        &mut self,
        machine: &[u8],
        layout: Option<&str>,
        limits: &Limits,
        verifier: &impl TrustedRv32Entries,
    ) -> Result<(), String> {
        self.outer_exits = None;
        self.rv32_entries = None;
        if !matches!(self.isa, Isa::Rv32) {
            return Err("additional RV32 entry on a non-RV32 program".into());
        }
        validate_binding(self, limits, machine.len())?;
        let map = limits.map.as_ref();
        let offsets = verifier.certify(self, machine, layout)?;
        let mut candidate = self.clone();
        candidate.rv32_entries = Some(EntryRecord {
            identity: identity(self, machine, layout, map)?,
            offsets,
        });
        Image::load_with_layout(machine, &candidate, layout, map)?;
        self.rv32_entries = candidate.rv32_entries;
        Ok(())
    }
}
