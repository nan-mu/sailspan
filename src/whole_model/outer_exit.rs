//! An outer exit is a precondition of the loaded program, supplied by a
//! trusted generator or loader. Untrusted job files have no way to declare one.
use super::{Binding, Isa, Limits, image::Image, validate_binding};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;

/// The complete subject of a return proof. Offsets in the proof are relative
/// to the loaded code base. The contract covers every admitted initial state,
/// even when a particular analysis subsequently fixes some input values.
pub struct ExitSubject<'a> {
    pub binding: &'a Binding,
    pub limits: &'a Limits,
    pub machine: &'a [u8],
    pub layout: Option<&'a str>,
    pub entry: u64,
    pub model_sha256: String,
    pub linked_sha256: String,
}

/// External trust boundary. For every reported offset, the adapter must
/// guarantee that *every* legal arrival returns to the outer caller under
/// this exact image, model, configuration and entry convention. The value
/// identifies the generator version and its external premise or proof. Checking
/// that the instruction uses the link register does not establish this.
///
/// The library checks subject identity and the native return form. It cannot
/// establish the truth of an assertion made by an untrusted implementation.
pub trait TrustedOuterExits {
    fn certify(&self, subject: &ExitSubject<'_>) -> Result<BTreeMap<u64, String>, String>;
}

#[derive(Clone, Debug)]
pub(super) struct Certificate {
    subject: [u8; 32],
    evidence: BTreeMap<u64, String>,
}

impl<'a> ExitSubject<'a> {
    fn new(
        machine: &'a [u8],
        layout: Option<&'a str>,
        binding: &'a Binding,
        limits: &'a Limits,
        image: &Image,
    ) -> Result<Self, String> {
        if !matches!(binding.isa, Isa::Rv32) {
            return Err("this model has no indirect outer return convention".into());
        }
        let linked = serde_json::to_vec(image).map_err(|e| e.to_string())?;
        Ok(Self {
            binding,
            limits,
            machine,
            layout,
            entry: image.entry,
            model_sha256: binding.isa.model_sha256(),
            linked_sha256: format!("{:x}", Sha256::digest(linked)),
        })
    }

    fn identity(&self) -> Result<[u8; 32], String> {
        // The model includes its extension configuration. Version the
        // loader's entry convention separately from the Sail semantics.
        let key = serde_json::to_vec(&(
            "rv32imc-xdp-outer-v1",
            self.binding,
            self.limits,
            self.entry,
            &self.model_sha256,
            &self.linked_sha256,
            Sha256::digest(self.machine).as_slice(),
            self.layout,
        ))
        .map_err(|e| e.to_string())?;
        Ok(Sha256::digest(key).into())
    }
}

impl Binding {
    /// Bind externally proven returns. Rechecking another image, model,
    /// layout, convention or contract requires new evidence. Serializing a
    /// binding drops the trust grant.
    pub fn bind_outer_exits(
        &mut self,
        machine: &[u8],
        layout: Option<&str>,
        limits: &Limits,
        verifier: &impl TrustedOuterExits,
    ) -> Result<(), String> {
        self.outer_exits = None;
        validate_binding(self, limits, machine.len())?;
        let image = Image::load_with_layout(machine, self, layout, limits.map.as_ref())?;
        let subject = ExitSubject::new(machine, layout, self, limits, &image)?;
        let evidence = verifier.certify(&subject)?;
        for (&offset, basis) in &evidence {
            if basis.trim().is_empty() {
                return Err(format!(
                    "missing outer exit justification at offset {offset}"
                ));
            }
            if !self
                .code_base
                .checked_add(offset)
                .is_some_and(|pc| image.instructions.contains_key(&pc))
            {
                return Err(format!(
                    "outer exit is outside the instruction table at offset {offset}"
                ));
            }
        }
        self.outer_exits = Some(Certificate {
            subject: subject.identity()?,
            evidence,
        });
        Ok(())
    }
}

pub(super) fn check(
    machine: &[u8],
    binding: &Binding,
    limits: &Limits,
    layout: Option<&str>,
    image: &mut Image,
) -> Result<(), String> {
    if let Some(certificate) = &binding.outer_exits {
        let current = ExitSubject::new(machine, layout, binding, limits, image)?;
        if current.identity()? != certificate.subject {
            return Err("outer exit proof subject changed; recheck the binding".into());
        }
        image.outer_exits.clone_from(&certificate.evidence);
    }
    Ok(())
}

/// A certificate permits structural decoding. It never substitutes the
/// advertised target for the one actually computed by the loaded model.
pub(super) fn agrees_with_return(
    actual: &super::Value,
    solver: &mut isla_lib::smt::Solver<isla_lib::bitvector::b129::B129>,
    offset: u64,
) -> Result<bool, String> {
    use isla_lib::{
        smt::{
            SmtResult,
            smtlib::{Exp, bits64},
        },
        source_loc::SourceLoc,
    };
    let mismatch = Exp::Neq(
        crate::relation::value_smt(actual)?.into(),
        bits64(0xffff_fffe, 64).into(),
    );
    match solver.check_sat_with(&mismatch, SourceLoc::unknown()) {
        SmtResult::Unsat => Ok(true),
        SmtResult::Unknown => Ok(false),
        SmtResult::Sat => Err(format!(
            "outer exit contract conflict at offset {offset}: native target can differ from 0xfffffffe"
        )),
    }
}
