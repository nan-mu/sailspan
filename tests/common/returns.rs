//! Explicit assumptions for small assembly examples with audited control flow.
//! No inference from the opcode, a register value, or an executed trace.
use super::whole_model::{Binding, ExitSubject, Limits, TrustedOuterExits};
use std::collections::BTreeMap;

struct Fixture<'a> {
    code: &'a [u8],
    offsets: &'a [u64],
    basis: &'a str,
}

impl TrustedOuterExits for Fixture<'_> {
    fn certify(&self, subject: &ExitSubject<'_>) -> Result<BTreeMap<u64, String>, String> {
        assert_eq!(subject.machine, self.code);
        assert!(subject.layout.is_none());
        assert_eq!(subject.entry, subject.binding.code_base);
        Ok(self
            .offsets
            .iter()
            .map(|&off| (off, self.basis.into()))
            .collect())
    }
}

pub fn bind(
    binding: &Binding,
    limits: &Limits,
    code: &[u8],
    offsets: &[u64],
    basis: &str,
) -> Binding {
    let mut binding = binding.clone();
    binding
        .bind_outer_exits(
            code,
            None,
            limits,
            &Fixture {
                code,
                offsets,
                basis,
            },
        )
        .unwrap();
    binding
}

/// For explicitly inspected leaf routines. These test programs have no
/// link writes on any path, including paths that skip the final return.
#[allow(dead_code)]
pub fn leaf(binding: &Binding, limits: &Limits, code: &[u8], offsets: &[u64]) -> Binding {
    bind(
        binding,
        limits,
        code,
        offsets,
        "leaf routine: no call or other write to ra on any entry path",
    )
}
