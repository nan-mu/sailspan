//! Published encoding and resolved control transfers. The execution ISA
//! remains RV32IMC for both producer modes.
use std::{
    collections::{BTreeMap, BTreeSet},
    ops::Range,
};

use riscv_isa::{Instruction as Op, Target, decode_le_bytes};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

use super::{Binding, Instruction, Isa, portable};

#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
pub enum Rv32Format {
    #[serde(rename = "rv32im-le")]
    Im,
    #[serde(rename = "rv32imc-le")]
    Imc,
}

#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(tag = "kind", deny_unknown_fields)]
pub enum InternalJump {
    /// All positions are byte offsets in the producer's unrelocated image.
    #[serde(rename = "auipc-jalr")]
    AuipcJalr { at: u32, target: u32, rd: u32 },
}

/// A portable input uses the format and both digests from the same
/// release index. Raw instruction streams carry no producer privileges.
#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(tag = "mode", rename_all = "kebab-case", deny_unknown_fields)]
pub enum Rv32Input {
    Raw {
        format: Rv32Format,
    },
    Jit {
        format: Rv32Format,
        image_sha256: String,
        layout_sha256: String,
        #[serde(default)]
        internal_jumps: Vec<InternalJump>,
    },
    LlvmAot {
        format: Rv32Format,
        image_sha256: String,
        layout_sha256: String,
    },
}

impl Binding {
    pub fn rv32_raw(entry: String, format: Rv32Format) -> Self {
        let mut binding = Self::new(Isa::Rv32, entry);
        binding.rv32 = Some(Rv32Input::Raw { format });
        binding
    }
}

impl Rv32Input {
    pub(super) fn verify<'a>(
        &'a self,
        bytes: &[u8],
        layout: Option<&str>,
        portable: Option<&portable::Bound>,
    ) -> Result<(Rv32Format, &'a [InternalJump]), String> {
        let (format, expected_image, expected_layout, jumps) = match (self, portable) {
            (Self::Raw { format }, None) if layout.is_none() => return Ok((*format, &[])),
            (
                Self::Jit {
                    format: Rv32Format::Im,
                    image_sha256,
                    layout_sha256,
                    internal_jumps,
                },
                Some(bound),
            ) if bound.jit_frame => (
                Rv32Format::Im,
                image_sha256,
                layout_sha256,
                internal_jumps.as_slice(),
            ),
            (
                Self::LlvmAot {
                    format: Rv32Format::Imc,
                    image_sha256,
                    layout_sha256,
                },
                Some(bound),
            ) if !bound.jit_frame => (Rv32Format::Imc, image_sha256, layout_sha256, &[][..]),
            _ => return Err("RV32 release mode, format and layout disagree".into()),
        };
        if *expected_image != format!("{:x}", Sha256::digest(bytes)) {
            return Err("RV32 image SHA-256 mismatch".into());
        }
        let layout = layout.ok_or("missing RV32 release layout")?;
        if *expected_layout != format!("{:x}", Sha256::digest(layout.as_bytes())) {
            return Err("RV32 layout SHA-256 mismatch".into());
        }
        Ok((format, jumps))
    }
}

/// Evidence for the lower instruction of a verified producer pair.
/// Instruction PCs and targets here are linked addresses.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
pub enum LinkedPair {
    Internal { target: u64 },
    Dispatcher { target: u64 },
}

#[derive(Default)]
pub(super) struct Directory {
    pub instructions: BTreeMap<u64, Instruction>,
    pub pairs: BTreeMap<u64, LinkedPair>,
    pub additional_entries: BTreeMap<u64, String>,
    pub link_errors: Vec<String>,
}

impl Directory {
    pub(super) fn read(
        bytes: &[u8],
        code: &[Range<usize>],
        format: Rv32Format,
        binding: &Binding,
        portable: Option<&portable::Bound>,
        jumps: &[InternalJump],
    ) -> Result<Self, String> {
        let base = binding.code_base;
        let target = Target {
            m: true,
            c: format == Rv32Format::Imc,
            ..Default::default()
        };
        let mut table = Self::default();
        let mut decoded = BTreeMap::new();
        let mut streams = code.to_vec();
        if let Some(entries) = &binding.rv32_entries {
            for (&offset, basis) in &entries.offsets {
                let start = usize::try_from(offset).map_err(|_| "entry offset overflow")?;
                let Some(region) = code.iter().find(|r| r.contains(&start)) else {
                    return Err(format!("additional entry outside code at offset {offset}"));
                };
                if basis.trim().is_empty()
                    || !start.is_multiple_of(2)
                    || (format == Rv32Format::Im && !(start - region.start).is_multiple_of(4))
                {
                    return Err(format!(
                        "unjustified or misaligned additional entry at offset {offset}"
                    ));
                }
                // Keep the grant even if a regular stream already includes
                // this PC: it must not bypass the producer's upper instruction.
                table
                    .additional_entries
                    .insert(base + offset, basis.clone());
                streams.push(start..region.end);
            }
        }
        for region in streams {
            let mut offset = region.start;
            while offset < region.end && !decoded.contains_key(&(base + offset as u64)) {
                let rest = &bytes[offset..region.end];
                let (op, size, unresolved) = match decode_le_bytes(rest, &target) {
                    Some((Op::UNIMP, n)) => (
                        Op::UNIMP,
                        n,
                        Some("unsupported RV32 encoding (UNIMP)".into()),
                    ),
                    Some((op, n)) => (op, n, None),
                    None => (
                        Op::UNIMP,
                        rest.len(),
                        Some("truncated RV32 instruction at code boundary".into()),
                    ),
                };
                let mut raw = [0; 4];
                raw[..size].copy_from_slice(&rest[..size]);
                let file_offset = offset as u64;
                let pc = base + file_offset;
                table.instructions.insert(
                    pc,
                    Instruction {
                        word: u32::from_le_bytes(raw).into(),
                        extra: size as u64,
                        file_offset,
                        unresolved,
                        read_only_offset: None,
                    },
                );
                decoded.insert(pc, op);
                offset += size;
            }
        }
        if let Some(bound) = portable {
            for &word in &bound.relocated_words {
                if !table
                    .instructions
                    .get(&word)
                    .is_some_and(|i| i.extra == 4 && i.unresolved.is_none())
                {
                    table.link_errors.push(format!(
                        "relocation is not a full instruction at offset {}",
                        word - base
                    ));
                }
            }
            for &lower in &bound.helper_calls {
                let target = binding.lookup_target.ok_or("missing dispatcher ABI")?;
                let (rs, upper) = match decoded.get(&(lower - 4)) {
                    Some(Op::AUIPC { rd: 1, imm }) if !bound.jit_frame => {
                        (1, ((lower - 4) as u32).wrapping_add(imm << 12))
                    }
                    Some(Op::LUI { rd: 6, imm }) if bound.jit_frame => (6, imm << 12),
                    _ => {
                        table.link_errors.push(format!(
                            "bad dispatcher upper instruction at offset {}",
                            lower - base - 4
                        ));
                        continue;
                    }
                };
                if !matches!(decoded.get(&lower), Some(Op::JALR {rd: 1, rs1, offset})
                    if *rs1 == rs && u64::from(upper.wrapping_add_signed(*offset)) == target)
                {
                    table
                        .link_errors
                        .push(format!("bad dispatcher target at offset {}", lower - base));
                    continue;
                }
                table.pairs.insert(lower, LinkedPair::Dispatcher { target });
            }
            for jump in jumps {
                if let Err(problem) =
                    table.resolve(base, code, jump, &decoded, &bound.relocated_words)
                {
                    table.link_errors.push(problem);
                }
            }
        }
        for pc in table.additional_entries.keys() {
            if table.pairs.contains_key(pc) {
                return Err(format!(
                    "additional entry at {pc:#x} bypasses the upper instruction of a linked pair"
                ));
            }
        }
        Ok(table)
    }

    fn resolve(
        &mut self,
        base: u64,
        code: &[Range<usize>],
        jump: &InternalJump,
        decoded: &BTreeMap<u64, Op>,
        relocated: &BTreeSet<u64>,
    ) -> Result<(), String> {
        let &InternalJump::AuipcJalr { at, target, rd } = jump;
        let first = base + u64::from(at);
        let lower = first + 4;
        let dest = base + u64::from(target);
        let fail = |why| format!("invalid internal jump at offset {at}: {why}");
        if rd != 0
            || !code.iter().any(|r| {
                r.contains(&(at as usize))
                    && (at as usize - r.start).is_multiple_of(4)
                    && r.end as u64 >= u64::from(at) + 8
            })
            || relocated.contains(&first)
            || relocated.contains(&lower)
            || self.pairs.contains_key(&lower)
        {
            return Err(fail("unexpected register, position or conflicting record"));
        }
        let (
            Some(Op::AUIPC { rd: 6, imm }),
            Some(Op::JALR {
                rd: 0,
                rs1: 6,
                offset,
            }),
        ) = (decoded.get(&first), decoded.get(&lower))
        else {
            return Err(fail("expected AUIPC t1 and JALR zero, offset(t1)"));
        };
        // This publisher patches the exact signed displacement before
        // hardware clears bit zero. Do not accept a corrupted low bit.
        let actual = (first as u32)
            .wrapping_add(imm << 12)
            .wrapping_add_signed(*offset);
        if u64::from(actual) != dest
            || !self
                .instructions
                .get(&dest)
                .is_some_and(|i| i.unresolved.is_none())
        {
            return Err(fail("decoded displacement or destination is inconsistent"));
        }
        self.pairs
            .insert(lower, LinkedPair::Internal { target: dest });
        Ok(())
    }
}
