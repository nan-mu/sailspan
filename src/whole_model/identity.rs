//! A structural lockstep lemma for two mapless loaded eBPF programs.
use serde::Serialize;

use super::{Binding, Isa, Limits, image::Image};

/// A match of the transition inputs. Termination and model support are
/// separate obligations for any full-domain verdict.
#[derive(Debug, Serialize)]
pub struct EqualStep {
    pub entry_pc: u64,
    pub instructions: usize,
}

/// Check exact equality of the transition inputs to the shared Sail model.
///
/// On equal initial state, each fetch supplies the same model, PC and operands.
/// Induction therefore couples every step and its ordered observations,
/// including termination if it occurs. Source file offsets and analysis region
/// boundaries are provenance and execution strategy, respectively. This lemma
/// does not establish that the explorer can follow every successor or that every
/// execution terminates.
pub fn equal_ebpf_steps(
    left: (&str, &[u8], &Binding, Option<&str>),
    right: (&str, &[u8], &Binding, Option<&str>),
    limits: &Limits,
) -> Result<EqualStep, String> {
    let (left_ir, left_bytes, left, left_layout) = left;
    let (right_ir, right_bytes, right, right_layout) = right;
    if left_ir != right_ir
        || !matches!((left.isa, right.isa), (Isa::Ebpf, Isa::Ebpf))
        || limits.map.is_some()
        || left.map.is_some()
        || right.map.is_some()
        || left.lookup_target.is_some()
        || right.lookup_target.is_some()
        || left.code_base != 0
        || right.code_base != 0
        || left.packet_base != right.packet_base
        || left.ctx_base != right.ctx_base
        || left.stack_top != right.stack_top
        || left.parameter_registers != right.parameter_registers
    {
        return Err("shared mapless eBPF transition inputs required".into());
    }
    // Validate both bindings, including the actual contract's packet extent.
    // This check is independent of the Sail backing vector's capacity.
    let end = left
        .packet_base
        .checked_add(
            limits
                .packet_capacity
                .try_into()
                .map_err(|_| "packet extent overflow")?,
        )
        .ok_or("packet extent overflow")?;
    let ctx_end = left
        .ctx_base
        .checked_add(16)
        .ok_or("context extent overflow")?;
    let stack_base = left
        .stack_top
        .checked_sub(super::STACK_SIZE as u64)
        .ok_or("stack extent underflow")?;
    let mut objects = [
        (left.packet_base, end),
        (left.ctx_base, ctx_end),
        (stack_base, left.stack_top),
    ];
    objects.sort_unstable();
    if objects[0].0 == 0
        || objects.windows(2).any(|pair| pair[0].1 > pair[1].0)
        || end > u64::from(u32::MAX)
    {
        return Err("packet, context and stack binding is invalid".into());
    }
    let mut registers = std::collections::BTreeSet::new();
    if limits.parameters.keys().ne(left.parameter_registers.keys())
        || limits.parameters.iter().any(|(name, width)| {
            let reg = left.parameter_registers[name];
            name.is_empty()
                || !name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
                || !(1..=64).contains(width)
                || !(2..10).contains(&reg)
                || !registers.insert(reg)
        })
    {
        return Err("eBPF parameter binding is invalid".into());
    }
    let left = Image::load_with_layout(left_bytes, left, left_layout, None)?;
    let right = Image::load_with_layout(right_bytes, right, right_layout, None)?;
    if left.entry != right.entry || left.rodata != right.rodata {
        return Err("entry PC or read-only data differs".into());
    }
    if left.instructions.len() != right.instructions.len() {
        return Err("instruction counts differ".into());
    }
    for ((left_pc, left), (right_pc, right)) in left.instructions.iter().zip(&right.instructions) {
        if left_pc != right_pc
            || left.word != right.word
            || left.extra != right.extra
            || left.unresolved.is_some()
            || right.unresolved.is_some()
        {
            return Err(format!(
                "transition operands differ or are unresolved at {left_pc:#x}/{right_pc:#x}"
            ));
        }
    }
    Ok(EqualStep {
        entry_pc: left.entry,
        instructions: left.instructions.len(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use object::{Architecture, BinaryFormat, Endianness, SectionKind};

    #[test]
    fn binds_relocated_file_positions_and_compares_instruction_operands() {
        let raw = [
            0xb7, 0, 0, 0, 2, 0, 0, 0, // r0 = 2
            0x95, 0, 0, 0, 0, 0, 0, 0, // exit
        ];
        let mut elf =
            object::write::Object::new(BinaryFormat::Elf, Architecture::Bpf, Endianness::Little);
        let section = elf.add_section(Vec::new(), b"xdp".to_vec(), SectionKind::Text);
        elf.append_section_data(section, &raw, 8);
        let elf = elf.write().unwrap();
        let mut left = Binding::new(Isa::Ebpf, "xdp".into());
        left.packet_base = 0x20000;
        let right = Binding {
            entry: "0".into(),
            ..left.clone()
        };
        let layout = r#"{
            "schema":"libbpf-mcu.portable-image.v1","program":"test","mode":"ebpf",
            "base":0,"entry_offset":0,"alignment":8,"maps":[],"fixups":[],
            "regions":[{"name":"xdp","kind":"code","offset":0,"size":16,"alignment":8}]
        }"#;
        let limits = Limits {
            packet_capacity: 8258,
            ..Limits::default()
        };
        let model = include_str!("../../model/xdp.ir");
        let a = (model, elf.as_slice(), &left, None);
        let proof = equal_ebpf_steps(a, (model, &raw, &right, Some(layout)), &limits).unwrap();
        assert_eq!(proof.instructions, 2);

        let mut changed = raw;
        changed[4] = 3;
        assert!(equal_ebpf_steps(a, (model, &changed, &right, Some(layout)), &limits).is_err());

        let overlapped = Binding {
            packet_base: 0x1000,
            ..left.clone()
        };
        let overlapped_raw = Binding {
            entry: "0".into(),
            ..overlapped.clone()
        };
        assert!(
            equal_ebpf_steps(
                (model, &elf, &overlapped, None),
                (model, &raw, &overlapped_raw, Some(layout)),
                &limits
            )
            .is_err()
        );
    }
}
