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
    // Only the typed executor seeds Registers::entry with per-PC read-only
    // bindings. A literal LDDW can have the same bits as a relocated pointer.
    let typed = left_ir == super::ebpf::IR;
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
        if typed && left.read_only_offset != right.read_only_offset {
            return Err(format!("read-only pointer binding differs at {left_pc:#x}"));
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
    use crate::whole_model::{ebpf, execute};
    use object::{
        Architecture, BinaryFormat, Endianness, RelocationFlags, SectionKind,
        elf::R_BPF_64_64,
        write::{Object, Relocation},
    };

    // Both LDDWs load the same address after linking. Move the only relocation
    // between r2 and r3 so both images still have the same read-only object.
    fn read_only_elf(relocate_r2: bool) -> Vec<u8> {
        let mut elf = Object::new(BinaryFormat::Elf, Architecture::Bpf, Endianness::Little);
        let code = elf.add_section(vec![], b"xdp".to_vec(), SectionKind::Text);
        let data = elf.add_section(vec![], b".rodata".to_vec(), SectionKind::ReadOnlyData);
        elf.append_section_data(data, &[2], 1);
        let symbol = elf.section_symbol(data);
        // LDDW r2, LDDW r3, r0 = *(u8 *)(r2 + 0), EXIT.
        let mut words = [0x0218u64, 0, 0x0318, 0, 0x2071, 0x95];
        let (offset, literal_slot) = if relocate_r2 { (0, 2) } else { (16, 0) };
        // Under the default binding the read-only object starts at 0x4000.
        words[literal_slot] |= 0x4000 << 32;
        elf.append_section_data(code, words.map(u64::to_le_bytes).as_flattened(), 8);
        elf.add_relocation(
            code,
            Relocation {
                offset,
                symbol,
                addend: 0,
                flags: RelocationFlags::Elf {
                    r_type: R_BPF_64_64,
                },
            },
        )
        .unwrap();
        elf.write().unwrap()
    }

    #[test]
    fn typed_steps_require_the_same_read_only_pointer_bindings() {
        let binding = Binding::new(Isa::Ebpf, "xdp".into());
        let limits = Limits {
            packet_capacity: 0,
            ..Limits::default()
        };
        let pointer = read_only_elf(true);
        let scalar = read_only_elf(false);
        let run = |bytes| execute(ebpf::IR, bytes, &binding, &limits, None).unwrap();
        let loaded = run(&pointer);
        assert!(loaded.obligations.is_empty());
        assert_eq!(loaded.paths.len(), 1);
        let events = &loaded.paths[0].observations;
        assert_eq!(events.len(), 2);
        assert_eq!(events[0].kind, "rodata_read");
        assert_eq!(events[1].kind, "finish");
        // A missing pointer binding leaves the access unresolved.
        let pending = run(&scalar);
        assert!(pending.paths.is_empty());
        assert!(
            pending
                .obligations
                .iter()
                .any(|o| o.detail.contains("no XDP pointer provenance for r2"))
        );

        let compare = |ir, right| {
            equal_ebpf_steps(
                (ir, &pointer, &binding, None),
                (ir, right, &binding, None),
                &limits,
            )
        };
        compare(ebpf::IR, &pointer).unwrap();
        // The address-based model consumes the same linked words on both sides.
        compare(include_str!("../../model/ebpf-xdp.ir"), &scalar).unwrap();
        compare(ebpf::IR, &scalar).unwrap_err();
    }
}
