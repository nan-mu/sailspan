use super::*;
use object::{Architecture, BinaryFormat, Endianness, SectionKind};

fn elf(slots: &[[u8; 8]]) -> Vec<u8> {
    let mut object =
        object::write::Object::new(BinaryFormat::Elf, Architecture::Bpf, Endianness::Little);
    let sec = object.add_section(Vec::new(), b"xdp".to_vec(), SectionKind::Text);
    object.append_section_data(sec, &slots.concat(), 8);
    object.write().unwrap()
}

#[test]
fn boundaries_can_target_boundaries_without_ordinary_nodes() {
    // JA crosses the first exit. No synthetic node should absorb an exit.
    let exit = [0x95, 0, 0, 0, 0, 0, 0, 0];
    let bytes = elf(&[[0x05, 0, 1, 0, 0, 0, 0, 0], exit, exit]);
    let program = inspect(&bytes).unwrap();
    assert!(program.nodes.is_empty());
    assert_eq!(program.boundaries.len(), 3);
    assert_eq!(program.boundaries[0].target, Some(2));
    assert_eq!(program.instructions[2].slot, 2);
}

fn external_call_object() -> Vec<u8> {
    use object::write::{Relocation, Symbol, SymbolSection};
    use object::{RelocationFlags, SymbolFlags, SymbolScope};
    let mut object =
        object::write::Object::new(BinaryFormat::Elf, Architecture::Bpf, Endianness::Little);
    let sec = object.add_section(Vec::new(), b"xdp".to_vec(), SectionKind::Text);
    // Pseudo-call -1 has an external relocation. Treating it as relative would point to itself.
    object.append_section_data(
        sec,
        &[
            0x85, 0x10, 0, 0, 255, 255, 255, 255, 0x95, 0, 0, 0, 0, 0, 0, 0,
        ],
        8,
    );
    let symbol = object.add_symbol(Symbol {
        name: b"external".to_vec(),
        value: 0,
        size: 0,
        kind: SymbolKind::Text,
        scope: SymbolScope::Unknown,
        weak: false,
        section: SymbolSection::Undefined,
        flags: SymbolFlags::None,
    });
    object
        .add_relocation(
            sec,
            Relocation {
                offset: 0,
                symbol,
                addend: 0,
                flags: RelocationFlags::Elf { r_type: 10 },
            },
        )
        .unwrap();
    object.write().unwrap()
}

#[test]
fn external_call_relocation_preserves_the_symbol_and_continuation() {
    let program = inspect(&external_call_object()).unwrap();
    assert_eq!(program.instructions[0].relocations[0].symbol, "external");
    let call = &program.boundaries[0];
    assert_eq!(call.kind, BoundaryKind::Call);
    assert_eq!(call.target, None);
    assert_eq!(call.next, Some(1));
    assert!(call.unresolved.as_deref().unwrap().contains("external"));
}

#[test]
fn listing_preserves_comparison_width_sign_and_register_operands() {
    let exit = [0x95, 0, 0, 0, 0, 0, 0, 0];
    let program = inspect(&elf(&[[0xce, 0x21, 1, 0, 0, 0, 0, 0], exit, exit])).unwrap();
    assert_eq!(program.instructions[0].disassembly, "if w1 s< w2 goto +1");
}

#[test]
fn jump_into_a_continuation_and_truncated_lddw_are_rejected() {
    let first = [0x18, 1, 0, 0, 0, 0, 0, 0];
    // JA at slot 0 skips the first half of the LDDW at slots 1–2.
    let wide_continuation = [0; 8];
    let err = inspect(&elf(&[
        [0x05, 0, 1, 0, 0, 0, 0, 0],
        first,
        wide_continuation,
    ]))
    .unwrap_err();
    assert!(err.to_string().contains("xdp slot 0: target slot 2"));
    assert!(
        inspect(&elf(&[first]))
            .unwrap_err()
            .to_string()
            .contains("xdp slot 0: truncated LDDW")
    );
}

#[test]
fn section_symbol_call_relocation_splits_the_destination_section() {
    use object::RelocationFlags;
    use object::write::Relocation;
    let mut object =
        object::write::Object::new(BinaryFormat::Elf, Architecture::Bpf, Endianness::Little);
    let caller = object.add_section(vec![], b"caller".to_vec(), SectionKind::Text);
    let callee = object.add_section(vec![], b"callee".to_vec(), SectionKind::Text);
    let mov = [0xb7, 0, 0, 0, 0, 0, 0, 0];
    let exit = [0x95, 0, 0, 0, 0, 0, 0, 0];
    // The relocation refers to callee's section symbol. The zero in the
    // instruction encodes a byte addend of eight, naming its second MOV.
    object.append_section_data(caller, &[[0x85, 0x10, 0, 0, 0, 0, 0, 0], exit].concat(), 8);
    object.append_section_data(callee, &[mov, mov, exit].concat(), 8);
    let symbol = object.section_symbol(callee);
    object
        .add_relocation(
            caller,
            Relocation {
                offset: 0,
                symbol,
                addend: 0,
                flags: RelocationFlags::Elf { r_type: 10 },
            },
        )
        .unwrap();
    let program = inspect(&object.write().unwrap()).unwrap();
    let callee_slot = program.boundaries[0].target.expect("defined call target");
    assert_eq!(program.instructions[callee_slot].slot, 1);
    assert_eq!(program.nodes.len(), 2);
    assert_eq!(program.nodes[1].instructions, [callee_slot]);
}

#[test]
fn unreadable_call_relocation_table_is_an_error() {
    let mut bytes = external_call_object();
    let elf = ElfFile64::<Endianness>::parse(&*bytes).unwrap();
    let rel = elf.section_by_name(".relxdp").unwrap().index().0;
    // Move the relocation table past EOF. Losing it would turn a symbolic call
    // into an apparently valid self-targeting internal call.
    let table = u64::from_le_bytes(bytes[40..48].try_into().unwrap()) as usize;
    let sh_offset = table + rel * 64 + 24;
    bytes[sh_offset..sh_offset + 8].copy_from_slice(&u64::MAX.to_le_bytes());
    assert!(inspect(&bytes).is_err());
}

#[test]
fn function_entry_cannot_start_at_an_lddw_continuation() {
    use object::write::{Symbol, SymbolSection};
    let mut elf =
        object::write::Object::new(BinaryFormat::Elf, Architecture::Bpf, Endianness::Little);
    let code = elf.add_section(vec![], b"xdp".to_vec(), SectionKind::Text);
    let mut lddw = [0; 16];
    lddw[0] = 0x18;
    elf.append_section_data(code, &lddw, 8);
    // An ELF function symbol designates the second word as an entry even
    // though the object contains no jump instruction.
    elf.add_symbol(Symbol {
        name: b"middle".to_vec(),
        value: 8,
        size: 8,
        kind: SymbolKind::Text,
        scope: object::SymbolScope::Compilation,
        weak: false,
        section: SymbolSection::Section(code),
        flags: object::SymbolFlags::None,
    });
    let error = inspect(&elf.write().unwrap()).unwrap_err();
    assert!(
        error
            .to_string()
            .contains("xdp: invalid function entry at slot 1")
    );
}
