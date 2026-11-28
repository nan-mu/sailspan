use object::write::{Object, Relocation, Symbol, SymbolSection};
use object::{
    Architecture, BinaryFormat, Endianness, RelocationFlags, SectionKind, SymbolFlags, SymbolKind,
    SymbolScope,
};

// Contract example: LDDW consumes slots 3 and 4 but has only instruction ID 3.
pub(crate) fn jump_example(jump_offset: u8) -> Vec<u8> {
    let mut elf = Object::new(BinaryFormat::Elf, Architecture::Bpf, Endianness::Little);
    let section = elf.add_section(Vec::new(), b"xdp".to_vec(), SectionKind::Text);
    elf.append_section_data(
        section,
        &[
            [0xbf, 0x12, 0, 0, 0, 0, 0, 0],           // r2 = r1
            [0x07, 0x02, 0, 0, 4, 0, 0, 0],           // r2 += 4
            [0x2d, 0x32, jump_offset, 0, 0, 0, 0, 0], // conditional jump
            [0x18, 0x01, 0, 0, 0, 0, 0, 0],           // r1 = 4294967296 ll
            [0, 0, 0, 0, 1, 0, 0, 0],                 // LDDW continuation
            [0xb7, 0, 0, 0, 2, 0, 0, 0],              // r0 = 2
            [0x85, 0, 0, 0, 1, 0, 0, 0],              // call 1
            [0x95, 0, 0, 0, 0, 0, 0, 0],              // exit
        ]
        .concat(),
        8,
    );
    elf.write().unwrap()
}

pub(crate) fn call_example() -> Vec<u8> {
    let mut elf = Object::new(BinaryFormat::Elf, Architecture::Bpf, Endianness::Little);
    let caller = elf.add_section(Vec::new(), b"xdp".to_vec(), SectionKind::Text);
    let callee = elf.add_section(Vec::new(), b".text".to_vec(), SectionKind::Text);
    let exit = [0x95, 0, 0, 0, 0, 0, 0, 0];
    elf.append_section_data(
        caller,
        &[
            [0x85, 0x10, 0, 0, 0, 0, 0, 0], // section symbol and an implicit addend of 8
            [0x85, 0x10, 0, 0, 0xff, 0xff, 0xff, 0xff], // nonzero function symbol, zero addend
            [0x85, 0x20, 0, 0, 0, 0, 0, 0], // external kernel call
            [0x85, 0x30, 0, 0, 0, 0, 0, 0], // unsupported call source
            [0x8d, 3, 0, 0, 0, 0, 0, 0],    // indirect call
            [0x05, 0, 1, 0, 0, 0, 0, 0],    // ja +1
            [0xb7, 0, 0, 0, 2, 0, 0, 0],
            exit,
        ]
        .concat(),
        8,
    );
    elf.append_section_data(callee, &[[0xb7, 0, 0, 0, 1, 0, 0, 0], exit].concat(), 8);
    let section_symbol = elf.section_symbol(callee);
    let function_symbol = elf.add_symbol(Symbol {
        name: b"callee".to_vec(),
        value: 8,
        size: 8,
        kind: SymbolKind::Text,
        scope: SymbolScope::Linkage,
        weak: false,
        section: SymbolSection::Section(callee),
        flags: SymbolFlags::None,
    });
    for (offset, symbol) in [(0, section_symbol), (8, function_symbol)] {
        elf.add_relocation(
            caller,
            Relocation {
                offset,
                symbol,
                addend: 0,
                flags: RelocationFlags::Elf {
                    r_type: object::elf::R_BPF_64_32,
                },
            },
        )
        .unwrap();
    }
    elf.write().unwrap()
}
