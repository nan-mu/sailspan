//! The single T01 object. Slot 25 is the second word of the map load.
use object::{
    Architecture, BinaryFormat, Endianness, RelocationFlags, SectionKind, SymbolFlags, SymbolKind,
    SymbolScope,
    elf::R_BPF_64_64,
    write::{Object, Relocation, Symbol, SymbolSection},
};

pub const fn pc(slot: usize) -> u64 {
    slot as u64 * 8
}

pub const WORDS: [u64; 37] = [
    0x1661,
    0x0004_1761,
    0x671f,
    0x0010_001f_07a5, // E: r7 = end - data
    0x6771,
    0x0001_6871,
    0x0003_0000_0757,
    0x0001_0000_0857,
    0x0033_0004_0672,
    0x0003_0815, // A
    0x69bf,
    0x0002_0000_0907,
    0x0002_0005, // B1
    0xa9bf,
    0xffff_ffff_0000_0907, // B0
    0x0007_0000_0972,
    0x09b7,
    0x0003_793d, // C
    0x0003_9673,
    0x0001_0000_0907,
    0xfffd_79ad, // W
    0x680f,
    0x0008_8871,
    0x62bf,
    0x1118,
    0,
    0x0001_0000_0085,
    0x0003_0015, // H
    0x0161,
    0x0001_0000_0104,
    0x1063, // V
    0x80bf,
    0x0001_0000_0057,
    0x0002_0000_0007,
    0x0001_0005, // R
    0x0002_0000_00b7,
    0x95, // S, X
];

pub fn elf() -> Vec<u8> {
    let mut obj = Object::new(BinaryFormat::Elf, Architecture::Bpf, Endianness::Little);
    let text = obj.add_section(vec![], b"xdp".to_vec(), SectionKind::Text);
    let maps = obj.add_section(vec![], b"maps".to_vec(), SectionKind::Data);
    let code = WORDS.map(u64::to_le_bytes);
    obj.append_section_data(text, code.as_flattened(), 8);
    let hash = [1u32, 4, 4, 1, 0].map(u32::to_le_bytes);
    obj.append_section_data(maps, hash.as_flattened(), 4);
    let map = obj.add_symbol(Symbol {
        name: b"M".to_vec(),
        value: 0,
        size: 20,
        kind: SymbolKind::Data,
        scope: SymbolScope::Linkage,
        weak: false,
        section: SymbolSection::Section(maps),
        flags: SymbolFlags::None,
    });
    obj.add_symbol(Symbol {
        name: b"t01".to_vec(),
        value: 0,
        size: pc(37),
        kind: SymbolKind::Text,
        scope: SymbolScope::Linkage,
        weak: false,
        section: SymbolSection::Section(text),
        flags: SymbolFlags::None,
    });
    obj.add_relocation(
        text,
        Relocation {
            offset: pc(24),
            symbol: map,
            addend: 0,
            flags: RelocationFlags::Elf {
                r_type: R_BPF_64_64,
            },
        },
    )
    .unwrap();
    let bytes = obj.write().unwrap();
    {
        use object::{Object as _, ObjectSection, ObjectSymbol};
        let file = object::File::parse(bytes.as_slice()).unwrap();
        let section = file.section_by_name("xdp").unwrap();
        assert_eq!(section.data().unwrap(), code.as_flattened());
        assert_eq!(file.symbol_by_name("M").unwrap().index().0, 1);
        assert_eq!(
            section.relocations().map(|(at, _)| at).collect::<Vec<_>>(),
            [pc(24)]
        );
    }
    bytes
}
