use object::{
    Architecture, BinaryFormat, Endianness, RelocationFlags, SectionKind, SymbolFlags, SymbolKind,
    SymbolScope,
    elf::R_BPF_64_64,
    write::{Object, Relocation, Symbol, SymbolSection},
};

use super::Image;
use crate::whole_model::{Binding, Isa, MapBinding, MapContract, MapKind, ebpf::xdp_binding};

// Each declaration names a section, symbol, byte offset and size. The two
// loads independently select symbol table entries, just as ELF relocations do.
fn elf(declarations: &[(&str, &str, u64, u64)], loads: [usize; 2]) -> Vec<u8> {
    let mut obj = Object::new(BinaryFormat::Elf, Architecture::Bpf, Endianness::Little);
    let text = obj.add_section(vec![], b"xdp".to_vec(), SectionKind::Text);
    let code = [0x0118, 0, 0x1218, 0, 0x95].map(u64::to_le_bytes);
    obj.append_section_data(text, code.as_flattened(), 8);
    let mut sections = std::collections::BTreeMap::new();
    let mut symbols = Vec::new();
    for &(section, name, value, size) in declarations {
        let maps = *sections.entry(section).or_insert_with(|| {
            let id = obj.add_section(vec![], section.as_bytes().to_vec(), SectionKind::Data);
            let data = [2, 4, 4, 1, 0, 2, 4, 4, 1, 0].map(u32::to_le_bytes);
            obj.append_section_data(id, data.as_flattened(), 4);
            id
        });
        symbols.push(obj.add_symbol(Symbol {
            name: name.as_bytes().to_vec(),
            value,
            size,
            kind: SymbolKind::Data,
            scope: SymbolScope::Compilation,
            weak: false,
            section: SymbolSection::Section(maps),
            flags: SymbolFlags::None,
        }));
    }
    for (offset, index) in [0, 16].into_iter().zip(loads) {
        obj.add_relocation(
            text,
            Relocation {
                offset,
                symbol: symbols[index],
                addend: 0,
                flags: RelocationFlags::Elf {
                    r_type: R_BPF_64_64,
                },
            },
        )
        .unwrap();
    }
    obj.write().unwrap()
}

fn manual() -> (Binding, MapContract) {
    let mut binding = Binding::new(Isa::Ebpf, "xdp".into());
    binding.map = Some(MapBinding {
        symbol: Some("M".into()),
        handle: 0x8000,
        values_base: 0x9000,
    });
    let contract = MapContract {
        id: 42,
        kind: MapKind::Array,
        entries: 1,
        value_bytes: 4,
    };
    (binding, contract)
}

#[test]
fn a_single_handle_requires_both_loader_name_and_elf_extent() {
    let (binding, contract) = manual();
    for second in [
        ("maps", "M", 20, 20),
        (".maps", "M", 0, 20),
        ("maps", "M", 0, 16),
        ("maps", "N", 20, 20),
        // The loader assigns different indices to M and N even if
        // the ELF symbol table advertises exactly the same storage.
        ("maps", "N", 0, 20),
    ] {
        for loads in [[0, 1], [1, 0]] {
            let machine = elf(&[("maps", "M", 0, 20), second], loads);
            for result in [
                Image::load_with_layout(&machine, &binding, None, Some(&contract)).map(|_| ()),
                Image::load_with_layout(&machine, &binding, None, None).map(|_| ()),
                xdp_binding(&machine).map(|_| ()),
            ] {
                assert!(
                    result.unwrap_err().contains("one bound map"),
                    "{second:?} {loads:?}"
                );
            }
        }
    }
}

#[test]
fn repeated_loads_and_aliases_bind_only_the_referenced_map() {
    let first = ("maps", "M", 0, 20);
    let second = ("maps", "M", 20, 20);
    for machine in [
        elf(&[first], [0, 0]),
        elf(&[first, second], [0, 0]),
        elf(&[first, second], [1, 1]),
        elf(&[second, second], [0, 1]),
    ] {
        let (binding, map) = xdp_binding(&machine).unwrap();
        for (binding, map) in [manual(), (binding, map.unwrap())] {
            let image = Image::load_with_layout(&machine, &binding, None, Some(&map)).unwrap();
            for pc in [0, 16] {
                let load = &image.instructions[&pc];
                assert_eq!(load.unresolved, None);
                assert_eq!(load.word >> 32, 0x8000);
                assert_eq!(load.word & 0xf0ff, 0x1018);
            }
        }
    }
}

#[test]
fn an_unused_symbol_cannot_authorize_another_map() {
    let machine = elf(&[("maps", "M", 0, 20), ("maps", "N", 20, 20)], [1, 1]);
    let (binding, contract) = manual();
    let image = Image::load_with_layout(&machine, &binding, None, Some(&contract)).unwrap();
    for pc in [0, 16] {
        assert_eq!(
            image.instructions[&pc].unresolved.as_deref(),
            Some("unresolved ELF binding for N")
        );
    }
    let (binding, map) = xdp_binding(&machine).unwrap();
    assert_eq!(binding.map.unwrap().symbol.as_deref(), Some("N"));
    assert_eq!(map.unwrap().id, 2);
}
