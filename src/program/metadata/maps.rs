//! Resolve the map declaration associated with an actual LDDW relocation.
use super::*;
use object::SymbolIndex;

/// Returns map type, key bytes, value bytes and maximum entry count.
pub(crate) fn elf_map_shape(machine: &[u8], reloc: &ElfRelocation) -> Result<[u32; 4]> {
    let elf: ElfFile64 = ElfFile64::parse(machine)?;
    let symbol = elf.symbol_by_index(SymbolIndex(
        reloc.symbol_index.context("missing map symbol index")?,
    ))?;
    let section = elf.section_by_index(symbol.section_index().context("undefined map")?)?;
    let section_name = section.name()?;
    ensure!(
        matches!(section_name, ".maps" | "maps") && symbol.name()? == reloc.symbol,
        "invalid map relocation target"
    );
    let start = usize::try_from(
        symbol
            .address()
            .checked_sub(section.address())
            .context("invalid map offset")?,
    )?;
    let size = usize::try_from(symbol.size())?;
    let bytes = section
        .data()?
        .get(start..)
        .and_then(|tail| tail.get(..size))
        .context("invalid map extent")?;
    let Some(btf) = elf.section_by_name(".BTF") else {
        ensure!(
            bytes.len() == 16 || (bytes.len() == 20 && word(bytes, 16)? == 0),
            "unsupported legacy map declaration"
        );
        return Ok([
            word(bytes, 0)?,
            word(bytes, 4)?,
            word(bytes, 8)?,
            word(bytes, 12)?,
        ]);
    };
    ensure!(
        bytes.iter().all(|&b| b == 0),
        "unsupported initialized BTF map"
    );
    let table = BtfTable::parse(btf.data()?)?;
    let mut map_struct = None;
    for &record in &table.records {
        if btf_kind(record)? != 15 || string(table.strings, word(record, 0)?)? != section_name {
            continue;
        }
        for member in record[12..].as_chunks::<12>().0 {
            let var = table.get(word(member, 0)?)?;
            ensure!(btf_kind(var)? == 14, "expected BTF map variable");
            if string(table.strings, word(var, 0)?)? == reloc.symbol {
                ensure!(
                    word(member, 8)? as usize == size && map_struct.is_none(),
                    "ambiguous or inconsistent BTF map declaration"
                );
                map_struct = Some(table.get(word(var, 8)?)?);
            }
        }
    }
    let definition = map_struct.context("missing BTF map variable")?;
    ensure!(
        btf_kind(definition)? == 4 && word(definition, 8)? as usize == size,
        "invalid BTF map structure"
    );
    let mut fields = BTreeMap::new();
    for member in definition[12..].as_chunks::<12>().0 {
        let name = string(table.strings, word(member, 0)?)?;
        let ptr = table.get(word(member, 4)?)?;
        ensure!(btf_kind(ptr)? == 2, "expected map field pointer");
        let arg = table.underlying(word(ptr, 8)?)?;
        let value = match name {
            "type" | "max_entries" | "key_size" | "value_size" | "map_flags" => {
                ensure!(btf_kind(arg)? == 3, "expected array encoding for {name}");
                word(arg, 20)?
            }
            "key" | "value" => {
                ensure!(
                    matches!(btf_kind(arg)?, 1 | 4 | 5 | 6 | 19),
                    "unsupported {name} type"
                );
                word(arg, 8)?
            }
            _ => bail!("unsupported BTF map field {name}"),
        };
        let key = match name {
            "key" => "key_size",
            "value" => "value_size",
            x => x,
        };
        ensure!(
            fields.insert(key, value).is_none(),
            "duplicate BTF map field {key}"
        );
    }
    ensure!(
        fields.get("map_flags").copied().unwrap_or(0) == 0,
        "unsupported BTF map flags"
    );
    let field = |name| {
        fields
            .get(name)
            .copied()
            .with_context(|| format!("missing BTF map field {name}"))
    };
    Ok([
        field("type")?,
        field("key_size")?,
        field("value_size")?,
        field("max_entries")?,
    ])
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn resolves_the_released_btf_array_declaration() {
        let machine =
            include_bytes!("../../../tests/fixtures/xdp/v0.1.3/just_tx/objects/just_tx_bpf.o");
        let program = inspect(machine).unwrap();
        let relocation = program
            .instructions
            .iter()
            .flat_map(|i| &i.relocations)
            .find(|reloc| reloc.symbol == "rxcnt")
            .unwrap();
        assert_eq!(elf_map_shape(machine, relocation).unwrap(), [2, 4, 4, 256]);
    }
}
