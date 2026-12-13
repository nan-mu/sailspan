//! Bind the published libbpf-mcu RV32 portable image format.
use std::{collections::BTreeSet, ops::Range};

use serde::Deserialize;

use super::{Binding, Isa, MapContract, MapKind};

#[derive(Deserialize, PartialEq, Eq, Clone, Copy, Debug)]
#[serde(rename_all = "kebab-case")]
enum RegionKind {
    Code,
    Data,
    Maps,
    Zero,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Region {
    #[serde(rename = "name")]
    _name: String,
    kind: RegionKind,
    offset: usize,
    size: usize,
    alignment: usize,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Map {
    name: String,
    map_type: u8,
    len: usize,
    offset: usize,
    placeholder_bytes: usize,
    key_layout: Option<Vec<u8>>,
    value_layout: Vec<u8>,
}

#[derive(Deserialize, PartialEq, Eq, Clone, Copy, Debug)]
#[serde(rename_all = "kebab-case")]
enum FixupKind {
    Hi20,
    Lo12I,
    Lo12S,
    CallPcrel,
    CallAbs,
    MapLddw,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Fixup {
    offset: usize,
    kind: FixupKind,
    target: String,
    addend: i32,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Layout {
    schema: String,
    #[serde(rename = "program")]
    _program: String,
    mode: String,
    base: u64,
    entry_offset: usize,
    alignment: u64,
    regions: Vec<Region>,
    maps: Vec<Map>,
    fixups: Vec<Fixup>,
}

pub(super) struct Bound {
    pub image: Vec<u8>,
    pub code: Vec<Range<usize>>,
    pub rodata: Option<Range<usize>>,
    pub jit_frame: bool,
    pub zero_helper_calls: BTreeSet<u64>,
    pub helper_calls: BTreeSet<u64>,
    pub relocated_words: BTreeSet<u64>,
}

pub(super) fn bind(
    layout: &str,
    machine: &[u8],
    binding: &Binding,
    contract: Option<&MapContract>,
    entry: u64,
) -> Result<Bound, String> {
    if !matches!(binding.isa, Isa::Rv32) {
        return Err("portable RV32 layouts require an RV32 binding".into());
    }
    let layout: Layout =
        serde_json::from_str(layout).map_err(|err| format!("portable image layout: {err}"))?;
    if layout.schema != "libbpf-mcu.portable-image.v1"
        || layout.base != 0
        || !matches!(layout.mode.as_str(), "jit" | "llvm-aot")
        || !layout.alignment.is_power_of_two()
        || !binding.code_base.is_multiple_of(layout.alignment)
        || layout.entry_offset as u64 != entry
    {
        return Err("unsupported portable layout schema, mode, entry or alignment".into());
    }
    if binding
        .lookup_target
        .is_some_and(|target| !target.is_multiple_of(4))
    {
        return Err("portable helper address must be four-byte aligned".into());
    }
    let map = match (layout.maps.as_slice(), contract, &binding.map) {
        ([], None, None) => None,
        ([map], Some(contract), Some(bound)) => {
            let (map_type, key_layout) = match contract.kind {
                MapKind::Array => (2, None),
                MapKind::Hash => (1, Some(vec![32])),
            };
            if map.map_type != map_type
                || map.key_layout != key_layout
                || map.len != contract.entries
                || map.value_layout != [contract.value_bytes as u8 * 8]
                || bound.symbol.as_deref() != Some(map.name.as_str())
                || !bound.handle.is_multiple_of(4)
                || binding.code_base.checked_add(map.offset as u64) != Some(bound.handle)
            {
                return Err(
                    "map binding and common map contract disagree with the portable layout".into(),
                );
            }
            Some((map, bound.handle))
        }
        _ => {
            return Err(
                "portable image map bindings are missing or exceed one supported map".into(),
            );
        }
    };
    let mut code = Vec::new();
    let mut rodata = None;
    let mut previous = 0;
    let mut map_spans = Vec::new();
    for region in &layout.regions {
        let end = region
            .offset
            .checked_add(region.size)
            .ok_or("portable region end overflows")?;
        let extent = region.offset..end;
        if region.size == 0
            || region.offset < previous
            || end > machine.len()
            || !region.alignment.is_power_of_two()
            || !region.offset.is_multiple_of(region.alignment)
            || machine[previous..region.offset]
                .iter()
                .any(|&byte| byte != 0)
        {
            return Err(format!(
                "invalid portable image region at offset {:#x}",
                region.offset
            ));
        }
        previous = end;
        match region.kind {
            RegionKind::Code
                if region.offset.is_multiple_of(2) && region.size.is_multiple_of(2) =>
            {
                code.push(extent)
            }
            RegionKind::Code => return Err("unaligned portable code region".into()),
            RegionKind::Data if rodata.is_none() => rodata = Some(extent),
            RegionKind::Data => {
                return Err("multiple portable data regions require an object binding".into());
            }
            RegionKind::Maps | RegionKind::Zero => {
                if machine[extent.clone()].iter().any(|&byte| byte != 0) {
                    return Err("portable map or zero-fill region contains nonzero bytes".into());
                }
                if region.kind == RegionKind::Maps {
                    map_spans.push(extent);
                }
            }
        }
    }
    if machine[previous..].iter().any(|&byte| byte != 0)
        || !code.iter().any(|range| range.contains(&(entry as usize)))
    {
        return Err("portable entry is outside code or the image has unclaimed bytes".into());
    }
    if let Some((map, _)) = map {
        let end = map
            .offset
            .checked_add(map.placeholder_bytes)
            .ok_or("map placeholder overflows")?;
        if map.placeholder_bytes == 0
            || !map_spans
                .iter()
                .any(|range| map.offset >= range.start && end <= range.end)
        {
            return Err("portable map placeholder is outside the supplied map region".into());
        }
    }

    let mut image = machine.to_vec();
    let mut last_end = 0;
    let mut zero_helper_calls = BTreeSet::new();
    let mut helper_calls = BTreeSet::new();
    let mut relocated_words = BTreeSet::new();
    for fixup in &layout.fixups {
        let offset = fixup.offset;
        let (width, mode) = match fixup.kind {
            FixupKind::Hi20 | FixupKind::Lo12I | FixupKind::Lo12S => (4, "llvm-aot"),
            FixupKind::CallPcrel => (8, "llvm-aot"),
            FixupKind::CallAbs => (8, "jit"),
            FixupKind::MapLddw => (16, "jit"),
        };
        let end = offset.checked_add(width).ok_or("fixup end overflows")?;
        let location = || format!("{:?} fixup at file offset {offset:#x}", fixup.kind);
        if layout.mode != mode
            || !offset.is_multiple_of(2)
            || offset < last_end
            || fixup.addend != 0
            || !code
                .iter()
                .any(|range| offset >= range.start && end <= range.end)
        {
            return Err(format!("invalid {}", location()));
        }
        last_end = end;
        let (canonical, bound) = match fixup.kind {
            FixupKind::CallPcrel | FixupKind::CallAbs => {
                let helper = binding
                    .lookup_target
                    .filter(|_| fixup.target == "helper_dispatcher")
                    .ok_or_else(|| format!("unresolved {}", location()))?;
                if fixup.kind == FixupKind::CallAbs {
                    (0, helper as u32)
                } else {
                    let pc = i64::try_from(binding.code_base).unwrap() + offset as i64;
                    let displacement = i32::try_from(helper as i64 - pc).map_err(|_| {
                        format!("helper displacement exceeds the range of {}", location())
                    })?;
                    ((offset as u32).wrapping_neg(), displacement as u32)
                }
            }
            _ => {
                let (map, handle) = map
                    .filter(|(map, _)| fixup.target == map.name)
                    .ok_or_else(|| format!("unresolved {}", location()))?;
                (map.offset as u32, handle as u32)
            }
        };
        let bytes = &mut image[offset..end];
        let original: Vec<_> = bytes
            .as_chunks::<4>()
            .0
            .iter()
            .map(|&word| u32::from_le_bytes(word))
            .collect();
        let mut words = original.clone();
        if !patch(fixup.kind, &mut words, canonical) || words != original {
            return Err(format!("noncanonical {}", location()));
        }
        patch(fixup.kind, &mut words, bound);
        relocated_words.extend(
            (offset..end)
                .step_by(4)
                .map(|at| binding.code_base + at as u64),
        );
        if matches!(fixup.kind, FixupKind::CallPcrel | FixupKind::CallAbs) {
            helper_calls.insert(binding.code_base + offset as u64 + 4);
            // The relocated JALR, rather than address zero alone, identifies
            // the host symbol. Slot offset zero remains normal code.
            if binding.lookup_target == Some(0) {
                zero_helper_calls.insert(binding.code_base + offset as u64 + 4);
            }
        }
        for (bytes, word) in bytes.as_chunks_mut::<4>().0.iter_mut().zip(words) {
            bytes.copy_from_slice(&word.to_le_bytes());
        }
    }
    Ok(Bound {
        image,
        code,
        rodata,
        jit_frame: layout.mode == "jit",
        zero_helper_calls,
        helper_calls,
        relocated_words,
    })
}

// RISC-V relocations replace only immediate fields and retain the verified
// instruction shell from the image produced by the publisher.
fn patch(kind: FixupKind, words: &mut [u32], value: u32) -> bool {
    let high = value.wrapping_add(0x800) & 0xffff_f000;
    let low_i = |word: u32| (word & 0x000f_ffff) | ((value & 0xfff) << 20);
    match (kind, words) {
        (FixupKind::Hi20, [word]) if *word & 0x7f == 0x37 => *word = (*word & 0xfff) | high,
        (FixupKind::Lo12I, [word]) if *word & 0x7f == 0x03 || *word & 0x707f == 0x13 => {
            *word = low_i(*word)
        }
        (FixupKind::Lo12S, [word]) if *word & 0x7f == 0x23 => {
            *word = (*word & 0x01ff_f07f) | ((value & 0xfe0) << 20) | ((value & 0x1f) << 7);
        }
        (FixupKind::CallPcrel | FixupKind::CallAbs, [upper, lower]) => {
            let shell = if kind == FixupKind::CallPcrel {
                (0x097, 0x080e7)
            } else {
                (0x337, 0x300e7)
            };
            if (*upper & 0xfff, *lower & 0x000f_ffff) != shell {
                return false;
            }
            *upper = shell.0 | high;
            *lower = low_i(*lower);
        }
        (FixupKind::MapLddw, [low, low_add, upper, upper_add]) => {
            let low_reg = (*low >> 7) & 31;
            let upper_reg = (*upper >> 7) & 31;
            let addi = |reg: u32| (reg << 15) | (reg << 7) | 0x13u32;
            if low_reg == 0
                || upper_reg == 0
                || low_reg == upper_reg
                || *low & 0x7f != 0x37
                || *upper != (upper_reg << 7) | 0x37
                || *low_add & 0x000f_ffff != addi(low_reg)
                || *upper_add != addi(upper_reg)
            {
                return false;
            }
            *low = (*low & 0xfff) | high;
            *low_add = low_i(*low_add);
        }
        _ => return false,
    }
    true
}

/// Decode the release interpreter stream. Its pseudo-LDDW immediate selects
/// a map by index in the layout, independently of an ELF symbol relocation.
pub(super) fn ebpf_image(
    layout: &str,
    machine: &[u8],
    binding: &Binding,
    contract: Option<&MapContract>,
) -> Result<super::image::Image, String> {
    use super::image::{Image, Instruction};
    use std::collections::BTreeMap;
    let layout: Layout = serde_json::from_str(layout).map_err(|e| format!("eBPF layout: {e}"))?;
    let [code] = layout.regions.as_slice() else {
        return Err("expected a single interpreter code region".into());
    };
    if layout.schema != "libbpf-mcu.portable-image.v1"
        || layout.mode != "ebpf"
        || layout.base != 0
        || layout.alignment != 8
        || code.kind != RegionKind::Code
        || code.offset != 0
        || code.alignment != 8
        || code.size != machine.len()
        || !code.size.is_multiple_of(8)
        || !layout.fixups.is_empty()
        || binding.entry.parse::<usize>().ok() != Some(layout.entry_offset)
    {
        return Err("unsupported interpreter layout, fixups or entry".into());
    }
    let handle = match (layout.maps.as_slice(), contract, binding.map.as_ref()) {
        ([], None, None) => None,
        ([map], Some(domain), Some(bound)) => {
            let (ty, key) = match domain.kind {
                MapKind::Array => (2, None),
                MapKind::Hash => (1, Some(vec![32])),
            };
            let valid_extent = u32::try_from(map.offset)
                .ok()
                .and_then(|offset| offset.checked_add(16))
                .is_some();
            if map.offset < 4
                || !map.offset.is_multiple_of(4)
                || !valid_extent
                || map.map_type != ty
                || map.key_layout != key
                || map.len != domain.entries
                || domain.value_bytes.checked_mul(8)
                    != map.value_layout.first().copied().map(u32::from)
                || map.value_layout.len() != 1
                || map.placeholder_bytes != 16
                || bound.symbol.as_deref() != Some(&map.name)
            {
                return Err("interpreter map contract or binding disagrees with layout".into());
            }
            Some(bound.handle)
        }
        _ => return Err("unresolved interpreter map binding".into()),
    };
    let mut slots = machine.as_chunks::<8>().0.iter().enumerate();
    let mut instructions = BTreeMap::new();
    while let Some((slot, bytes)) = slots.next() {
        let offset = slot as u64 * 8;
        let mut word = u64::from_le_bytes(*bytes);
        let mut extra = 0;
        let mut unresolved = None;
        if bytes[0] == 0x18 {
            let (_, high) = slots.next().ok_or("truncated interpreter LDDW")?;
            extra = u64::from_le_bytes(*high);
            if bytes[1] >> 4 == 1 {
                if let Some(handle) = handle.filter(|_| word >> 16 == 0 && extra == 0) {
                    word |= handle << 32;
                    extra = handle & 0xffff_ffff_0000_0000;
                } else {
                    unresolved = Some("unresolved interpreter LDDW map index".into());
                }
            }
        }
        instructions.insert(
            offset,
            Instruction {
                word,
                extra,
                file_offset: offset,
                unresolved,
                read_only_offset: None,
            },
        );
    }
    let entry = layout.entry_offset as u64;
    if !instructions.contains_key(&entry) {
        return Err("interpreter entry does not identify an instruction".into());
    }
    Ok(Image {
        entry,
        instructions,
        rodata: None,
        jit_frame: false,
        pairs: Default::default(),
        additional_entries: Default::default(),
        link_errors: Vec::new(),
        outer_exits: Default::default(),
        zero_helper_calls: BTreeSet::new(),
    })
}
