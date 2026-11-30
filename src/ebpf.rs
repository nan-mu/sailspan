use crate::Flow;
use anyhow::{Context, Result, bail, ensure};

pub(crate) fn encoding_slots(bytes: &[u8]) -> Result<u8> {
    let first = bytes.get(..8).context("truncated instruction")?;
    if first[0] != 0x18 {
        return Ok(1);
    }
    let second = bytes.get(8..16).context("truncated LDDW continuation")?;
    ensure!(second[..4] == [0; 4], "invalid LDDW continuation");
    Ok(2)
}

pub(crate) fn boundary_flow(first: &[u8]) -> Result<Option<Flow>> {
    let first = first.get(..8).context("truncated instruction")?;
    let opcode = first[0];
    let class = opcode & 7;
    if !matches!(class, 5 | 6) {
        return Ok(None);
    }
    let offset = i32::from(i16::from_le_bytes(first[2..4].try_into()?));
    let immediate = i32::from_le_bytes(first[4..8].try_into()?);
    let flow = match opcode {
        0x05 => Flow::Jump {
            offset,
            conditional: false,
        },
        0x06 => Flow::Jump {
            offset: immediate,
            conditional: false,
        },
        0x85 => Flow::Call {
            mode: first[1] >> 4,
            immediate,
        },
        0x8d => Flow::IndirectCall,
        0x95 => Flow::Exit,
        _ => {
            jump_condition(opcode)?;
            Flow::Jump {
                offset,
                conditional: true,
            }
        }
    };
    Ok(Some(flow))
}

fn jump_condition(opcode: u8) -> Result<&'static str> {
    Ok(match opcode & 0xf0 {
        0x10 => "==",
        0x20 => ">",
        0x30 => ">=",
        0x40 => "&",
        0x50 => "!=",
        0x60 => "s>",
        0x70 => "s>=",
        0xa0 => "<",
        0xb0 => "<=",
        0xc0 => "s<",
        0xd0 => "s<=",
        _ => bail!("unsupported jump opcode 0x{opcode:02x}"),
    })
}

/// Decode the instruction families used by the release and the structural fixtures.
pub(crate) fn decode(bytes: &[u8]) -> Result<(u8, String, Option<Flow>)> {
    let slots = encoding_slots(bytes)?;
    let first = &bytes[..8];
    let opcode = first[0];
    let dst = first[1] & 0xf;
    let src = first[1] >> 4;
    let offset = i16::from_le_bytes(first[2..4].try_into()?);
    let immediate = i32::from_le_bytes(first[4..8].try_into()?);
    let class = opcode & 7;
    let operation = opcode & 0xf0;
    let register_operand = opcode & 8 != 0;

    if slots == 2 {
        let second = &bytes[8..16];
        let value = i64::from_le_bytes([
            first[4], first[5], first[6], first[7], second[4], second[5], second[6], second[7],
        ]);
        let pseudo = if src == 0 {
            String::new()
        } else {
            format!(" (pseudo source {src})")
        };
        return Ok((2, format!("r{dst} = {value} ll{pseudo}"), None));
    }

    let reg = if class == 4 || class == 6 { 'w' } else { 'r' };
    let operand = if register_operand {
        format!("{reg}{src}")
    } else {
        immediate.to_string()
    };
    if let Some(flow) = boundary_flow(first)? {
        let assembly = match flow {
            Flow::Jump {
                offset,
                conditional: false,
            } if opcode == 0x06 => format!("goto32 {offset:+}"),
            Flow::Jump {
                offset,
                conditional: false,
            } => format!("goto {offset:+}"),
            Flow::Jump {
                offset,
                conditional: true,
            } => {
                let comparator = jump_condition(opcode)?;
                format!("if {reg}{dst} {comparator} {operand} goto {offset:+}")
            }
            Flow::Call { mode: 0, immediate } => format!("call {immediate}"),
            Flow::Call { mode, immediate } => format!("call {immediate} (source {mode})"),
            Flow::IndirectCall => format!("callx r{dst}"),
            Flow::Exit => "exit".into(),
        };
        return Ok((1, assembly, Some(flow)));
    }
    let assembly = match (class, operation) {
        (4 | 7, _) => match operation {
            0x00 => format!("{reg}{dst} += {operand}"),
            0x10 => format!("{reg}{dst} -= {operand}"),
            0x20 => format!("{reg}{dst} *= {operand}"),
            0x30 if offset == 0 => format!("{reg}{dst} /= {operand}"),
            0x40 => format!("{reg}{dst} |= {operand}"),
            0x50 => format!("{reg}{dst} &= {operand}"),
            0x60 => format!("{reg}{dst} <<= {operand}"),
            0x70 => format!("{reg}{dst} >>= {operand}"),
            0x80 => format!("{reg}{dst} = -{reg}{dst}"),
            0x90 if offset == 0 => format!("{reg}{dst} %= {operand}"),
            0xa0 => format!("{reg}{dst} ^= {operand}"),
            0xb0 if offset == 0 => format!("{reg}{dst} = {operand}"),
            0xc0 => format!("{reg}{dst} s>>= {operand}"),
            _ => bail!("unsupported arithmetic encoding 0x{opcode:02x}, offset {offset}"),
        },
        (1..=3, _) if opcode & 0xe0 == 0x60 => {
            let width = match opcode & 0x18 {
                0x00 => 32,
                0x08 => 16,
                0x10 => 8,
                _ => 64,
            };
            let reg = if width == 64 { 'r' } else { 'w' };
            match class {
                1 => format!("{reg}{dst} = *(u{width} *)(r{src} {offset:+})"),
                2 => format!("*(u{width} *)(r{dst} {offset:+}) = {immediate}"),
                _ => format!("*(u{width} *)(r{dst} {offset:+}) = {reg}{src}"),
            }
        }
        _ => bail!("unsupported eBPF opcode 0x{opcode:02x}"),
    };
    Ok((1, assembly, None))
}

#[cfg(test)]
mod tests {
    use super::{Flow, decode};

    #[test]
    fn indirect_call_reads_the_register_nibble() {
        // LLVM's bpfel encoding stores r3 in the low nibble and leaves imm zero.
        let (_, assembly, flow) = decode(&[0x8d, 3, 0, 0, 0, 0, 0, 0]).unwrap();
        assert_eq!(assembly, "callx r3");
        assert_eq!(flow, Some(Flow::IndirectCall));
    }
}
