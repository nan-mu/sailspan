//! Render encoded operands. Execution and path predicates belong to the Sail model.
use super::{imm, off};

pub(super) fn disassemble(raw: &[u8]) -> String {
    let op = raw[0];
    let class = op & 7;
    let code = op >> 4;
    let dst = raw[1] & 15;
    let src = raw[1] >> 4;
    let k = imm(raw);
    let offset = off(raw);
    let reg = if matches!(class, 4 | 6) { 'w' } else { 'r' };
    let operand = if op & 8 == 0 {
        k.to_string()
    } else {
        format!("{reg}{src}")
    };
    let bits = [32, 16, 8, 64][usize::from((op >> 3) & 3)];
    let mode = op >> 5;
    match class {
        0 if op == 0x18 => {
            let constant = u64::from(k as u32) | (u64::from(imm(&raw[8..]) as u32) << 32);
            if src == 0 {
                format!("r{dst} = {constant:#x} ll")
            } else {
                format!("r{dst} = lddw[pseudo={src}] {constant:#x}")
            }
        }
        0 if mode == 1 => format!("r0 = packet_u{bits}[{k}]"),
        0 if mode == 2 => format!("r0 = packet_u{bits}[r{src}{k:+}]"),
        1 if matches!(mode, 1..=4) => {
            let sign = if matches!(mode, 2 | 4) { 's' } else { 'u' };
            let probe = if matches!(mode, 1 | 2) { "probe " } else { "" };
            format!("r{dst} = {probe}*({sign}{bits} *)(r{src}{offset:+})")
        }
        2 if op == 0xc2 => "nospec".into(),
        2 if mode == 3 => format!("*(u{bits} *)(r{dst}{offset:+}) = {k}"),
        3 if mode == 3 => format!("*(u{bits} *)(r{dst}{offset:+}) = r{src}"),
        3 if mode == 6 => {
            if k == 0x100 {
                return format!("r{dst} = load_acquire_u{bits}(r{src}{offset:+})");
            }
            if k == 0x110 {
                return format!("store_release_u{bits}(r{dst}{offset:+}, r{src})");
            }
            let operation = match k {
                0 => "add",
                1 => "fetch_add",
                0x40 => "or",
                0x41 => "fetch_or",
                0x50 => "and",
                0x51 => "fetch_and",
                0xa0 => "xor",
                0xa1 => "fetch_xor",
                0xe1 => "xchg",
                0xf1 => "cmpxchg",
                _ => return unknown(raw),
            };
            format!("atomic_{operation}_u{bits}(r{dst}{offset:+}, r{src})")
        }
        4 | 7 => {
            let operator = match code {
                0 => "+=",
                1 => "-=",
                2 => "*=",
                3 if offset == 1 => "s/=",
                3 => "/=",
                4 => "|=",
                5 => "&=",
                6 => "<<=",
                7 => ">>=",
                8 => return format!("{reg}{dst} = -{reg}{dst}"),
                9 if offset == 1 => "s%=",
                9 => "%=",
                10 => "^=",
                11 if offset != 0 => return format!("{reg}{dst} = (s{offset}) {operand}"),
                11 => "=",
                12 => "s>>=",
                13 => {
                    let conversion = if class == 7 {
                        "bswap"
                    } else if op & 8 != 0 {
                        "be"
                    } else {
                        "le"
                    };
                    return format!("r{dst} = {conversion}{k} r{dst}");
                }
                _ => return unknown(raw),
            };
            format!("{reg}{dst} {operator} {operand}")
        }
        5 | 6 => {
            match op {
                0x05 => return format!("goto {offset:+}"),
                0x06 => return format!("gotol {k:+}"),
                0x85 => {
                    return match src {
                        0 => format!("call {k}"),
                        1 => format!("call {k:+}"),
                        2 => format!("call_btf {k}"),
                        _ => format!("call[pseudo={src}] {k}"),
                    };
                }
                0x8d => return format!("callx r{k}"),
                0xf5 => return "tail_call".into(),
                0x95 => return "exit".into(),
                _ => {}
            }
            let comparison = match code {
                1 => "==",
                2 => ">",
                3 => ">=",
                4 => "&",
                5 => "!=",
                6 => "s>",
                7 => "s>=",
                10 => "<",
                11 => "<=",
                12 => "s<",
                13 => "s<=",
                _ => return unknown(raw),
            };
            format!("if {reg}{dst} {comparison} {operand} goto {offset:+}")
        }
        _ => unknown(raw),
    }
}

fn unknown(raw: &[u8]) -> String {
    format!(
        ".8byte {:#018x}",
        u64::from_le_bytes(raw[..8].try_into().unwrap())
    )
}
