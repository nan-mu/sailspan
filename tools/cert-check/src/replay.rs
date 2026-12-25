use super::{Event, Input, Key, Label, Memory, Mode, Occurrence, Region, Word};
use std::collections::BTreeSet;

pub(super) type Trace = Vec<(Label, Memory)>;

impl Input {
    pub(super) fn valid(&self) -> bool {
        let mut keys = BTreeSet::new();
        self.packet_len == self.entry.packet.len()
            && [self.left_base, self.right_base]
                .into_iter()
                .all(|base| base != 0 && self.packet_len <= (u32::MAX - base) as usize)
            && self
                .entry
                .table
                .iter()
                .all(|s| matches!(s.bytes.len(), 4 | 8) && keys.insert(s.key))
    }
}

impl Memory {
    pub(super) fn contents(&self, region: Region) -> Option<&[u8]> {
        Some(match region {
            Region::Packet => &self.packet,
            Region::Slot(key) => &self.table.iter().find(|s| s.key == key)?.bytes,
        })
    }

    fn snapshot(&self, mode: Mode) -> Self {
        match mode {
            Mode::Strict => Self {
                packet: self.packet.clone(),
                table: vec![],
            },
            Mode::Isolated => self.clone(),
        }
    }
}

#[derive(Clone, Copy)]
enum Authority {
    Revoked,
    Pending { pc: u64, key: Key, seen: bool },
    Live { key: Key, lookup: usize },
}

fn range(offset: usize, bytes: &[u8]) -> Option<std::ops::Range<usize>> {
    if !matches!(bytes.len(), 1 | 2 | 4 | 8) {
        return None;
    }
    Some(offset..offset.checked_add(bytes.len())?)
}

fn transition(
    mode: Mode,
    ctx: &mut [u8; 16],
    mem: &mut Memory,
    auth: Authority,
    x: &Occurrence,
) -> Option<Authority> {
    use Authority::*;
    use Event::*;
    if !matches!(x.event, MapRead { .. } | MapWrite { .. }) && x.via.is_some() {
        return None;
    }
    if let Pending { pc, key, seen } = auth {
        if x.pc != pc {
            return None;
        }
        return match (&x.event, x.ordinal) {
            (PacketRead { offset, bytes }, 1)
                if !seen
                    && bytes.as_slice() == key.key.to_le_bytes()
                    && mem.packet.get(range(*offset, bytes)?)? == bytes =>
            {
                Some(Pending {
                    pc,
                    key,
                    seen: true,
                })
            }
            (
                MapLookup {
                    key: requested,
                    hit,
                },
                2,
            ) if *requested == key && *hit == mem.contents(Region::Slot(key)).is_some() => {
                Some(if *hit {
                    Live { key, lookup: x.id }
                } else {
                    Revoked
                })
            }
            _ => None,
        };
    }
    match &x.event {
        HelperCall { helper: 1, key } if x.ordinal == 0 => Some(Pending {
            pc: x.pc,
            key: *key,
            seen: false,
        }),
        ContextRead { offset, bytes } if x.ordinal == 0 => {
            (ctx.get(range(*offset, bytes)?)? == bytes).then_some(auth)
        }
        ContextWrite { offset, bytes } if x.ordinal == 0 && *offset >= 8 => {
            ctx.get_mut(range(*offset, bytes)?)?.copy_from_slice(bytes);
            Some(auth)
        }
        Finish { .. } if x.ordinal == 0 => Some(auth),
        OutFault {
            code,
            offset,
            width,
        } if x.ordinal == 0 && matches!(width, 1 | 2 | 4 | 8) => {
            // Relative stack offsets can be two's-complement u64 values.
            // Stack initialization is outside this finite memory model.
            let crosses_end = offset.saturating_add(*width) > mem.packet.len() as u64;
            (*code == 10 || (*code == 4 && crosses_end)).then_some(auth)
        }
        _ => {
            let t = x.event.access()?;
            let target = match t.region {
                Region::Packet => &mut mem.packet,
                Region::Slot(key) => {
                    let Live { key: owner, lookup } = auth else {
                        return None;
                    };
                    if key != owner
                        || x.via != Some(lookup)
                        || (mode == Mode::Isolated && x.ordinal != 0)
                    {
                        return None;
                    }
                    &mut mem.table.iter_mut().find(|s| s.key == key)?.bytes
                }
            };
            let slice = target.get_mut(range(t.offset, t.bytes)?)?;
            if t.write {
                slice.copy_from_slice(t.bytes);
            } else if slice != t.bytes {
                return None;
            }
            Some(auth)
        }
    }
}

fn barrier(mode: Mode, x: &Occurrence) -> bool {
    match x.event {
        Event::ContextRead { .. } => false,
        Event::PacketRead { .. } | Event::PacketWrite { .. } => x.ordinal != 0,
        Event::MapRead { .. } | Event::MapWrite { .. } => mode == Mode::Strict,
        _ => true,
    }
}

fn replay(mode: Mode, mut ctx: [u8; 16], entry: &Memory, w: &Word) -> Option<Trace> {
    let mut seen = BTreeSet::new();
    let mut mem = entry.clone();
    let mut auth = Authority::Revoked;
    let mut trace = Vec::new();
    for (i, x) in w.iter().enumerate() {
        if !seen.insert(x.id) {
            return None;
        }
        if barrier(mode, x) {
            let label = Label {
                ordinal: x.ordinal,
                event: x.event.clone(),
            };
            trace.push((label, mem.snapshot(mode)));
        }
        auth = transition(mode, &mut ctx, &mut mem, auth, x)?;
        if matches!(x.event, Event::Finish { .. } | Event::OutFault { .. }) {
            return (i + 1 == w.len()).then_some(trace);
        }
    }
    None
}

pub(super) fn project(mode: Mode, input: &Input, base: u32, ws: &[Word]) -> Option<Vec<Trace>> {
    // Input::valid established both 32-bit endpoints.
    let end = base.checked_add(u32::try_from(input.packet_len).ok()?)?;
    let mut ctx = [0; 16];
    ctx[..4].copy_from_slice(&base.to_le_bytes());
    ctx[4..8].copy_from_slice(&end.to_le_bytes());
    ctx[8..].copy_from_slice(&input.ctx_extra);
    ws.iter()
        .map(|w| replay(mode, ctx, &input.entry, w))
        .collect()
}
