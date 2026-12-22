use super::*;

#[derive(Default)]
pub(super) struct Maps {
    active: Option<(u64, u64)>, // address, key
    values: BTreeMap<u64, [u8; 4]>,
}

impl Maps {
    pub(super) fn snapshot(&self, state: &Json) -> Result<()> {
        let addr = default_num(state, "address", 0)?;
        match self.active {
            None => ensure!(
                addr == 0 && state.get("value").is_none(),
                "stale map snapshot"
            ),
            Some((expected, _)) => ensure!(
                addr == expected && state["value"] == hex::encode(self.values[&expected]),
                "map snapshot mismatch at {expected:#x}"
            ),
        }
        Ok(())
    }

    pub(super) fn lookup(
        &mut self,
        doc: &Json,
        inputs: &Json,
        row: &Json,
        returned: u64,
    ) -> Result<Option<u64>> {
        let h = &row["helper"];
        let binding = &doc["binding"]["map"];
        let handle = num(&binding["handle"])?;
        let regs = &row["before"];
        ensure!(
            handle != 0 && h["id"] == 1 && h["handle"] == handle,
            "invalid helper"
        );
        let arg = if doc["mode"] == "ebpf" {
            1
        } else {
            ensure!(regs[10] == 1);
            11
        };
        ensure!(
            regs[arg] == handle && regs[arg + 1] == h["ptr"],
            "helper arguments"
        );
        let key = num(&h["key"])?;
        let ptr = num(&h["ptr"])?;
        let top = num(&doc["stack_top"])?;
        let end = ptr.checked_add(4).context("key overflow")?;
        let off = if end <= top && top - ptr <= 1024 {
            None
        } else {
            let offset = ptr
                .checked_sub(num(&doc["packet_base"])?)
                .context("invalid key pointer")?;
            ensure!(
                offset + 4 <= num(&inputs["packet_length"])?,
                "key outside packet"
            );
            let start = usize::try_from(offset)?
                .checked_mul(2)
                .context("key offset")?;
            let data = string(&row["packet"])?
                .get(start..)
                .and_then(|s| s.get(..8))
                .context("short packet key")?;
            ensure!(le(&hex::decode(data)?)? == key, "packet key mismatch");
            Some(offset)
        };
        let map = &doc["map"];
        let entries = num(&map["entries"])?;
        let base = num(&binding["values_base"])?;
        ensure!(
            matches!(entries, 1 | 256)
                && map["value_bytes"] == 4
                && matches!(base, 0x6000 | 0x9000)
                && u32::try_from(key).is_ok()
        );
        let slot = match string(&map["kind"])? {
            "array" => (key < 256).then_some(key),
            "hash" => {
                let mut hit = None;
                for i in 0..entries {
                    if default_num(inputs, &format!("map_present_{i}"), 1)? == 1
                        && default_num(inputs, &format!("map_key_{i}"), i)? == key
                    {
                        hit = Some(i);
                        break;
                    }
                }
                hit
            }
            _ => bail!("unknown map kind"),
        };
        ensure!(
            returned == slot.map_or(0, |i| base + 8 * i),
            "wrong lookup result"
        );
        self.active = slot.map(|_| (returned, key));
        if let Some(i) = slot {
            let initial = if i < entries {
                num(&inputs[format!("map_value_{i}")])? as u32
            } else {
                0
            };
            self.values.entry(returned).or_insert(initial.to_le_bytes());
        }
        Ok(off)
    }

    pub(super) fn transfer(&mut self, doc: &Json, t: &Transfer, regs: &Json) -> Result<()> {
        if doc["map"].is_null() {
            return Ok(());
        }
        let base = num(&doc["binding"]["map"]["values_base"])?;
        let end = t
            .addr
            .checked_add(t.width as u64)
            .context("transfer overflow")?;
        if end <= base || t.addr >= base + 256 * 8 {
            return Ok(());
        }
        let (addr, _) = self.active.context("map access without hit")?;
        ensure!(
            t.addr >= addr && end <= addr + 4,
            "access outside current map slot"
        );
        if t.store {
            let start = (t.addr - addr) as usize;
            let bytes = t.operand(regs)?.to_le_bytes();
            self.values.get_mut(&addr).unwrap()[start..start + t.width]
                .copy_from_slice(&bytes[..t.width]);
        }
        Ok(())
    }

    pub(super) fn key(&self) -> Result<u64> {
        Ok(self.active.context("map access without hit")?.1)
    }
}
