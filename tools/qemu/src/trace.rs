use super::*;
use mi::Gdb;

const TABLE: u64 = 0x8021_0000;
const EBPF_BASE: u64 = 0x8010_0000;
const RETURN: u64 = 0xffff_fffe;
const LIMIT: usize = 2048;
struct Guest<'a> {
    doc: &'a Json,
    inputs: &'a Json,
    image: &'a [u8],
    packet: u64,
    len: usize,
    ctx: u64,
    top: u64,
    ebpf: bool,
    base: u64,
}

fn map_data(doc: &Json, inputs: &Json) -> Result<(Vec<u8>, Vec<u8>)> {
    let map = &doc["map"];
    let binding = &doc["binding"]["map"];
    let entries = num(&map["entries"])?;
    ensure!(matches!(entries, 1 | 256) && map["value_bytes"] == 4);
    let values_base = num(&binding["values_base"])?;
    ensure!(matches!(values_base, 0x6000 | 0x9000));
    let mut words = vec![
        num(&binding["handle"])?,
        if map["kind"] == "hash" { 1 } else { 2 },
        num(&doc["packet_base"])?,
        num(&inputs["packet_length"])?,
        num(&doc["stack_top"])?,
        0,
        values_base,
        0,
    ];
    let mut values = vec![];
    for i in 0..256 {
        if i >= entries {
            words.extend([0, 0]);
            values.extend([0; 8]);
            continue;
        }
        words.extend([
            default_num(inputs, &format!("map_present_{i}"), 1)?,
            default_num(inputs, &format!("map_key_{i}"), i)?,
        ]);
        values.extend(num(&inputs[format!("map_value_{i}")])?.to_le_bytes());
    }
    let mut header = vec![];
    for w in words {
        header.extend(u32::try_from(w)?.to_le_bytes())
    }
    Ok((header, values))
}
fn link(image: &[u8], handle: u32) -> Result<Vec<u8>> {
    let mut linked = image.to_vec();
    for pc in (0..image.len()).step_by(8) {
        if image[pc] == 0x18 && image.get(pc + 1).context("truncated LDDW")? >> 4 == 1 {
            ensure!(
                image.get(pc + 2..pc + 16) == Some(&[0; 14][..]),
                "invalid LDDW map index"
            );
            linked[pc + 1] &= 15;
            linked[pc + 4..pc + 8].copy_from_slice(&handle.to_le_bytes());
        }
    }
    Ok(linked)
}
impl Guest<'_> {
    fn bind(&self, g: &mut Gdb, layout: &Json) -> Result<BTreeSet<u64>> {
        let mut calls = BTreeSet::new();
        if self.doc["map"].is_null() {
            ensure!(array(&layout["maps"])?.is_empty());
            return Ok(calls);
        }
        let binding = &self.doc["binding"]["map"];
        let handle = num(&binding["handle"])?;
        let (header, values) = map_data(self.doc, self.inputs)?;
        g.write(TABLE, &header)?;
        g.write(num(&binding["values_base"])?, &values)?;
        if self.ebpf {
            let linked = link(self.image, handle.try_into()?)?;
            for pc in (0..self.image.len()).step_by(8) {
                if linked[pc..].get(1) != self.image[pc..].get(1) {
                    g.write(self.base + pc as u64, &linked[pc..pc + 16])?
                }
            }
        } else {
            ensure!(
                layout["maps"][0]["offset"] == handle && self.doc["binding"]["lookup_target"] == 0
            );
            for fixup in array(&layout["fixups"])? {
                if matches!(fixup["kind"].as_str(), Some("call-abs" | "call-pcrel")) {
                    calls.insert(num(&fixup["offset"])? + 4);
                }
            }
            ensure!(calls.len() == 1, "expected one lookup fixup")
        }
        Ok(calls)
    }
    fn state(&self, g: &mut Gdb) -> Result<Json> {
        let mut s = json!({"packet":hex::encode(g.read(self.packet,self.len)?),"ctx":hex::encode(g.read(self.ctx,16)?)});
        if !self.doc["map"].is_null() {
            let addr = le(&g.read(TABLE + 20, 4)?)?;
            s["address"] = json!(addr);
            if addr != 0 {
                s["value"] = json!(hex::encode(g.read(addr, 4)?))
            }
        }
        Ok(s)
    }
    fn helper(&self, g: &mut Gdb, id: u64, handle: u64, ptr: u64) -> Result<Json> {
        ensure!(id == 1 && self.doc["binding"]["map"]["handle"] == handle);
        Ok(json!({"id":id,"handle":handle,"ptr":ptr,"key":le(&g.read(ptr,4)?)?}))
    }
    fn interpreter(&self, g: &mut Gdb, trace: &mut Vec<Json>) -> Result<(u64, u64)> {
        for (i, v) in [
            self.image.len() as u64,
            self.len as u64,
            self.packet,
            self.ctx,
            self.top,
        ]
        .into_iter()
        .enumerate()
        {
            g.set(&format!("a{i}"), v)?
        }
        let observe = g.symbol("observe")?;
        let finished = g.symbol("finished")?;
        g.stop(observe)?;
        g.stop(finished)?;
        for _ in 0..LIMIT {
            let regs = g.resume()?;
            if regs[32] == finished {
                return Ok((regs[10] | regs[11] << 32, finished));
            }
            ensure!(regs[32] == observe, "unexpected stop {:#x}", regs[32]);
            let pc = regs[10] as usize;
            let before = g
                .read(regs[11], 88)?
                .as_chunks::<8>()
                .0
                .iter()
                .map(|bytes| le(bytes))
                .collect::<Result<Vec<_>>>()?;
            let mut row = self.state(g)?;
            row["pc"] = json!(pc);
            row["guest_pc"] = json!(observe);
            row["before"] = json!(before);
            if *self.image.get(pc).context("dispatch outside image")? == 0x85 {
                let id = le(self.image.get(pc + 4..pc + 8).context("helper opcode")?)?;
                row["helper"] = self.helper(g, id, before[1], before[2])?;
            }
            trace.push(row)
        }
        bail!("interpreter limit")
    }
    fn native(
        &self,
        g: &mut Gdb,
        calls: &BTreeSet<u64>,
        trace: &mut Vec<Json>,
    ) -> Result<(u64, u64)> {
        for (i, v) in check::registers(self.doc)?.into_iter().enumerate().skip(1) {
            g.set(&format!("x{i}"), v)?
        }
        g.set("pc", self.base)?;
        let mut regs = g.regs()?;
        while trace.len() < LIMIT && regs[32] != RETURN {
            let pc = regs[32];
            ensure!(
                (self.base..self.base + self.image.len() as u64).contains(&pc),
                "PC {pc:#x} outside image"
            );
            let before = regs;
            let mut row = self.state(g)?;
            regs = g.step()?;
            if calls.contains(&pc) {
                ensure!(regs[32] == 0 && regs[1] == pc + 4);
                row["helper"] = self.helper(g, before[10], before[11], before[12])?;
                let ret = g.stop(pc + 4)?;
                let lookup = g.symbol("lookup")?;
                g.set("pc", lookup)?;
                regs = g.resume()?;
                ensure!(regs[32] == pc + 4);
                g.delete(ret)?;
            }
            row["pc"] = json!(pc);
            row["before"] = json!(&before[..32]);
            row["after"] = json!(&regs[..32]);
            row["post"] = self.state(g)?;
            trace.push(row)
        }
        ensure!(regs[32] == RETURN, "native step limit");
        Ok((regs[10], regs[32]))
    }
    fn collect(&self, g: &mut Gdb, p: &Json, layout: &Json, guest: &str) -> Result<Json> {
        let ready = g.symbol("ready")?;
        let id = g.stop(ready)?;
        ensure!(g.resume()?[32] == ready);
        g.delete(id)?;
        let end = self
            .base
            .checked_add(self.image.len() as u64)
            .context("image range")?;
        if self.ebpf {
            ensure!(end <= 0x8020_0000)
        } else {
            ensure!(end <= self.packet || (self.base >= self.top && end <= 0x400000))
        }
        let (packet, ctx) = check::memory(self.doc, p)?;
        g.write(self.base, self.image)?;
        g.write(self.packet, &packet)?;
        g.write(self.ctx, &ctx)?;
        let image = digest(&g.read(self.base, self.image.len())?);
        ensure!(self.doc["image"] == image);
        let calls = self.bind(g, layout)?;
        let linked = digest(&g.read(self.base, self.image.len())?);
        let initial = self.state(g)?;
        let mut trace = Vec::new();
        let (action, return_pc) = if self.ebpf {
            self.interpreter(g, &mut trace)?
        } else {
            self.native(g, &calls, &mut trace)?
        };
        Ok(
            json!({"image":image,"linked":linked,"guest":guest,"initial":initial,"trace":trace,"final":self.state(g)?,"action":action,"return_pc":return_pc}),
        )
    }
}
fn stage(src: &Path, dest: &Path, expected: &Json) -> Result<Vec<u8>> {
    let bytes = read(src)?;
    ensure!(
        digest(&bytes) == *expected,
        "wrong artifact {}",
        src.display()
    );
    if dest.exists() {
        ensure!(
            read(dest)? == bytes,
            "different staged artifact {}",
            dest.display()
        )
    } else {
        create(dest)?.write_all(&bytes)?
    }
    Ok(bytes)
}
pub fn run(root: &Path, out: &Path, pair: &str, i: usize) -> Result<()> {
    ensure_name(pair)?;
    let (program, mode) = pair.split_once('-').context("pair")?;
    let mode = mode.strip_suffix("-short").unwrap_or(mode);
    let stem = format!("{pair}-{i}");
    let dest = out.join(format!("{stem}.actual.json"));
    ensure!(
        !dest.exists() && !out.join(format!("{stem}.check.json")).exists(),
        "existing evidence for {stem}"
    );
    let doc = load(out.join(format!("{pair}.json")))?;
    let p = indexed(&doc, i)?;
    let inputs = &p["inputs"];
    let src = root.join("artifacts").join(program).join("images");
    let image = stage(
        &src.join(format!("{mode}.bin")),
        &out.join(format!("{pair}.bin")),
        &doc["image"],
    )?;
    let layout = serde_json::from_slice(&stage(
        &src.join(format!("{mode}.json")),
        &out.join(format!("{pair}.layout.json")),
        &doc["layout"],
    )?)?;
    let ebpf = doc["mode"] == "ebpf";
    let probe = Guest {
        doc: &doc,
        inputs,
        image: &image,
        packet: num(&doc["packet_base"])?,
        ctx: num(&doc["ctx_base"])?,
        len: num(&inputs["packet_length"])? as usize,
        top: num(&doc["stack_top"])?,
        ebpf,
        base: if ebpf { EBPF_BASE } else { code_base(&doc)? },
    };
    let guest = hash(out.join("guest.elf"))?;
    let container = fs::read_to_string(out.join("container"))?;
    let mut g = Gdb::start(
        container.trim(),
        create(&out.join(format!("{stem}.gdb.log")))?,
    )?;
    let result = probe.collect(&mut g, p, &layout, &guest)?;
    g.finish()?;
    save(&dest, &result)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn map_header_and_lddw() {
        let doc = json!({"map":{"entries":1,"kind":"hash","value_bytes":4},"binding":{"map":{"handle":12,"values_base":0x9000}},"packet_base":0x10000,"stack_top":0x4000});
        let (header, values) = map_data(
            &doc,
            &json!({"packet_length":8,"map_value_0":7,"map_key_0":9}),
        )
        .unwrap();
        assert_eq!(header.len(), 520 * 4);
        assert_eq!(values.len(), 256 * 8);
        assert_eq!(le(&header[24..28]).unwrap(), 0x9000);
        assert_eq!(le(&header[36..40]).unwrap(), 9);
        assert!(values[1..].iter().all(|v| *v == 0));
        let mut image = [0u8; 16];
        image[0] = 0x18;
        image[1] = 0x12;
        let bytes = link(&image, 12).unwrap();
        assert_eq!(&bytes[..5], &[0x18, 2, 0, 0, 12]);
        image[8] = 1;
        assert!(link(&image, 12).is_err());
    }
}
