//! Synchronous GDB/MI driver. A running result is followed by an async stop.
use super::*;
use std::io::{BufRead, BufReader};
use std::process::{ChildStdin, ChildStdout};

pub struct Gdb {
    child: Child,
    input: ChildStdin,
    output: BufReader<ChildStdout>,
    log: File,
    guest: Qemu,
}

// A private monitor on the Docker stdin pipe lets the host terminate exactly
// this guest without a shell, a second TCP listener or a shared PID file.
struct Qemu(Child);
impl Qemu {
    fn start(container: &str, log: &File) -> Result<Self> {
        let child = Command::new("docker")
            .args([
                "exec",
                "-i",
                "-w",
                "/evidence",
                container,
                "timeout",
                "100",
                "qemu-system-riscv32",
                "-machine",
                "virt",
                "-m",
                "64M",
                "-smp",
                "1",
                "-bios",
                "none",
                "-display",
                "none",
                "-serial",
                "none",
                "-monitor",
                "stdio",
                "-S",
                "-gdb",
                "tcp:127.0.0.1:1234",
                "-device",
                "loader,file=guest.elf,cpu-num=0",
            ])
            .stdin(Stdio::piped())
            .stdout(log.try_clone()?)
            .stderr(log.try_clone()?)
            .spawn()?;
        Ok(Self(child))
    }
    fn quit(&mut self) -> Result<()> {
        if let Some(mut input) = self.0.stdin.take() {
            writeln!(input, "quit")?;
        }
        ensure!(self.0.wait()?.success(), "QEMU failed");
        Ok(())
    }
}
impl Drop for Qemu {
    fn drop(&mut self) {
        let _ = self.quit();
    }
}
fn field<'a>(record: &'a str, key: &str) -> Result<&'a str> {
    let (_, tail) = record
        .split_once(&format!("{key}=\""))
        .with_context(|| format!("missing {key} in {record}"))?;
    Ok(tail.split_once('"').context("unterminated MI value")?.0)
}
fn number(value: &str) -> Result<u64> {
    let v = value.split_whitespace().next().context("empty value")?;
    Ok(if let Some(x) = v.strip_prefix("0x") {
        u64::from_str_radix(x, 16)?
    } else {
        v.parse()?
    })
}
fn registers(record: &str) -> Result<[u64; 33]> {
    let mut regs = [0; 33];
    let mut count = 0;
    for entry in record.split("{number=").skip(1) {
        let n = number(field(&format!("number={entry}"), "number")?)? as usize;
        ensure!(n == count && n < 33, "unexpected register {n}");
        regs[n] = number(field(entry, "value")?)?;
        count += 1
    }
    ensure!(count == 33, "incomplete RV32 register file");
    Ok(regs)
}
fn response(mut lines: impl BufRead, mut log: impl Write) -> Result<String> {
    let mut running = false;
    let mut line = String::new();
    loop {
        line.clear();
        ensure!(lines.read_line(&mut line)? > 0, "GDB closed connection");
        log.write_all(line.as_bytes())?;
        let s = line.trim_end();
        if s.starts_with("^error") || s.starts_with("*stopped,reason=\"exited") {
            bail!("GDB: {s}")
        }
        if s.starts_with("^running") {
            running = true;
            continue;
        }
        if s.starts_with("^done")
            || s.starts_with("^connected")
            || s.starts_with("^exit")
            || (running && s.starts_with("*stopped"))
        {
            return Ok(s.into());
        }
    }
}
impl Gdb {
    pub fn start(container: &str, log: File) -> Result<Self> {
        let guest = Qemu::start(container, &log)?;
        let mut child = Command::new("docker")
            .args([
                "exec",
                "-i",
                "-w",
                "/evidence",
                container,
                "timeout",
                "90",
                "gdb-multiarch",
                "-nx",
                "-q",
                "-iex",
                "set auto-load off",
                "--interpreter=mi2",
                "guest.elf",
            ])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(log.try_clone()?)
            .spawn()?;
        let mut g = Self {
            guest,
            input: child.stdin.take().unwrap(),
            output: BufReader::new(child.stdout.take().unwrap()),
            child,
            log,
        };
        for cmd in [
            "-gdb-set pagination off",
            "-gdb-set confirm off",
            "-gdb-set language c",
            "-gdb-set tcp auto-retry on",
            "-target-select remote 127.0.0.1:1234",
        ] {
            g.cmd(cmd)?;
        }
        Ok(g)
    }
    fn cmd(&mut self, cmd: &str) -> Result<String> {
        writeln!(self.log, "> {cmd}")?;
        writeln!(self.input, "{cmd}")?;
        self.input.flush()?;
        response(&mut self.output, &mut self.log).with_context(|| cmd.to_string())
    }
    pub fn symbol(&mut self, name: &str) -> Result<u64> {
        number(field(
            &self.cmd(&format!(
                "-data-evaluate-expression \"(unsigned int)&{name}\""
            ))?,
            "value",
        )?)
    }
    pub fn set(&mut self, name: &str, value: u64) -> Result<()> {
        self.cmd(&format!(
            "-data-evaluate-expression \"${name} = 0x{value:x}\""
        ))?;
        Ok(())
    }
    pub fn regs(&mut self) -> Result<[u64; 33]> {
        let nums = (0..33).map(|i| i.to_string()).collect::<Vec<_>>().join(" ");
        registers(&self.cmd(&format!("-data-list-register-values x {nums}"))?)
    }
    pub fn read(&mut self, addr: u64, len: usize) -> Result<Vec<u8>> {
        if len == 0 {
            return Ok(vec![]);
        }
        let reply = self.cmd(&format!("-data-read-memory-bytes 0x{addr:x} {len}"))?;
        let data = hex::decode(field(&reply, "contents")?)?;
        ensure!(data.len() == len, "short read at {addr:#x}");
        Ok(data)
    }
    pub fn write(&mut self, addr: u64, bytes: &[u8]) -> Result<()> {
        for (i, chunk) in bytes.chunks(4096).enumerate() {
            let base = addr + (i * 4096) as u64;
            self.cmd(&format!(
                "-data-write-memory-bytes 0x{base:x} {}",
                hex::encode(chunk)
            ))?;
            ensure!(
                self.read(base, chunk.len())? == chunk,
                "write mismatch at {base:#x}"
            );
        }
        Ok(())
    }
    pub fn stop(&mut self, addr: u64) -> Result<u64> {
        number(field(
            &self.cmd(&format!("-break-insert -h *0x{addr:x}"))?,
            "number",
        )?)
    }
    pub fn delete(&mut self, id: u64) -> Result<()> {
        self.cmd(&format!("-break-delete {id}"))?;
        Ok(())
    }
    pub fn resume(&mut self) -> Result<[u64; 33]> {
        self.cmd("-exec-continue")?;
        self.regs()
    }
    pub fn step(&mut self) -> Result<[u64; 33]> {
        self.cmd("-exec-step-instruction")?;
        self.regs()
    }
    pub fn finish(mut self) -> Result<()> {
        self.cmd("-target-detach")?;
        self.cmd("-gdb-exit")?;
        ensure!(self.child.wait()?.success(), "GDB process failed");
        self.guest.quit()
    }
}
impl Drop for Gdb {
    fn drop(&mut self) {
        if let Ok(None) = self.child.try_wait() {
            let _ = writeln!(self.input, "-gdb-exit");
            let _ = self.child.wait();
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn async_stop() {
        let transcript =
            b"^running\n*running,thread-id=\"all\"\n(gdb) \n*stopped,reason=\"breakpoint-hit\"\n";
        assert!(
            response(&transcript[..], std::io::sink())
                .unwrap()
                .starts_with("*stopped")
        );
        for s in [
            "^error,msg=\"bad\"\n",
            "^running\n",
            "^running\n*stopped,reason=\"exited-normally\"\n",
        ] {
            assert!(response(s.as_bytes(), std::io::sink()).is_err())
        }
    }
    #[test]
    fn register_order() {
        let records = (0..33)
            .map(|i| format!("{{number=\"{i}\",value=\"0x{i:x}\"}}"))
            .collect::<Vec<_>>();
        let line = format!("^done,register-values=[{}]", records.join(","));
        assert_eq!(registers(&line).unwrap()[32], 32);
        assert!(registers(&records[1..].join(",")).is_err());
    }
}
