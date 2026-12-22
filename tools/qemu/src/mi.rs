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
    fn start(container: &str, timeout_secs: u64) -> Result<Self> {
        let child = Command::new("docker")
            .args([
                "exec",
                "-i",
                "-w",
                "/evidence",
                container,
                "timeout",
                &(timeout_secs + 10).to_string(),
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
            .stdout(Stdio::null())
            .stderr(Stdio::inherit())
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
fn response(cmd: &str, mut lines: impl BufRead, mut log: impl Write) -> Result<String> {
    let expected = match cmd {
        "-exec-continue" => Some("breakpoint-hit"),
        "-exec-step-instruction" => Some("end-stepping-range"),
        _ => None,
    };
    let mut running = false;
    let mut connected_stop = false;
    let mut line = String::new();
    loop {
        line.clear();
        ensure!(lines.read_line(&mut line)? > 0, "GDB closed connection");
        log.write_all(line.as_bytes())?;
        let s = line.trim_end();
        ensure!(!s.starts_with("> "), "missing MI response");
        if s.starts_with("*stopped") {
            if cmd.starts_with("-target-select ")
                && !connected_stop
                && s.starts_with("*stopped,frame=")
                && !s.contains("reason=")
            {
                connected_stop = true;
                continue;
            }
            ensure!(
                running
                    && s.starts_with(&format!(
                        "*stopped,reason=\"{}\"",
                        expected.context("unexpected stop")?
                    )),
                "unexpected GDB stop: {s}"
            );
            return Ok(s.into());
        }
        if s.starts_with('^') {
            let result = s.split(',').next().unwrap();
            if expected.is_some() {
                ensure!(
                    !running && result == "^running",
                    "unexpected GDB result: {s}"
                );
                running = true;
                continue;
            }
            let want = if cmd.starts_with("-target-select ") {
                "^connected"
            } else if cmd == "-gdb-exit" {
                "^exit"
            } else {
                "^done"
            };
            ensure!(result == want, "unexpected GDB result: {s}");
            return Ok(s.into());
        }
    }
}

pub struct Replay<'a>(&'a [u8]);
impl<'a> Replay<'a> {
    pub fn new(log: &'a [u8]) -> Result<Self> {
        let mut g = Self(log);
        g.connect()?;
        Ok(g)
    }
    pub fn finish(mut self) -> Result<()> {
        self.disconnect()?;
        for line in std::str::from_utf8(self.0)?.lines() {
            // Early Rust logs also captured the monitor echo of "quit".
            ensure!(
                line.is_empty() || line.starts_with("q\x1b[K") && line.ends_with("quit\x1b[K"),
                "trailing MI data"
            );
        }
        Ok(())
    }
}
impl Session for Replay<'_> {
    fn cmd(&mut self, cmd: &str) -> Result<String> {
        self.0 = self
            .0
            .strip_prefix(format!("> {cmd}\n").as_bytes())
            .with_context(|| format!("expected MI command {cmd}"))?;
        response(cmd, &mut self.0, std::io::sink())
    }
}
impl Gdb {
    pub fn start(container: &str, log: File, timeout_secs: u64) -> Result<Self> {
        let guest = Qemu::start(container, timeout_secs)?;
        let mut child = Command::new("docker")
            .args([
                "exec",
                "-i",
                "-w",
                "/evidence",
                container,
                "timeout",
                &timeout_secs.to_string(),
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
            .stderr(Stdio::inherit())
            .spawn()?;
        let mut g = Self {
            guest,
            input: child.stdin.take().unwrap(),
            output: BufReader::new(child.stdout.take().unwrap()),
            child,
            log,
        };
        g.connect()?;
        Ok(g)
    }
    pub fn finish(mut self) -> Result<()> {
        self.disconnect()?;
        ensure!(self.child.wait()?.success(), "GDB process failed");
        self.guest.quit()
    }
}
impl Session for Gdb {
    fn cmd(&mut self, cmd: &str) -> Result<String> {
        writeln!(self.log, "> {cmd}")?;
        writeln!(self.input, "{cmd}")?;
        self.input.flush()?;
        response(cmd, &mut self.output, &mut self.log).with_context(|| cmd.to_string())
    }
}
pub trait Session {
    fn cmd(&mut self, cmd: &str) -> Result<String>;
    fn connect(&mut self) -> Result<()> {
        for cmd in [
            "-gdb-set pagination off",
            "-gdb-set confirm off",
            "-gdb-set language c",
            "-gdb-set tcp auto-retry on",
            "-target-select remote 127.0.0.1:1234",
        ] {
            self.cmd(cmd)?;
        }
        Ok(())
    }
    fn symbol(&mut self, name: &str) -> Result<u64> {
        number(field(
            &self.cmd(&format!(
                "-data-evaluate-expression \"(unsigned int)&{name}\""
            ))?,
            "value",
        )?)
    }
    fn set(&mut self, name: &str, value: u64) -> Result<()> {
        let reply = self.cmd(&format!(
            "-data-evaluate-expression \"${name} = 0x{value:x}\""
        ))?;
        if name == "pc" {
            ensure!(
                number(field(&reply, "value")?)? == value,
                "PC assignment mismatch"
            );
        }
        Ok(())
    }
    fn regs(&mut self) -> Result<[u64; 33]> {
        let nums = (0..33).map(|i| i.to_string()).collect::<Vec<_>>().join(" ");
        registers(&self.cmd(&format!("-data-list-register-values x {nums}"))?)
    }
    fn read(&mut self, addr: u64, len: usize) -> Result<Vec<u8>> {
        if len == 0 {
            return Ok(vec![]);
        }
        let reply = self.cmd(&format!("-data-read-memory-bytes 0x{addr:x} {len}"))?;
        ensure!(
            number(field(&reply, "begin")?)? == addr,
            "MI read address mismatch"
        );
        let data = hex::decode(field(&reply, "contents")?)?;
        ensure!(data.len() == len, "short read at {addr:#x}");
        Ok(data)
    }
    fn write(&mut self, addr: u64, bytes: &[u8]) -> Result<()> {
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
    fn stop(&mut self, addr: u64) -> Result<u64> {
        number(field(
            &self.cmd(&format!("-break-insert -h *0x{addr:x}"))?,
            "number",
        )?)
    }
    fn delete(&mut self, id: u64) -> Result<()> {
        self.cmd(&format!("-break-delete {id}"))?;
        Ok(())
    }
    fn execute(&mut self, cmd: &str) -> Result<[u64; 33]> {
        let stop = self.cmd(cmd)?;
        let pc = number(field(&stop, "frame={addr")?)?;
        let regs = self.regs()?;
        ensure!(regs[32] == pc, "MI stop PC differs from register PC");
        Ok(regs)
    }
    fn resume(&mut self) -> Result<[u64; 33]> {
        self.execute("-exec-continue")
    }
    fn step(&mut self) -> Result<[u64; 33]> {
        self.execute("-exec-step-instruction")
    }
    fn disconnect(&mut self) -> Result<()> {
        self.cmd("-target-detach")?;
        self.cmd("-gdb-exit")?;
        Ok(())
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
            response("-exec-continue", &transcript[..], std::io::sink())
                .unwrap()
                .starts_with("*stopped")
        );
        for s in [
            "^error,msg=\"bad\"\n",
            "^running\n",
            "^running\n*stopped,reason=\"exited-normally\"\n",
        ] {
            assert!(response("-exec-continue", s.as_bytes(), std::io::sink()).is_err())
        }
    }
    #[test]
    fn step_reason() {
        for reason in [
            "end-stepping-range",
            "signal-received",
            "exited",
            "breakpoint-hit",
            "unknown",
        ] {
            let s = format!("^running\n*stopped,reason=\"{reason}\"\n");
            assert_eq!(
                response("-exec-step-instruction", s.as_bytes(), std::io::sink()).is_ok(),
                reason == "end-stepping-range"
            );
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
