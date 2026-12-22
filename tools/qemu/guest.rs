#![no_std]
#![no_main]
use core::{
    arch::{asm, global_asm},
    slice,
};
use rbpf::{EbpfVmMbuff, mcu::McuEnv};

global_asm!(
    r#"
.section .boot,"ax"
.global _start
_start:
    li t0, -1
    csrw pmpaddr0, t0
    li t0, 15
    csrw pmpcfg0, t0
    li t0, 0x81000000
    li t1, 4096
    add t1, t1, t0
1:
    addi t1, t1, -4
    sw zero, 0(t1)
    bne t1, t0, 1b
    li t1, 0x201000cf
    sw t1, 0(t0)
    li t1, 0x200000cf
    li t2, 2048
    add t2, t2, t0
    sw t1, 0(t2)
    li t1, 0x202000cf
    sw t1, 2044(t2)
    li t0, 0x80081000
    csrw satp, t0
    sfence.vma
    li t0, 0x800
    csrw mstatus, t0
    la t0, ready
    csrw mepc, t0
    li sp, 0x803ff000
    mret
.global ready
ready:
    call run
.global finished
finished:
    j finished
.global observe
observe:
    ret
"#
);

#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    unsafe { asm!("ebreak", options(noreturn)) }
}

// GDB supplies the image length, packet length and bound memory addresses.
#[unsafe(no_mangle)]
unsafe extern "C" fn run(size: usize, len: usize, packet: usize, ctx: usize, top: usize) -> u64 {
    unsafe {
        assert!((1..=0x100000).contains(&size));
        assert!(
            matches!(packet, 0x1000 | 0x10000 | 0x20000)
                && ctx == 0x2000
                && top == 0x4000
                && (len <= 1518 || (packet == 0x20000 && len == 8258))
        );
        let code = slice::from_raw_parts(0x80100000 as *const u8, size);
        let vm = EbpfVmMbuff::new(Some(code)).unwrap();
        let pkt = slice::from_raw_parts_mut(packet as *mut u8, len);
        let md = slice::from_raw_parts_mut(ctx as *mut u8, 16);
        let stack = slice::from_raw_parts_mut((top - 512) as *mut u8, 512);
        vm.execute_program_mcu(
            pkt,
            md,
            stack,
            &McuEnv::new(helper, permitted, || rbpf::mcu::Step::Go),
        )
        .unwrap()
    }
}

// The debugger writes a header (handle, type, packet range, stack top) and
// 256 (present, key) pairs. Values have the binding's eight-byte stride.
const TABLE: usize = 0x80210000;

fn table(i: usize) -> u32 {
    unsafe { ((TABLE + 4 * i) as *const u32).read_volatile() }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn lookup(id: u32, handle: u32, ptr: usize) -> usize {
    assert!(id == 1 && handle != 0 && handle == table(0));
    let packet = table(2) as usize;
    let end = packet + table(3) as usize;
    let top = table(4) as usize;
    assert!((ptr >= packet && ptr + 4 <= end) || (ptr >= top - 1024 && ptr + 4 <= top));
    let key = unsafe { (ptr as *const u32).read_unaligned() };
    let slot = match table(1) {
        1 => (0..256).find(|i| table(8 + 2 * i) == 1 && table(9 + 2 * i) == key),
        2 => (key < 256).then_some(key as usize),
        _ => panic!(),
    };
    let base = table(6) as usize;
    assert!(matches!(base, 0x6000 | 0x9000));
    let addr = slot.map_or(0, |i| base + 8 * i);
    unsafe { ((TABLE + 20) as *mut usize).write_volatile(addr) };
    addr
}

fn helper(id: u32, args: [u64; 5]) -> u64 {
    lookup(id, args[0] as u32, args[1] as usize) as u64
}

fn permitted(addr: u64, len: usize) -> bool {
    let start = table(5) as u64;
    start != 0
        && addr >= start
        && addr
            .checked_add(len as u64)
            .is_some_and(|end| end <= start + 4)
}
