.text
.option norvc
.globl storage_memory
storage_memory:
    lw t0, 0(a0)
    li t1, 0x0201
    sh t1, 0(t0)
    andi a1, a1, 1
    add t2, t0, a1
    li t1, 9
    sb t1, 0(t2)
    lbu t3, 0(t0)
    li t1, 7
    sb t1, 0(t0)
    lbu t2, 0(t2)
    sw t3, -4(sp)
    li t1, 3
    sb t1, -3(sp)
    lhu t3, -4(sp)
    sh t3, 8(a0)
    lhu a0, 8(a0)
    slli a0, a0, 8
    or a0, a0, t2
    ret

.section .text.map,"ax"
.globl storage_map
storage_map:
    addi sp, sp, -16
    sw ra, 12(sp)
    sw s0, 8(sp)
    sw zero, 0(sp)
    li a0, 1
    li a1, 0x81000000
    mv a2, sp
    li a3, 0
    li a4, 0
    li a5, 0
    li t0, 0x80010000
    jalr t0
    beqz a0, .Lmiss
    mv s0, a0
    li t0, 0x11223344
    sw t0, 0(s0)
    li t0, 1
    sw t0, 0(sp)
    li a0, 1
    li a1, 0x81000000
    mv a2, sp
    li a3, 0
    li a4, 0
    li a5, 0
    li t0, 0x80010000
    jalr t0
    beqz a0, .Lmiss
    li t0, 42
    sw t0, 0(a0)
    li t0, 0xaa
    sb t0, 1(s0)
    lw a0, 0(s0)
    j .Lreturn
.Lmiss:
    li a0, 0
.Lreturn:
    lw s0, 8(sp)
    lw ra, 12(sp)
    addi sp, sp, 16
    ret
