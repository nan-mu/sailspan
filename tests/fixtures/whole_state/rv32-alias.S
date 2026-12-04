    .option norvc
    .text
    .globl alias
alias:
    addi sp, sp, -16
    sw ra, 12(sp)
    sw zero, 0(sp)
    li a0, 1
    li a1, 0x7000
    mv a2, sp
    li t0, 0x5000
    jalr ra, 0(t0)
    beq a0, zero, miss
    sw a0, 4(sp)

    li a0, 1
    li a1, 0x7000
    mv a2, sp
    li t0, 0x5000
    jalr ra, 0(t0)
    beq a0, zero, miss
    lw t0, 4(sp)
    li t1, 0xa70321
    sw t1, 0(t0)
    lw t2, 0(a0)
    li a0, 2
    j finish
miss:
    li a0, 0
finish:
    lw ra, 12(sp)
    addi sp, sp, 16
    ret
