    .text
    .option norvc
    .globl start
start:
.Lstart:
    addi sp, sp, -16
    sw ra, 12(sp)
    sw zero, 0(sp)
    li a1, 64
    mv a2, sp
    li a0, 1
    # Base-zero relocation against the separate helper symbol at offset 0.
    auipc ra, 0
    jalr ra, -24(ra)
    lw ra, 12(sp)
    addi sp, sp, 16
    li a0, 2
    ret

    # Exercise an ordinary jump to slot offset zero with the helper bound.
    jal zero, .Lstart
    .org 64
    .zero 8

    .section .text.slot_zero,"ax"
    .option rvc
.Lslot_zero:
    c.li a0, 2
    c.jr ra
    jal zero, .Lslot_zero

    .section .text.jit_zero,"ax"
    .option norvc
    addi sp, sp, -592
    sw ra, 588(sp)
    sw s5, 584(sp)
    addi s5, sp, 512
    sw zero, 0(sp)
    li a1, 64
    mv a2, sp
    li a0, 1
    lui t1, 0
    jalr ra, 0(t1)
    lw ra, 588(sp)
    lw s5, 584(sp)
    addi sp, sp, 592
    li a0, 2
    ret
    .org 64
    .zero 8
