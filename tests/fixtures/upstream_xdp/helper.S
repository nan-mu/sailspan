.text
.option rvc
.globl entry
entry:
.ifdef NESTED
    addi sp, sp, -16
    sw ra, 12(sp)
    jal ra, .Lcallee
    lw ra, 12(sp)
    addi sp, sp, 16
    ret
.Lcallee:
.endif
    addi sp, sp, -16
    sw ra, 12(sp)
    sw zero, 0(sp)
    li a0, 1
    li a1, 0x81000000
    mv a2, sp
    li a3, 17
    li a4, 23
    li a5, 42
    li t0, 0x80010000
    jalr t0
    sw a0, 0(sp)
    lw ra, 12(sp)
    addi sp, sp, 16
.ifdef DIRTY
    mv a0, a5
.else
    li a0, 2
.endif
    ret
