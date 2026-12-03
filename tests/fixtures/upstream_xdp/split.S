.text
.option rvc
.globl entry
entry:
    lw t0, 0(a0)
    li t1, 0x12345678
    sw t1, 15(t0)
    lw t2, 15(t0)
    xor a0, t1, t2
    addi a0, a0, 2
    ret
