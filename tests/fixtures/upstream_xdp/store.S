.text
.option rvc
.globl entry
entry:
    lw t0, 0(a0)
    li t1, 55
    sb t1, 0(t0)
    li a0, 2
    ret
