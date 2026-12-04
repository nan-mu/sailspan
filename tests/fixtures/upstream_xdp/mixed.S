.text
.option norelax
.option rvc
c.li a0, 6
mul a0, a0, a0
.option norvc
bne a0, zero, 8
addi a0, a0, 64
.option rvc
c.addi a0, 1
c.jr ra
