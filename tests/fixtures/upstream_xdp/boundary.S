.text
.ifdef BRANCH
.option norvc
    beq ra, ra, .Lend
.Lend:
.else
    c.li a0, 2
.ifndef FALLTHROUGH
    c.jr ra
.endif
.endif
