.text
.globl ret37
.type ret37,@function
ret37:
    r0 = 37
    exit
.size ret37, .-ret37

.globl store55
.type store55,@function
store55:
    r1 = *(u32 *)(r1 + 0)
    *(u8 *)(r1 + 0) = 55
    r0 = 2
    exit
.size store55, .-store55

.globl store56
.type store56,@function
store56:
    r1 = *(u32 *)(r1 + 0)
    *(u8 *)(r1 + 0) = 56
    r0 = 2
    exit
.size store56, .-store56

.globl split_store
.type split_store,@function
split_store:
    r1 = *(u32 *)(r1 + 0)
    *(u32 *)(r1 + 15) = 0x12345678
    r0 = 2
    exit
.size split_store, .-split_store

.globl rank_loop
.type rank_loop,@function
rank_loop:
    r0 = 0
.L_rank_loop:
    r0 += 1
    if r0 < 4 goto .L_rank_loop
    exit
.size rank_loop, .-rank_loop
