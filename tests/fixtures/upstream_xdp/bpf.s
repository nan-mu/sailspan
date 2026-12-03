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

.globl nested_callee_key
.type nested_callee_key,@function
nested_callee_key:
    call inner_callee_key
    exit
.size nested_callee_key, .-nested_callee_key

.globl nested_caller_key
.type nested_caller_key,@function
nested_caller_key:
    r2 = r10
    r2 += -4
    *(u32 *)(r2 + 0) = 0
    call inner_caller_key
    exit
.size nested_caller_key, .-nested_caller_key

.type inner_callee_key,@function
inner_callee_key:
    r2 = r10
    r2 += -4
    *(u32 *)(r2 + 0) = 0
    r1 = 24576 ll
    call 1
    r0 = 2
    exit
.size inner_callee_key, .-inner_callee_key

.type inner_caller_key,@function
inner_caller_key:
    r1 = 24576 ll
    call 1
    r0 = 2
    exit
.size inner_caller_key, .-inner_caller_key
