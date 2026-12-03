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

.globl helper_dirty_read
.type helper_dirty_read,@function
helper_dirty_read:
    r2 = r10
    r2 += -4
    *(u32 *)(r2 + 0) = 0
    r1 = 24576 ll
    call 1
    r0 = r3
    exit
.size helper_dirty_read, .-helper_dirty_read

.globl helper_overwrite
.type helper_overwrite,@function
helper_overwrite:
    r2 = r10
    r2 += -4
    *(u32 *)(r2 + 0) = 0
    r1 = 24576 ll
    call 1
    r3 = 2
    r0 = r3
    exit
.size helper_overwrite, .-helper_overwrite

.globl internal_reset_r3
.type internal_reset_r3,@function
internal_reset_r3:
    r3 = 17
    call leaf_defined_r0
    r0 = r3
    exit
.size internal_reset_r3, .-internal_reset_r3

.globl internal_restore_r6
.type internal_restore_r6,@function
internal_restore_r6:
    r6 = 23
    call leaf_defined_r0
    r0 = r6
    exit
.size internal_restore_r6, .-internal_restore_r6

.globl internal_undefined_r6
.type internal_undefined_r6,@function
internal_undefined_r6:
    r6 = 23
    call leaf_undefined_r6
    exit
.size internal_undefined_r6, .-internal_undefined_r6

.type leaf_defined_r0,@function
leaf_defined_r0:
    r6 = 99
    r0 = 2
    exit
.size leaf_defined_r0, .-leaf_defined_r0

.type leaf_undefined_r6,@function
leaf_undefined_r6:
    r0 = r6
    exit
.size leaf_undefined_r6, .-leaf_undefined_r6
