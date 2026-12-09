.text
.globl storage_memory
.type storage_memory,@function
storage_memory:
    r3 = *(u32 *)(r1 + 0)
    *(u16 *)(r3 + 0) = 0x0201
    r2 &= 1
    r4 = r3
    r4 += r2
    *(u8 *)(r4 + 0) = 9
    r5 = *(u8 *)(r3 + 0)
    *(u8 *)(r3 + 0) = 7
    r0 = *(u8 *)(r4 + 0)
    *(u32 *)(r10 - 4) = r5
    *(u8 *)(r10 - 3) = 3
    r5 = *(u16 *)(r10 - 4)
    *(u16 *)(r1 + 8) = r5
    r5 = *(u16 *)(r1 + 8)
    r5 <<= 8
    r0 |= r5
    exit
.size storage_memory, .-storage_memory

.globl storage_map
.type storage_map,@function
storage_map:
    *(u32 *)(r10 - 4) = 0
    r2 = r10
    r2 += -4
    r1 = 24576 ll
    call 1
    if r0 == 0 goto .Lmiss
    r6 = r0
    *(u32 *)(r6 + 0) = 0x11223344
    *(u32 *)(r10 - 4) = 1
    r2 = r10
    r2 += -4
    r1 = 24576 ll
    call 1
    if r0 == 0 goto .Lmiss
    *(u32 *)(r0 + 0) = 42
    *(u8 *)(r6 + 1) = 0xaa
    r0 = *(u32 *)(r6 + 0)
    exit
.Lmiss:
    r0 = 0
    exit
.size storage_map, .-storage_map
