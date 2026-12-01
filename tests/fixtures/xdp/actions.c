// Build each function as a separate eBPF entry so that tests select a real ELF symbol.
#define XDP(name) __attribute__((section(name), used))
struct ctx { unsigned data, end; };

XDP("always_drop") int drop(struct ctx *ctx) { return 1; }
XDP("always_pass") int pass(struct ctx *ctx) { return 2; }
XDP("spill_drop") int spill(struct ctx *ctx) { volatile int x = 1; return x; }

XDP("rare_byte") int rare(struct ctx *ctx) {
    unsigned char *data = (void *)(unsigned long)ctx->data;
    unsigned char *end = (void *)(unsigned long)ctx->end;
    return data + 1 <= end && data[0] == 0xa7 ? 1 : 2;
}

XDP("restore_byte") int restore(struct ctx *ctx) {
    volatile unsigned char *data = (void *)(unsigned long)ctx->data;
    unsigned char *end = (void *)(unsigned long)ctx->end;
    if (data + 1 <= end) {
        unsigned char saved = *data;
        *data = 1;
        *data = saved;
    }
    return 2;
}

XDP("bounded_loop") int loop(struct ctx *ctx) {
    unsigned char *data = (void *)(unsigned long)ctx->data;
    unsigned char *end = (void *)(unsigned long)ctx->end;
    unsigned char any = 0;
#pragma clang loop unroll(disable)
    for (unsigned i = 0; i < 3 && data + i + 1 <= end; i++)
        any |= data[i];
    return any ? 2 : 1;
}

XDP("unrolled_loop") int unrolled(struct ctx *ctx) {
    unsigned char *p = (void *)(unsigned long)ctx->data;
    unsigned char *end = (void *)(unsigned long)ctx->end;
    if (p + 1 <= end && p[0]) return 2;
    if (p + 2 <= end && p[1]) return 2;
    if (p + 3 <= end && p[2]) return 2;
    return 1;
}

XDP("ordered_writes") int ordered(struct ctx *ctx) {
    volatile unsigned char *p = (void *)(unsigned long)ctx->data;
    unsigned char *end = (void *)(unsigned long)ctx->end;
    if (p + 2 <= end) { p[0] = 3; p[1] = 7; }
    return 2;
}

XDP("reversed_writes") int reversed(struct ctx *ctx) {
    volatile unsigned char *p = (void *)(unsigned long)ctx->data;
    unsigned char *end = (void *)(unsigned long)ctx->end;
    if (p + 2 <= end) { p[1] = 7; p[0] = 3; }
    return 2;
}

XDP("second_argument") int second(struct ctx *ctx, unsigned value) { return value == 37 ? 1 : 2; }
XDP("third_argument") int third(struct ctx *ctx, unsigned unused, unsigned value) { return value == 37 ? 1 : 2; }

XDP("fixed_header_payload") int header_payload(struct ctx *ctx) {
    const unsigned char *data = (void *)(unsigned long)ctx->data;
    const unsigned char *end = (void *)(unsigned long)ctx->end;
    return data + 2 <= end && data[0] == 0x42 && data[1] == 0xa7 ? 1 : 2;
}
