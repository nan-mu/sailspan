#define ENTRY(name) __attribute__((section(name), used))
struct xdp_context { unsigned int data, data_end; };

#define PACKET ((volatile unsigned char *)(unsigned long)ctx->data)

ENTRY("write_alias") int forward(struct xdp_context *ctx)
{
    volatile unsigned char *p = PACKET;
    unsigned int i = p[2] & 1;
    p[0] = 1;
    p[i] = 2;
    return 2;
}

ENTRY("write_alias_reverse") int reverse(struct xdp_context *ctx)
{
    volatile unsigned char *p = PACKET;
    unsigned int i = p[2] & 1;
    p[i] = 2;
    p[0] = 1;
    return 2;
}

ENTRY("read_then_write") int dependent(struct xdp_context *ctx)
{
    volatile unsigned char *p = PACKET;
    p[0] = 1;
    p[1] = p[0];
    p[0] = 2;
    return 2;
}

ENTRY("same_final_write_order") int independent(struct xdp_context *ctx)
{
    volatile unsigned char *p = PACKET;
    p[0] = 1;
    p[0] = 2;
    p[1] = p[0];
    return 2;
}

ENTRY("bounds_after_write") int fault(struct xdp_context *ctx)
{
    volatile unsigned char *p = PACKET;
    p[0] = 1;
    p[3] = 2;
    return 2;
}

ENTRY("action_from_payload") int symbolic_action(struct xdp_context *ctx)
{
    return 2 + (PACKET[0] & 1);
}
