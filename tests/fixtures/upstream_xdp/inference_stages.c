typedef unsigned char u8;
typedef unsigned int u32;

struct xdp_md {
    u32 data;
    u32 data_end;
};

static const volatile u8 seed[] = {0x17, 0x83};

__attribute__((section("xdp"), used))
int inference_stages(struct xdp_md *ctx)
{
    u8 *packet = (u8 *)(unsigned long)ctx->data;
    u8 *end = (u8 *)(unsigned long)ctx->data_end;
    if (packet + 10 > end)
        return 2;

    u32 rounds = packet[0] & 3;
    u32 result = seed[1];
    u32 index = 8 + (rounds & 1);
    for (u32 i = 0; i < rounds; ++i) {
        result += packet[index];
        ((volatile u8 *)packet)[1] = result;
    }
    return result;
}
