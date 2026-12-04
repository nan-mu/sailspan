#ifndef SPECIAL_LENGTH
#define SPECIAL_LENGTH 64
#endif

struct xdp_context {
    unsigned int data;
    unsigned int data_end;
};

__attribute__((section("xdp")))
int length_paths(struct xdp_context *ctx)
{
    unsigned char *data = (void *)(unsigned long)ctx->data;
    unsigned char *end = (void *)(unsigned long)ctx->data_end;
    if (end - data != SPECIAL_LENGTH)
        return 1;
    return (*data & 1) ? 2 : 3;
}
