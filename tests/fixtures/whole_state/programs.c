typedef unsigned int u32;
#define SEC(s) __attribute__((section(s), used))

struct ctx {
    u32 data, data_end, data_meta, ingress_ifindex;
};

#ifndef MAP_TYPE
#define MAP_TYPE 2
#endif

#ifndef MAP_ENTRIES
#define MAP_ENTRIES 2
#endif

struct {
    u32 type, key_size, value_size, max_entries;
} counters SEC(".maps") = {MAP_TYPE, 4, 4, MAP_ENTRIES};

static volatile u32 *(*const lookup)(void *, const u32 *) = (void *)1;

SEC("xdp") int pass(struct ctx *ctx)
{
    return 2;
}

SEC("xdp") int helper_pass(struct ctx *ctx)
{
    u32 key = 0;
    lookup(&counters, &key);
    return 2;
}

SEC("xdp") int lookup_hit(struct ctx *ctx)
{
    u32 key = 0;
    return lookup(&counters, &key) ? 1 : 2;
}

SEC("xdp") int lookup_miss(struct ctx *ctx)
{
    u32 key = 0;
    return lookup(&counters, &key) ? 2 : 1;
}

#define ALIAS_PROGRAM(name, other_key)                          \
    SEC("xdp") int name(struct ctx *ctx)                        \
    {                                                           \
        u32 key = 0;                                            \
        volatile u32 *first = lookup(&counters, &key);           \
        if (!first)                                             \
            return 0;                                           \
        key = other_key;                                        \
        volatile u32 *second = lookup(&counters, &key);          \
        if (!second)                                            \
            return 0;                                           \
        *first = 0xa70321;                                      \
        return *second == 0xa70321 ? 2 : 1;                     \
    }

ALIAS_PROGRAM(alias, 0)
ALIAS_PROGRAM(disjoint, 1)

SEC("xdp") int context_write(struct ctx *ctx)
{
    ctx->ingress_ifindex = 75;
    return 2;
}

static __attribute__((noinline)) int leaf(unsigned int arg)
{
    volatile u32 scratch = arg + 1;
    return scratch;
}

SEC("xdp") int internal_call(struct ctx *ctx)
{
    return leaf(1);
}
