// Shared decoder interface. The tagged instruction remains an upstream
// value. Structural facts never replace xdp_step's guard or state updates.
// flow      0 linear, 1 conditional, 2 direct, 3 indirect, 4 exit, 5 unknown
// role      0 silent, 1 load, 2 store, 3 lookup, 4 return
// base      0xff when the model itself selects the memory object
struct xdp_shape = {
  decoded : instruction,
  sequential : bits(64),
  destination : bits(64),
  flow : bits(8),
  role : bits(8),
  base_reg : bits(8),
  displacement : bits(16),
  width : bits(8)
}

function xdp_shape_of(op : instruction, fall : bits(64), target : bits(64),
                      flow : bits(8), role : bits(8)) -> xdp_shape =
  struct {decoded = op, sequential = fall, destination = target,
          flow = flow, role = role, base_reg = 0xff, displacement = 0x0000, width = 0x00}
