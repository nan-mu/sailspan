function xdp_lookup_hash(key : bits(32)) -> bits(64) = {
  var slot : bits(8) = 0x00;
  var found : bits(1) = 0b0;
  foreach (i from 0 to 255) {
    if i < unsigned(xdp_map_entries) then {
      let delta : bits(32) = xor_vec(xdp_map_keys[i],key);
      let nonzero : bits(32) = delta | sub_bits(0x00000000,delta);
      let hit = xdp_map_present[i] & not_vec(nonzero[31..31]);
      let mask : bits(8) = sub_bits(0x00,zero_extend(hit));
      slot = slot | (get_slice_int(8,i,0) & mask);
      found = found | hit
    }
  };
  if found == 0b1 then xdp_map_values_base + zero_extend(slot @ 0b000)
  else sail_zeros(64)
}
