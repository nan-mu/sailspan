// The adapter exposes the model's execution outcome in the Trace.
register sailspan_outcome : ExecutionResult = SUCCESS

function sailspan_footprint(word : ebpf_insn) -> unit = {
  sailspan_outcome = execute(ext_decode(word));
}

function sailspan_wide_footprint(words : bits(128)) -> unit = {
  let first = words[63 .. 0];
  let second = words[127 .. 64];
  match decode_ldimm64_words(canonicalize_insn_word(first), second) {
    Some(insn) => sailspan_outcome = execute(insn),
    None() => sailspan_outcome = Illegal_Instruction("invalid LDDW encoding"),
  }
}
