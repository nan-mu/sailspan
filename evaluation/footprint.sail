// The adapter exposes the model's execution outcome in the Trace.
register sailspan_outcome : ExecutionResult = SUCCESS

function sailspan_step(words : bits(128)) -> ExecutionResult = {
  let first = words[63 .. 0];
  if first[7 .. 0] == 0x18 then {
    sail_instr_announce(words);
    let second = words[127 .. 64];
    match decode_ldimm64_words(canonicalize_insn_word(first), second) {
      Some(insn) => execute(insn),
      None() => Illegal_Instruction("invalid LDDW encoding"),
    }
  } else {
    sail_instr_announce(first);
    execute(ext_decode(first))
  }
}

// The concrete vector index selects supplied words without constraining the
// architectural PC. All calls share one Isla frame and solver checkpoint.
val sailspan_node : forall 'n, 'n > 0. (int('n), vector('n, bits(128))) -> unit
function sailspan_node(count, words) = {
  var running : bool = true;
  foreach (i from 0 to count - 1) {
    if running then {
      sail_end_cycle();
      let step_result = sailspan_step(words[i]);
      sailspan_outcome = step_result;
      running = match step_result {
        Retire_Success() => true,
        _ => false,
      };
    };
  }
}
