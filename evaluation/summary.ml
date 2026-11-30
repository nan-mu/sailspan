open Isla_lang.AST

module Ids = Map.Make (Int)
module Symbols = Set.Make (Int)
module Registers = Map.Make (String)

let require condition message = if not condition then failwith message

let tree_of_string filename text =
  let input = Lexing.from_string text in
  Lexing.set_filename input filename;
  try Isla_lang.Parser.whole_tree_start Isla_lang.Lexer.token input with error ->
    let position = Lexing.lexeme_start_p input in
    failwith (Printf.sprintf "%s:%d:%d: %s" filename position.pos_lnum
      (position.pos_cnum - position.pos_bol + 1) (Printexc.to_string error))

(* Retain native AST constructors and erase parser locations, which change
   during printing. Unsupported events must not become a success summary. *)
let rec expression = function
  | Val (value, _) -> Val (value, ())
  | Unop (op, x, _) -> Unop (op, expression x, ())
  | Binop (op, x, y, _) -> Binop (op, expression x, expression y, ())
  | Manyop (op, xs, _) -> Manyop (op, List.map expression xs, ())
  | Ite (x, y, z, _) -> Ite (expression x, expression y, expression z, ())

let event = function
  | Smt (DeclareConst (id, ty), _) -> Smt (DeclareConst (id, ty), ())
  | Smt (DefineConst (id, exp), _) -> Smt (DefineConst (id, expression exp), ())
  | Smt (Assert exp, _) -> Smt (Assert (expression exp), ())
  | Smt (DefineEnum (name, size, values), _) -> Smt (DefineEnum (name, size, values), ())
  | Branch (id, loc, _) -> Branch (id, loc, ())
  | Cycle _ -> Cycle ()
  | Instr (value, _) -> Instr (value, ())
  | AssumeReg (name, fields, value, _) -> AssumeReg (name, fields, value, ())
  | ReadReg (name, fields, value, _) -> ReadReg (name, fields, value, ())
  | WriteReg (name, fields, value, _) -> WriteReg (name, fields, value, ())
  | ReadMem (value, request, addr, size, tag, _) -> ReadMem (value, request, addr, size, tag, ())
  | WriteMem (ok, request, addr, value, size, tag, _) ->
      WriteMem (ok, request, addr, value, size, tag, ())
  | AbstractPrimop (name, value, args, _) -> AbstractPrimop (name, value, args, ())
  | _ -> failwith "unsupported event in Node ITL"

let rec erase_locations (TreeTrace (events, fork)) =
  let fork = match fork with
    | End -> End
    | Cases (source, paths) -> Cases (source, List.map erase_locations paths)
  in
  TreeTrace (List.map event events, fork)

let strip = function
  | BareTree tree -> ([], erase_locations tree)
  | TreeWithSegments (Segments segments, tree) -> (segments, erase_locations tree)

let render ast =
  let buffer = Buffer.create 4096 in
  PPrint.ToBuffer.compact buffer (Isla_lang.PP.pp_whole_tree ast);
  Buffer.contents buffer

let parse filename =
  let ast = In_channel.with_open_text filename (fun input ->
    tree_of_string filename (In_channel.input_all input)) in
  let parsed = strip ast in
  require (parsed = strip (tree_of_string filename (render ast)))
    "ITL changed structurally during parse-print-parse";
  parsed

let find id scope =
  match Ids.find_opt id scope with
  | Some binding -> binding
  | None -> failwith (Printf.sprintf "undefined symbol v%d" id)

let dependencies scope = function
  | Val_Symbolic id -> Symbols.add id (snd (find id scope))
  | _ -> Symbols.empty

let union = List.fold_left Symbols.union Symbols.empty

let rec references scope = function
  | Val (value, _) -> dependencies scope value
  | Unop (_, x, _) -> references scope x
  | Binop (_, x, y, _) -> union (List.map (references scope) [x; y])
  | Ite (x, y, z, _) -> union (List.map (references scope) [x; y; z])
  | Manyop (_, xs, _) -> union (List.map (references scope) xs)

let rec check_value scope = function
  | RegVal_Base value -> ignore (dependencies scope value)
  | RegVal_Vector values | RegVal_List values -> List.iter (check_value scope) values
  | RegVal_Struct fields -> List.iter (fun (_, value) -> check_value scope value) fields
  | RegVal_Constructor (_, value) -> check_value scope value
  | RegVal_I _ | RegVal_String _ | RegVal_Unit -> ()
  | RegVal_Poison -> failwith "poison in Node state"

let symbol = function
  | RegVal_Base (Val_Symbolic id) -> id
  | _ -> failwith "expected a symbolic value in Node ITL"

type instruction = { id : int; bytes : int list; relocations : Yojson.Basic.t list }

type memory_effect = Ordinary | Load of int | Store of int
type store = { guard : int; address : unit exp; data : unit exp; width : int }
type observed_byte = { address_id : int; value_id : int }

type state = {
  scope : (ty option * Symbols.t) Ids.t;
  definitions : unit exp Ids.t;
  regs : valu Registers.t;
  remaining : instruction list;
  cycle : bool;
  active : memory_effect option;
  outcome : string option;
  entry_memory : observed_byte list;
  input_bytes : observed_byte list;
  memory_assertions : unit exp list;
  stores : store list;
  pending_store : int option;
  store_success : bool option;
}

let add id binding state =
  require (not (Ids.mem id state.scope)) "duplicate scoped SMT declaration or definition";
  { state with scope = Ids.add id binding state.scope }

let check_entry state =
  require (Registers.find_opt "host_endian" state.regs =
    Some (RegVal_Base (Val_Enum "HostLittleEndian"))) "missing little-endian entry assumption";
  let registers = List.init 11 (fun i -> (Printf.sprintf "r%d" i, 64)) @ [("PC", 128)] in
  let inputs = List.fold_left (fun seen (name, width) ->
    let id = symbol (Registers.find name state.regs) in
    require (fst (find id state.scope) = Some (Ty_BitVec width) && not (Symbols.mem id seen))
      ("non-independent symbolic entry register " ^ name);
    Symbols.add id seen) Symbols.empty registers in
  ignore inputs

let has_elf instruction =
  let open Yojson.Basic.Util in
  List.exists (fun item -> item |> member "format" |> to_string = "elf") instruction.relocations

let opcode instruction =
  "#x" ^ String.concat "" (List.rev_map (Printf.sprintf "%02x") instruction.bytes)

let operand_label instruction half = Printf.sprintf "i%d_reloc_%s" instruction.id half

let check_opcode scope segments encoded instruction value =
  if encoded || not (has_elf instruction) then
    require (value = RegVal_Base (Val_Bits (opcode instruction))) "ITL opcode disagrees with prepared bytes"
  else (
    let used = dependencies scope (Val_Symbolic (symbol value)) in
    List.iter (fun half ->
      let id = List.assoc (operand_label instruction half) segments in
      require (fst (find id scope) = Some (Ty_BitVec 32) && Symbols.mem id used)
        "effective opcode lost a relocation operand") ["hi"; "lo"])

let variable id = Val (Val_Symbolic id, ())
let scalar = function
  | RegVal_Base (Val_Symbolic _ | Val_Bits _ as value) -> Val (value, ())
  | _ -> failwith "expected a scalar memory term"

let eq lhs rhs = Binop (Eq, lhs, rhs, ())
let neg term = Unop (Not, term, ())

let byte_address address offset =
  if offset = 0 then address else
    let delta = Val (Val_Bits (Printf.sprintf "#x%016x" offset), ()) in
    Manyop (Bvmanyarith Bvadd, [address; delta], ())

let lane value offset = Unop (Extract (8 * offset + 7, 8 * offset), value, ())

let memory_effect instruction =
  let opcode = List.hd instruction.bytes in
  let width = match opcode land 0x18 with 0 -> 4 | 8 -> 2 | 16 -> 1 | _ -> 8 in
  match opcode land 7 with
  | 1 -> Load width
  | 2 | 3 -> Store width
  | _ -> Ordinary

(* Validate the constraints carried by the native tree against its memory
   events. The address observations and stores supply the operands. No
   expression is executed or rewritten by the consumer. *)
let check_read state address result =
  let stores = List.rev state.stores in
  let check_byte history (offset, observation) =
    let addr = variable observation.address_id in
    let entry = variable observation.value_id in
    require (Ids.find_opt observation.address_id state.definitions = Some (byte_address address offset))
      "entry byte address differs from the read";
    List.iter (fun prior ->
      let alias = eq addr (variable prior.address_id) in
      let equal_byte = eq entry (variable prior.value_id) in
      let expected = Manyop (Or, [neg alias; equal_byte], ()) in
      require (List.mem expected state.memory_assertions) "missing entry-memory alias constraint") history;
    let stored = List.fold_left (fun latest store ->
      List.init store.width Fun.id |> List.fold_left (fun latest offset ->
        let equal_address = eq addr (byte_address store.address offset) in
        let guard = Manyop (And, [variable store.guard; equal_address], ()) in
        Ite (guard, lane store.data offset, latest, ())) latest) entry stores in
    let lhs = lane result offset in
    let rhs = List.find_map (function Binop (Eq, term, rhs, ()) when term = lhs -> Some rhs
      | _ -> None) state.memory_assertions in
    require (Option.is_some rhs) "read lacks lane constraints";
    require (rhs = Some stored) "read lane differs from sequential memory";
    observation :: history
  in
  List.rev state.input_bytes |> List.mapi (fun offset item -> (offset, item))
  |> List.fold_left check_byte state.entry_memory

let rec store_predicate definitions guard = function
  | Val (Val_Symbolic id, ()) when id = guard -> Some true
  | Val (Val_Symbolic id, ()) ->
      Option.bind (Ids.find_opt id definitions) (store_predicate definitions guard)
  | Unop (Not, term, ()) -> Option.map not (store_predicate definitions guard term)
  | Binop (Eq, Val (Val_Bool value, ()), term, ())
  | Binop (Eq, term, Val (Val_Bool value, ()), ()) ->
      Option.map ((=) value) (store_predicate definitions guard term)
  | _ -> None

let step segments encoded state event =
  let check = check_value state.scope in
  match event with
  | Smt (DeclareConst (id, ty), ()) -> add id (Some ty, Symbols.empty) state
  | Smt (DefineConst (id, exp), ()) ->
      let state = add id (None, references state.scope exp) state in
      { state with definitions = Ids.add id exp state.definitions }
  | Smt (Assert exp, ()) ->
      ignore (references state.scope exp);
      { state with memory_assertions = exp :: state.memory_assertions }
  | Smt (DefineEnum _, ()) | Branch _ -> state
  | Cycle () ->
      require (state.active = None && not state.cycle &&
        (state.outcome = None || state.outcome = Some "Retire_Success"))
        "instruction cycle follows a nonretired outcome";
      if state.outcome = None then check_entry state;
      { state with cycle = true; memory_assertions = [] }
  | Instr (value, ()) ->
      require (state.cycle && state.active = None) "missing instruction cycle";
      (match state.remaining with
       | [] -> failwith "ITL executes beyond the prepared Node"
       | instruction :: remaining ->
           check_opcode state.scope segments encoded instruction value;
           { state with remaining; cycle = false; active = Some (memory_effect instruction); outcome = None })
  | AssumeReg (name, Nil, value, ()) ->
      check value;
      (match Registers.find_opt name state.regs with
       | Some prior -> require (prior = value) ("changed register assumption " ^ name); state
       | None -> { state with regs = Registers.add name value state.regs })
  | ReadReg (name, Nil, value, ()) ->
      check value;
      Option.iter (fun prior -> require (prior = value) ("register dependency differs for " ^ name))
        (Registers.find_opt name state.regs);
      state
  | WriteReg ("sailspan_outcome", Nil, RegVal_Constructor (code, detail), ()) ->
      require (state.active = Some Ordinary && state.input_bytes = [])
        "missing active instruction or memory event";
      require (state.pending_store = None) "store outcome is missing its fork";
      Option.iter (fun success ->
        require (if success then code = "Retire_Success" else
          code = "Illegal_Instruction" && detail = RegVal_String "\"memory store failed\"")
          "store path outcome differs from its success guard") state.store_success;
      check detail;
      { state with active = None; outcome = Some code; store_success = None }
  | WriteReg (name, Nil, value, ()) ->
      require (Option.is_some state.active) ("register write outside an instruction: " ^ name);
      check value;
      { state with regs = Registers.add name value state.regs }
  | AbstractPrimop ("sailspan_input_byte", value, ListArgs [addr], ()) ->
      require (match state.active with Some (Load _) -> true | _ -> false)
        "memory observation outside a load";
      check addr;
      let id = symbol value in
      require (fst (find id state.scope) = Some (Ty_BitVec 8))
        "invalid entry memory byte";
      let byte = { address_id = symbol addr; value_id = id } in
      require (not (List.mem byte state.input_bytes || List.mem byte state.entry_memory))
        "duplicate entry-memory observation";
      { state with input_bytes = byte :: state.input_bytes }
  | ReadMem (value, request, addr, bytes, None, ()) ->
      List.iter check [value; request; addr];
      require (state.active = Some (Load bytes) &&
        bytes = List.length state.input_bytes &&
        fst (find (symbol value) state.scope) = Some (Ty_BitVec (bytes * 8)))
        "read lacks input byte observations";
      let entry_memory = check_read state (scalar addr) (scalar value) in
      { state with entry_memory; input_bytes = []; memory_assertions = []; active = Some Ordinary }
  | WriteMem (ok, request, addr, value, bytes, None, ()) ->
      List.iter check [ok; request; addr; value];
      let guard = symbol ok in
      require (state.active = Some (Store bytes) &&
        fst (find guard state.scope) = Some Ty_Bool &&
        List.for_all (fun store -> store.guard <> guard) state.stores)
        "write lacks an active instruction or a Boolean success flag";
      let store = { guard; address = scalar addr; data = scalar value; width = bytes } in
      { state with stores = store :: state.stores; active = Some Ordinary; pending_store = Some guard }
  | _ -> failwith "unsupported Node state effect"

let validate instructions filename encoded =
  let segments, tree = parse filename in
  let labels = if encoded then [] else List.concat_map (fun instruction ->
    if has_elf instruction then List.map (operand_label instruction) ["hi"; "lo"] else []) instructions in
  let segments = List.map (fun (Segment (label, width, id)) ->
    require (width = 32) "invalid relocation operand width"; (label, id)) segments in
  require (List.sort String.compare labels = List.sort String.compare (List.map fst segments))
    "missing or unexpected relocation segments";
  require (Symbols.cardinal (Symbols.of_list (List.map snd segments)) = List.length segments)
    "aliased relocation segments";
  let initial = { scope = Ids.empty; definitions = Ids.empty; regs = Registers.empty;
    remaining = instructions; cycle = false; active = None; outcome = None; entry_memory = [];
    input_bytes = []; memory_assertions = []; stores = []; pending_store = None; store_success = None } in
  let rec leaves state (TreeTrace (events, fork)) =
    let state = List.fold_left (step segments encoded) state events in
    match fork with
    | End ->
        require (state.active = None && not state.cycle && state.outcome <> None)
          "incomplete instruction at end of trace";
        let retired = state.outcome = Some "Retire_Success" in
        require (not retired || state.remaining = []) "retired trace omits prepared instructions";
        [retired]
    | Cases (_, children) ->
        require (List.length children >= 2) "incomplete fork";
        let first_assert (TreeTrace (prefix, _)) =
          match List.find_map (function Smt (Assert term, _) -> Some term | _ -> None) prefix with
          | Some term -> term
          | None -> failwith "fork branch lacks a constraint"
        in
        let predicates = List.map first_assert children in
        (match state.pending_store with
         | None -> List.concat_map (leaves state) children
         | Some guard ->
             let outcomes = List.map (store_predicate state.definitions guard) predicates in
             require (List.sort compare outcomes = [Some false; Some true])
               "store fork must cover success and failure";
             List.concat_map (fun (outcome, child) ->
               leaves { state with pending_store = None; store_success = outcome } child)
               (List.combine outcomes children))
  in
  require (List.exists Fun.id (leaves initial tree)) "Node has no retired path"

let relative_to output file =
  let parts path = String.split_on_char '/' (Unix.realpath path) in
  let rec relative dirs file = match dirs, file with
    | x :: xs, y :: ys when x = y -> relative xs ys
    | _, _ -> String.concat "/" (List.map (fun _ -> "..") dirs @ file)
  in
  relative (parts (Filename.dirname output)) (parts file)

let summarize input trace encoded output =
  let open Yojson.Basic.Util in
  let metadata = Yojson.Basic.from_file input in
  let instructions = metadata |> member "instructions" |> to_list |> List.map (fun item ->
    let id = item |> member "id" |> to_int in
    let bytes = item |> member "bytes" |> to_list |> List.map to_int in
    require ((List.length bytes = 8 || List.length bytes = 16) &&
      List.for_all (fun byte -> byte >= 0 && byte < 256) bytes) "invalid prepared bytes";
    let relocations = item |> member "relocations" |> to_list in
    { id; bytes; relocations }) in
  require (instructions <> []) "missing prepared instructions";
  require (List.exists has_elf instructions = Option.is_some encoded) "missing or unexpected encoded trace";
  validate instructions trace false;
  Option.iter (fun file -> validate instructions file true) encoded;
  let index = List.map (fun instruction -> `Assoc [
    ("id", `Int instruction.id); ("slot_count", `Int (List.length instruction.bytes / 8));
    ("relocations", `List instruction.relocations)
  ]) instructions in
  let result = `Assoc (
    List.map (fun key -> (key, `String (metadata |> member key |> to_string))) ["node_id"; "object_sha256"; "endianness"]
    @ List.map (fun key -> (key, `Int (metadata |> member key |> to_int))) ["section_index"; "first_slot"]
    @ [("instructions", `List index); ("itl", `String (relative_to output trace))]
    @ Option.fold ~none:[] ~some:(fun file -> [("encoded_itl", `String (relative_to output file))]) encoded
  ) in
  let file, channel = Filename.open_temp_file ~temp_dir:(Filename.dirname output) "summary-" ".json" in
  Fun.protect ~finally:(fun () -> close_out_noerr channel; if Sys.file_exists file then Sys.remove file) (fun () ->
    Yojson.Basic.pretty_to_channel channel result;
    output_char channel '\n';
    close_out channel;
    Unix.rename file output)

let () =
  try
    let input, trace, output, encoded = match Array.to_list Sys.argv with
      | [_; input; trace; output] -> (input, trace, output, None)
      | [_; input; trace; encoded; output] -> (input, trace, output, Some encoded)
      | _ -> failwith "usage: summary <prepared-node> <node-itl> [encoded-itl] <output-json>"
    in
    let inputs = input :: trace :: Option.to_list encoded in
    let existing = if Sys.file_exists output then Some (Unix.realpath output) else None in
    require (List.for_all (fun name -> output <> name &&
      not (Sys.file_exists name && existing = Some (Unix.realpath name))) inputs)
      "summary aliases an input path";
    if Sys.file_exists output then Sys.remove output;
    summarize input trace encoded output
  with error ->
    prerr_endline (Printexc.to_string error);
    exit 1
