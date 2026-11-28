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

type state = {
  scope : (ty option * Symbols.t) Ids.t;
  regs : valu Registers.t;
  remaining : instruction list;
  cycle : bool;
  active : bool;
  outcome : string option;
  input_bytes : int list;
  read_lanes : Symbols.t Ids.t;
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

let track_read_lanes state assertion =
  match state.input_bytes, assertion with
  | entry :: _, Binop (Eq, Unop (Extract (hi, lo), Val (Val_Symbolic id, ()), ()), rhs, ())
      when hi = lo + 7 && lo mod 8 = 0 && lo / 8 = List.length state.input_bytes - 1 ->
      require (Symbols.mem entry (references state.scope rhs)) "read lane lost its entry byte";
      let old = Option.value ~default:Symbols.empty (Ids.find_opt id state.read_lanes) in
      { state with read_lanes = Ids.add id (Symbols.add (lo / 8) old) state.read_lanes }
  | _ -> state

let step segments encoded state event =
  let check = check_value state.scope in
  match event with
  | Smt (DeclareConst (id, ty), ()) -> add id (Some ty, Symbols.empty) state
  | Smt (DefineConst (id, exp), ()) -> add id (None, references state.scope exp) state
  | Smt (Assert exp, ()) -> ignore (references state.scope exp); track_read_lanes state exp
  | Smt (DefineEnum _, ()) | Branch _ -> state
  | Cycle () ->
      require (not state.active && not state.cycle &&
        (state.outcome = None || state.outcome = Some "Retire_Success"))
        "instruction cycle follows a nonretired outcome";
      if state.outcome = None then check_entry state;
      { state with cycle = true }
  | Instr (value, ()) ->
      require (state.cycle && not state.active) "missing instruction cycle";
      (match state.remaining with
       | [] -> failwith "ITL executes beyond the prepared Node"
       | instruction :: remaining ->
           check_opcode state.scope segments encoded instruction value;
           { state with remaining; cycle = false; active = true; outcome = None })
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
      require (state.active && state.input_bytes = []) "missing active instruction or unfinished read";
      check detail;
      { state with active = false; outcome = Some code }
  | WriteReg (name, Nil, value, ()) ->
      require state.active ("register write outside an instruction: " ^ name);
      check value;
      { state with regs = Registers.add name value state.regs }
  | AbstractPrimop ("sailspan_input_byte", value, ListArgs [addr], ()) ->
      require state.active "memory observation outside an instruction";
      check addr;
      let id = symbol value in
      require (fst (find id state.scope) = Some (Ty_BitVec 8))
        "invalid entry memory byte";
      { state with input_bytes = id :: state.input_bytes }
  | ReadMem (value, request, addr, bytes, None, ()) ->
      List.iter check [value; request; addr];
      require (state.active && bytes > 0 && bytes = List.length state.input_bytes) "read lacks input byte observations";
      let lanes = Option.value ~default:Symbols.empty (Ids.find_opt (symbol value) state.read_lanes) in
      require (lanes = Symbols.of_list (List.init bytes Fun.id)) "read lacks lane constraints";
      { state with input_bytes = []; read_lanes = Ids.empty }
  | WriteMem (ok, request, addr, value, bytes, None, ()) ->
      List.iter check [ok; request; addr; value];
      require (state.active && bytes > 0 && fst (find (symbol ok) state.scope) = Some Ty_Bool)
        "write lacks an active instruction or a Boolean success flag";
      state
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
  let initial = { scope = Ids.empty; regs = Registers.empty; remaining = instructions;
    cycle = false; active = false; outcome = None; input_bytes = []; read_lanes = Ids.empty } in
  let rec leaves state (TreeTrace (events, fork)) =
    let state = List.fold_left (step segments encoded) state events in
    match fork with
    | End ->
        require (not state.active && not state.cycle && state.outcome <> None)
          "incomplete instruction at end of trace";
        let retired = state.outcome = Some "Retire_Success" in
        require (not retired || state.remaining = []) "retired trace omits prepared instructions";
        [retired]
    | Cases (_, children) ->
        require (List.length children >= 2) "incomplete fork";
        List.concat_map (fun (TreeTrace (prefix, _) as child) ->
          require (List.exists (function Smt (Assert _, _) -> true | _ -> false) prefix)
            "fork branch lacks a constraint";
          leaves state child) children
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
