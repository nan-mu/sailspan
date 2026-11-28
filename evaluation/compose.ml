open Isla_lang.AST

module Ids = Map.Make (Int)
module Registers = Map.Make (String)

type sort = Bits of int | Bool | Endian
type term = { code : string; sort : sort }
type location = { instruction_id : int; event : int }

type register = {
  value : term;
  version : int;
  writer : location option;
}

type path = {
  regs : register Registers.t;
  memory : string;
  memory_version : int;
  statements : string list;
  conditions : string list;
  bindings : Yojson.Basic.t list;
  effects : Yojson.Basic.t list;
  operands : Yojson.Basic.t list;
  halt : (location * string * string) option;
}

type step = {
  path : path;
  symbols : term Ids.t;
  segments : (string * int) Ids.t;
  outcome : (location * string * string) option;
}

let require condition message = if not condition then failwith message
let bits count code = { code; sort = Bits count }
let bool code = { code; sort = Bool }
let json_int n = `Int n
let json_string s = `String s
let json_list xs = `List xs
let json_option f = function Some value -> f value | None -> `Null

let smt_sort = function
  | Bits count -> Printf.sprintf "(_ BitVec %d)" count
  | Bool -> "Bool"
  | Endian -> "Endian"

let width term =
  match term.sort with
  | Bits count -> count
  | _ -> failwith ("Expected bitvector for " ^ term.code)

let eq left right =
  require (left.sort = right.sort)
    (Printf.sprintf "Incompatible sorts: %s and %s" left.code right.code);
  Printf.sprintf "(= %s %s)" left.code right.code

let require_width count term =
  require (term.sort = Bits count)
    (Printf.sprintf "Expected BV%d for %s" count term.code)

let app operation terms = "(" ^ operation ^ " " ^ String.concat " " terms ^ ")"
let declare name sort = Printf.sprintf "(declare-const %s %s)" name sort
let define name sort code = Printf.sprintf "(define-fun %s () %s %s)" name sort code
let bv_literal count n = Printf.sprintf "(_ bv%d %d)" n count
let memory_sort = "(Array (_ BitVec 64) (_ BitVec 8))"

let initial node =
  let scoped name = node ^ "_" ^ name in
  let gprs = List.init 11 (fun n -> (Printf.sprintf "r%d" n, 64)) in
  let regs = List.map (fun (name, size) -> (name, bits size (scoped (name ^ "_in"))))
    (gprs @ [("PC", 128)]) @ [
    ("host_endian", { code = scoped "endian_in"; sort = Endian });
    ("__monomorphize_reads", bool (scoped "monomorphize_reads"));
    ("__monomorphize_writes", bool (scoped "monomorphize_writes"));
  ] in
  let memory = scoped "memory_in" in
  let statements = declare memory memory_sort ::
    List.map (fun (_, t) -> declare t.code (smt_sort t.sort)) regs in
  {
    regs = Registers.of_seq (List.to_seq (List.map (fun (name, value) ->
      (name, { value; version = 0; writer = None })) regs));
    memory; memory_version = 0; statements = List.rev statements;
    conditions = []; bindings = []; effects = []; operands = []; halt = None;
  }

let symbolic symbols id =
  match Ids.find_opt id symbols with
  | Some value -> value
  | None -> failwith (Printf.sprintf "Undeclared local v%d" id)

let literal value =
  let digit_width = if value.[1] = 'x' then 4 else 1 in
  let count = digit_width * (String.length value - 2) in
  require (count > 0) "Empty bitvector";
  bits count value

let base symbols = function
  | Val_Symbolic id -> symbolic symbols id
  | Val_Bits value -> literal value
  | Val_Bool value -> bool (string_of_bool value)
  | Val_Enum ("HostLittleEndian" | "HostBigEndian" as name) -> { code = name; sort = Endian }
  | Val_Enum name -> failwith ("Unsupported symbolic enum " ^ name)

let register_value symbols = function
  | RegVal_Base value -> base symbols value
  | _ -> failwith "Unsupported non-scalar register or memory value"

let same_sort values =
  match values with
  | first :: _ when List.for_all (fun t -> t.sort = first.sort) values -> first.sort
  | _ -> failwith "Incompatible operands"

let unary op value =
  match op with
  | (ZeroExtend count | SignExtend count) ->
      let operator = match op with ZeroExtend _ -> "zero_extend" | _ -> "sign_extend" in
      require (count >= 0) "Negative extension width";
      bits (width value + count) (app (Printf.sprintf "(_ %s %d)" operator count) [value.code])
  | Extract (hi, lo) ->
      require (0 <= lo && lo <= hi && hi < width value) "Invalid extraction bounds";
      bits (hi - lo + 1) (app (Printf.sprintf "(_ extract %d %d)" hi lo) [value.code])
  | Not ->
      require (value.sort = Bool) "Expected Boolean negation";
      bool (app "not" [value.code])
  | _ -> failwith "Unsupported ITL unary operator"

let aggregate op values =
  let codes = List.map (fun v -> v.code) values in
  match op with
  | Concat ->
      let count = List.fold_left (fun total value -> total + width value) 0 values in
      require (List.length values >= 2) "Invalid concatenation";
      bits count (app "concat" codes)
  | Bvmanyarith Bvadd ->
      (match same_sort values with
       | Bits count when List.length values >= 2 -> bits count (app "bvadd" codes)
       | _ -> failwith "Invalid bitvector addition")
  | And | Or ->
      require (same_sort values = Bool) "Expected Boolean operands";
      bool (app (if op = And then "and" else "or") codes)
  | _ -> failwith "Unsupported ITL n-ary operator"

let rec expression symbols = function
  | Val (value, _) -> base symbols value
  | Unop (op, argument, _) -> unary op (expression symbols argument)
  | Manyop (op, arguments, _) -> aggregate op (List.map (expression symbols) arguments)
  | Binop (Eq, lhs, rhs, _) -> bool (eq (expression symbols lhs) (expression symbols rhs))
  | _ -> failwith "Unsupported ITL expression"

let render printer value =
  let buffer = Buffer.create 128 in
  PPrint.ToBuffer.pretty 0.9 400 buffer (printer value);
  Buffer.contents buffer

let json_location loc =
  `Assoc [("instruction_id", json_int loc.instruction_id); ("event", json_int loc.event)]

let register path name accessor =
  (match accessor with
   | Nil -> ()
   | _ -> failwith ("Unsupported register accessor for " ^ name));
  match Registers.find_opt name path.regs with
  | Some entry -> entry
  | None -> failwith ("Unknown architectural state location " ^ name)

let record_register loc kind name ~entry ~next value path =
  let evidence = `Assoc [
    ("at", json_location loc);
    ("kind", json_string kind);
    ("register", json_string name);
    ("accessors", `List []);
    ("prior_write", json_option json_location entry.writer);
    ("prior_version", json_int entry.version);
    ("version", json_int next.version);
    ("prior_value", json_string entry.value.code);
    ("value", json_string value.code);
    ("sort", json_string (smt_sort value.sort));
  ] in
  { path with bindings = evidence :: path.bindings }

let condition formula path =
  { path with conditions = formula :: path.conditions;
              statements = app "assert" [formula] :: path.statements }

let byte_address address offset =
  if offset = 0 then address.code
  else app "bvadd" [address.code; bv_literal 64 offset]

let load_bytes memory address count =
  let bytes = List.init count (fun offset -> app "select" [memory; byte_address address offset]) in
  match List.rev bytes with
  | [single] -> bits 8 single
  | little_endian -> bits (count * 8) (app "concat" little_endian)

let store_bytes memory address data count =
  List.init count Fun.id |> List.fold_left (fun prior offset ->
    let start = offset * 8 in
    let byte = app (Printf.sprintf "(_ extract %d %d)" (start + 7) start) [data.code] in
    app "store" [prior; byte_address address offset; byte]) memory

let record_memory loc kind access address value count success before after path =
  let evidence = `Assoc [
    ("at", json_location loc); ("kind", json_string kind);
    ("address", json_string address.code); ("value", json_string value.code);
    ("width_bytes", json_int count); ("access", json_string (render Isla_lang.PP.pp_valu access));
    ("success", json_option (fun t -> json_string t.code) success);
    ("before", json_string before); ("after", json_string after);
  ] in
  { path with effects = evidence :: path.effects }

let require_plain_access = function
  | RegVal_Struct request ->
      (match List.assoc_opt "access_kind" request with
       | Some (RegVal_Constructor ("AK_explicit", RegVal_Struct fields)) ->
           require
             (List.assoc_opt "variety" fields = Some (RegVal_Base (Val_Enum "AV_plain")) &&
              List.assoc_opt "strength" fields = Some (RegVal_Base (Val_Enum "AS_normal")))
             "Only ordinary memory accesses have a local byte-array interpretation"
       | _ -> failwith "Unsupported memory access kind")
  | _ -> failwith "Unsupported memory request"

let declare_symbol prefix loc step id sort =
  let local = Printf.sprintf "%s_v%d" prefix id in
  let name, operands = match Ids.find_opt id step.segments with
    | None -> (local, step.path.operands)
    | Some (label, count) ->
        require (sort = Bits count) "Operand width differs from its Isla segment";
        let name = prefix ^ "_" ^ label in
        let evidence = `Assoc [
          ("at", json_location loc); ("name", json_string label);
          ("local_symbol", json_int id); ("symbol", json_string name); ("width", json_int count)
        ] in
        (name, evidence :: step.path.operands)
  in
  let term = { code = name; sort } in
  { step with symbols = Ids.add id term step.symbols;
    path = { step.path with operands; statements = declare name (smt_sort sort) :: step.path.statements } }

let execute_event prefix loc step event =
  let path = step.path in
  let value = register_value step.symbols in
  match event with
  | Smt (DeclareConst (id, ty), _) ->
      require (not (Ids.mem id step.symbols)) "Duplicate local declaration";
      let sort = match ty with
        | Ty_BitVec count when count > 0 -> Bits count
        | Ty_Bool -> Bool
        | _ -> failwith "Unsupported declaration sort"
      in
      declare_symbol prefix loc step id sort
  | Smt (DefineConst (id, expr), _) ->
      require (not (Ids.mem id step.symbols)) "Duplicate local definition";
      let body = expression step.symbols expr in
      let name = Printf.sprintf "%s_v%d" prefix id in
      let statement = define name (smt_sort body.sort) body.code in
      { step with symbols = Ids.add id { body with code = name } step.symbols;
                  path = { path with statements = statement :: path.statements } }
  | Smt (Assert expr, _) ->
      let term = expression step.symbols expr in
      require (term.sort = Bool) "Expected a Boolean path constraint";
      { step with path = condition term.code path }
  | Smt (DefineEnum _, _) | Branch _ -> step
  | (AssumeReg (name, accessor, raw, _) | ReadReg (name, accessor, raw, _)) ->
      let entry = register path name accessor in
      let term = value raw in
      let kind = match event with AssumeReg _ -> "assume" | _ -> "read" in
      let path = condition (eq term entry.value) path in
      { step with path = record_register loc kind name ~entry ~next:entry term path }
  | WriteReg ("sailspan_outcome", Nil, RegVal_Constructor (outcome, payload), _) ->
      require (step.outcome = None) "Multiple outcomes in one trace path";
      { step with outcome = Some (loc, outcome, render Isla_lang.PP.pp_valu payload) }
  | WriteReg (name, accessor, raw, _) ->
      let entry = register path name accessor in
      let term = value raw in
      require (term.sort = entry.value.sort) ("Write sort differs for " ^ name);
      let next = { value = term; version = entry.version + 1; writer = Some loc } in
      let path = { path with regs = Registers.add name next path.regs } in
      { step with path = record_register loc "write" name ~entry ~next term path }
  | ReadMem (raw, access, addr, count, None, _) ->
      require_plain_access access;
      let address = value addr and data = value raw in
      require_width 64 address;
      require (count > 0 && count <= 8) "Unsupported memory read width";
      require_width (8 * count) data;
      let path = condition (eq data (load_bytes path.memory address count)) path in
      { step with path = record_memory loc "read" access address data count None path.memory path.memory path }
  | WriteMem (res, access, addr, raw, count, None, _) ->
      require_plain_access access;
      let address = value addr and data = value raw and success = value res in
      require_width 64 address;
      require (count > 0 && count <= 8) "Unsupported memory write width";
      require_width (8 * count) data;
      require (success.sort = Bool) "Expected a Boolean memory write result";
      let version = path.memory_version + 1 in
      let name = Printf.sprintf "memory_%d" version in
      let store = store_bytes path.memory address data count in
      let statement = define name memory_sort (app "ite" [success.code; store; path.memory]) in
      let previous = path.memory in
      let path = { path with memory = name; memory_version = version; statements = statement :: path.statements } in
      { step with path = record_memory loc "write" access address data count (Some success) previous name path }
  | _ -> failwith ("Unhandled ITL event: " ^ render Isla_lang.PP.pp_event event)

let parse file =
  let input = open_in file in
  Fun.protect ~finally:(fun () -> close_in input) (fun () ->
    let lexbuf = Lexing.from_channel input in
    Lexing.set_filename lexbuf file;
    match Isla_lang.Parser.whole_tree_start Isla_lang.Lexer.token lexbuf with
    | BareTree tree -> (Ids.empty, tree)
    | TreeWithSegments (Segments segments, tree) ->
        let map = List.fold_left (fun params (Segment (label, size, id)) ->
          require (not (Ids.mem id params)) "Duplicate Isla segment symbol";
          Ids.add id (label, size) params) Ids.empty segments in
        (map, tree))

let trace_step node instruction_id file current =
  let segments, tree = parse file in
  let prefix = Printf.sprintf "%s_i%d" node instruction_id in
  let rec visit start step (TreeTrace (events, children)) =
    let step, next = List.fold_left (fun (frame, number) event ->
      let loc = { instruction_id; event = number } in
      try (execute_event prefix loc frame event, number + 1)
      with Failure message ->
        failwith (Printf.sprintf "%s Instruction ID %d event %d: %s" node instruction_id number message))
      (step, start) events in
    match children with
    | End ->
        (match step.outcome with
         | Some (_, "Retire_Success", _) -> [step.path]
         | Some halt -> [{ step.path with halt = Some halt }]
         | None -> failwith (file ^ ": no execution outcome"))
    | Cases (_, children) ->
        require (children <> []) (file ^ ": empty fork");
        List.concat_map (visit next step) children
  in
  visit 1 { path = current; symbols = Ids.empty; segments; outcome = None } tree

let export_relation filename path =
  let channel = open_out filename in
  Fun.protect ~finally:(fun () -> close_out channel) (fun () ->
    output_string channel "(declare-datatype Endian ((HostLittleEndian) (HostBigEndian)))\n";
    List.iter (fun statement -> output_string channel (statement ^ "\n")) (List.rev path.statements);
    Registers.iter (fun name reg ->
      let v = reg.value in
      output_string channel (define (name ^ "_out") (smt_sort v.sort) v.code ^ "\n")) path.regs;
    output_string channel (define "memory_out" memory_sort path.memory ^ "\n"))

let json_registers registers =
  Registers.bindings registers |> List.map (fun (name, reg) -> `Assoc [
    ("register", json_string name);
    ("value", json_string reg.value.code);
    ("version", json_int reg.version);
    ("sort", json_string (smt_sort reg.value.sort));
  ]) |> json_list

let write_summary output node input =
  let open Yojson.Basic.Util in
  let entry = initial node in
  let instructions = Yojson.Basic.from_file input |> to_list in
  let paths = List.fold_left (fun paths instruction ->
    let id = instruction |> member "id" |> to_int in
    let file = instruction |> member "trace" |> to_string in
    List.concat_map (fun path ->
      if path.halt = None then trace_step node id file path else [path]) paths)
    [entry] instructions in
  require (List.exists (fun p -> p.halt = None) paths) (node ^ ": no retired path");
  let details = List.mapi (fun index path ->
    let relation = Printf.sprintf "relation-%d.smt2" index in
    export_relation (Filename.concat output relation) path;
    let outcome = match path.halt with
      | None -> `Assoc [("kind", json_string "retired")]
      | Some (loc, code, payload) -> `Assoc [
          ("kind", json_string "halted"); ("at", json_location loc);
          ("code", json_string code); ("detail", json_string payload);
        ]
    in
    `Assoc [
      ("outcome", outcome);
      ("relation", json_string relation);
      ("inputs", json_registers entry.regs);
      ("outputs", json_registers path.regs);
      ("conditions", json_list (List.rev_map json_string path.conditions));
      ("bindings", json_list (List.rev path.bindings));
      ("memory_effects", json_list (List.rev path.effects));
      ("operand_symbols", json_list (List.rev path.operands));
      ("memory_input", json_string entry.memory);
      ("memory_output", json_string path.memory);
    ]) paths in
  Yojson.Basic.to_file (Filename.concat output "paths.json") (`List details)

let () =
  match Array.to_list Sys.argv with
  | [_; node; input; output] ->
      (try write_summary output node input
       with error -> prerr_endline (Printexc.to_string error); exit 1)
  | _ -> prerr_endline "usage: compose <node-id> <instruction-trace-index.json> <output-directory>"; exit 2
