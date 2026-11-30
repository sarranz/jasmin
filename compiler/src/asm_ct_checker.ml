open Arch_decl

module LM = Map.Make (struct
  type t = Label.label
  let compare = Stdlib.compare
end)

module Level = struct
  type t = Public | Poly of Prog.Sv.t | Secret

  let join (a : t) (b : t) : t =
    match (a, b) with
    | Secret, _ | _, Secret -> Secret
    | Public, l | l, Public -> l
    | Poly s1, Poly s2 -> Poly (Prog.Sv.union s1 s2)

  let join_list : t list -> t = List.fold_left join Public

  let le (a : t) (b : t) : bool =
    match (a, b) with
    | Public, _ | _, Secret -> true
    | Poly s1, Poly s2 -> Prog.Sv.subset s1 s2
    | _ -> false

  let norm (public : Prog.Sv.t) (level : t) : t =
    match level with
    | Poly s ->
        let free = Prog.Sv.diff s public in
        if Prog.Sv.is_empty free then Public else Poly free
    | Public | Secret -> level

  let fresh (name : string) : t =
    Poly (Prog.Sv.singleton (Prog.V.mk name Const (Bty Int) Location._dummy []))

  let compare (a : t) (b : t) : int =
    match (a, b) with
    | Poly s1, Poly s2 -> Prog.Sv.compare s1 s2
    | Public, Public | Secret, Secret -> 0
    | Public, _ | Poly _, Secret -> -1
    | _, Public | Secret, Poly _ -> 1

  let subst (inst : t Prog.Mv.t) (level : t) : t =
    match level with
    | Public | Secret -> level
    | Poly type_variables ->
        join_list
          (List.map
            (fun type_variable ->
              Option.value ~default:Secret
                (Prog.Mv.find_opt type_variable inst))
            (Prog.Sv.elements type_variables))
end

module LevelMap = Map.Make (Level)

exception CtTypeError of (Format.formatter -> unit)

let error fmt =
  Format.kdprintf (fun msg -> raise (CtTypeError msg)) fmt

module Cell = struct
  (* The bytes [start, limit) of a location: a register or a flag, as the
     variable the architecture gives it, or a memory slot. *)
  type block = {
    location : Prog.var;
    start : Z.t;
    limit : Z.t;
    full : bool; (* the block covers its whole location *)
  }

  type memory =
    | Slot of block
    (* Memory accesses that carry no array annotation: we dont know which
       region is accessed, but we interpret it as disjoint from every other
       region. *)
    | Unknown
    (* Global data: we assume globals are read-only and public. A callee
       region instantiated with a global is bound to it. *)
    | Global

  type t = Register of block | Memory of memory

  let of_register (block : block) : t = Register block
  let of_slot (block : block) : t = Memory (Slot block)

  let compare_block (first : block) (second : block) : int =
    let c = Prog.V.compare first.location second.location in
    if c <> 0 then c
    else
      let c = Z.compare first.start second.start in
      if c <> 0 then c else Z.compare first.limit second.limit

  let compare (first : t) (second : t) : int =
    match (first, second) with
    | Register a, Register b | Memory (Slot a), Memory (Slot b) ->
        compare_block a b
    | Register _, Memory _ -> -1
    | Memory _, Register _ -> 1
    | Memory (Slot _), Memory (Unknown | Global) -> -1
    | Memory (Unknown | Global), Memory (Slot _) -> 1
    | Memory Unknown, Memory Unknown | Memory Global, Memory Global -> 0
    | Memory Unknown, Memory Global -> -1
    | Memory Global, Memory Unknown -> 1

  let equal (first : t) (second : t) : bool = compare first second = 0

  let block_name (location : string) (block : block) : string =
    if block.full then location
    else
      Printf.sprintf "%s[%s..%s)" location (Z.to_string block.start)
        (Z.to_string block.limit)

  let name : t -> string = function
    | Register block -> block_name block.location.CoreIdent.v_name block
    | Memory (Slot block) ->
        block_name (IInfo.slot_name (Conv.cvar_of_var block.location)) block
    | Memory Unknown -> "%unknown_mem"
    | Memory Global -> "%global"

  let by_name (cells : t list) : t list =
    cells
    |> List.map (fun cell -> (name cell, cell))
    |> List.sort (fun (first, _) (second, _) -> String.compare first second)
    |> List.map snd
end

module CS = Set.Make (Cell)
module CM = Map.Make (Cell)

module Env = struct
  type t = Level.t CM.t

  let empty : t = CM.empty

  let get (env : t) (cell : Cell.t) : Level.t =
    match CM.find_opt cell env with
    | Some level -> level
    | None -> error "unknown slot: %s" (Cell.name cell)

  let set (env : t) (cell : Cell.t) (level : Level.t) : t =
    CM.add cell level env

  (* A weak update: the cell may keep what it held. *)
  let weaken (env : t) (cell : Cell.t) (level : Level.t) : t =
    set env cell (Level.join (get env cell) level)

  let keys (env : t) : Cell.t list = List.map fst (CM.bindings env)

  let map (f : Level.t -> Level.t) (env : t) : t = CM.map f env

  let join (first : t) (second : t) : t =
    CM.union (fun _ first second -> Some (Level.join first second)) first second

  let le (first : t) (second : t) : bool =
    CM.for_all
      (fun cell level ->
        Level.le level
          (Option.value ~default:Level.Public (CM.find_opt cell second)))
      first
end

module PublicVars = struct
  type t = Prog.Sv.t ref

  let create () : t = ref Prog.Sv.empty

  let use (public_vars : t) (env : Env.t) (cell : Cell.t) : unit =
    match Env.get env cell with
    | Level.Public -> ()
    | Level.Secret -> error "leak: secret value in %s leaked" (Cell.name cell)
    | Level.Poly variables ->
        public_vars := Prog.Sv.union variables !public_vars

  let apply (public_vars : t) (env : Env.t) : Env.t =
    Env.map (Level.norm !public_vars) env
end

module Region = struct
  type t = {
    mem_slot : Prog.var;
    offset : Z.t;
    size : Z.t;
    global : bool; (* [mem_slot] is a global variable, see [Cell.Global] *)
  }

  let limit (region : t) : Z.t = Z.add region.offset region.size

  let is_global (region : t) : bool = region.global

  (* TODO: only needed while annotations are strings. *)
  let parse_array_index (name : string) : (string * Z.t) option =
    let name_length = String.length name in
    if name_length = 0 || name.[name_length - 1] <> ']' then None
    else
      match String.rindex_opt name '[' with
      | None -> None
      | Some bracket_idx -> (
          let digits =
            String.sub name (bracket_idx + 1) (name_length - bracket_idx - 2)
          in
          match Z.of_string digits with
          | index -> Some (String.sub name 0 bracket_idx, index)
          | exception _ -> None)

  (* TODO: only needed while annotations are strings. *)
  let slot_var (slot : string) : Var0.Var.var =
    match IInfo.slot_var slot with
    | Some x -> x
    | None -> error "no variable for slot %s" slot

  let of_annot (annot_region : Annotations.region) : t =
    let name = annot_region.Annotations.r_name in
    let size = annot_region.Annotations.r_size in
    let region slot offset =
      { mem_slot = Conv.var_of_cvar (slot_var slot);
        offset;
        size;
        global = false }
    in
    match parse_array_index name with
    | None -> region name Z.zero
    | Some (slot, element_index) -> region slot (Z.mul element_index size)

  let translation (callee : t) (caller : t) : (t -> t) option =
    if Z.equal caller.size callee.size then
      Some (fun callee_subreg ->
        { caller with
          offset =
            Z.add caller.offset (Z.sub callee_subreg.offset callee.offset);
          size = callee_subreg.size })
    else None
end

module Annots = struct
  type t =
    | Access of Region.t list
    | Call of {
        callee : CoreIdent.funname;
        inst : (Region.t * Region.t list) list;
      }

  let access_region ~(globals : Prog.Sv.t) annot : Region.t =
    let region = Region.of_annot annot in
    let global = Prog.Sv.mem region.mem_slot globals in
    { region with global }

  let of_instr ~globals instr : t =
    match instr.asmi_i with
    | CALL (fn, _) ->
        let inst =
          Option.value ~default:[]
            (Annot.has_instantiation_annot (snd instr.asmi_ii))
          |> List.map (fun (annot_callee, annot_callers) ->
                 (Region.of_annot annot_callee,
                  List.map (access_region ~globals) annot_callers))
        in
        Call { callee = fn; inst }
    | _ ->
        Access
          (Option.value ~default:[] (Annot.has_array_annot (snd instr.asmi_ii))
           |> List.map (access_region ~globals))

  let of_body ~globals body : t array = Array.map (of_instr ~globals) body

  (* TODO: only needed while annotations are strings. *)
  let slot_info (region : Annotations.region) : Iinfo_types.ii_slot_info =
    let size = Conv.cz_of_z region.r_size in
    match Region.parse_array_index region.r_name with
    | None -> SIregion (Region.slot_var region.r_name, size)
    | Some (slot, index) ->
        SIelem (Region.slot_var slot, Conv.cz_of_z index, size)

  (* The annotations as stack allocation gave them, for the Rocq checker
     (proofs/ct/types.v).
     TODO: only needed while Rocq cannot read the annotations. *)
  let instr_annot instr : Types.instr_annot option =
    let annot = snd instr.asmi_ii in
    match Annot.has_instantiation_annot annot with
    | Some instantiation ->
        Some
          (Types.AnnotInstantiation
             (List.map
                (fun (callee, callers) ->
                  { Iinfo_types.inst_caller = List.map slot_info callers;
                    inst_callee = slot_info callee })
                instantiation))
    | None ->
        Option.map
          (fun slots -> Types.AnnotAccess (List.map slot_info slots))
          (Annot.has_array_annot annot)

  (* TODO: only needed while Rocq cannot read the annotations. *)
  let fun_annot f_def : Types.fun_annot =
    { Types.fa_frame =
        Annotations.get_stack_frame_annot (FInfo.user_annot f_def.asm_fd_info)
        |> Option.value ~default:[]
        |> List.map (fun (slot, (offset, size)) ->
               ( Region.slot_var slot,
                 (Conv.cz_of_z offset, Conv.cz_of_z size) ));
      fa_instrs = List.map instr_annot f_def.asm_fd_body }
end

module Partition = struct
  let block_size (block : Cell.block) : Z.t = Z.sub block.limit block.start

  let blocks_size (blocks : Cell.block list) : Z.t =
    List.fold_left (fun acc block -> Z.add acc (block_size block)) Z.zero blocks

  let blocks_of_offsets (location : Prog.var) (offsets : Z.t list) :
      Cell.block list =
    (* [offsets] must be sorted and contain the boundaries of the blocks. *)

    let rec consecutive_pairs = function
      | x :: (y :: _ as rest) -> (x, y) :: consecutive_pairs rest
      | _ -> []
    in
    match consecutive_pairs offsets with
    | [ (start, limit) ] -> [ { Cell.location; start; limit; full = true } ]
    | ranges ->
        List.map
          (fun (start, limit) -> { Cell.location; start; limit; full = false })
          ranges

  let block_overlaps ~(start : Z.t) ~(limit : Z.t) (block : Cell.block) : bool =
    Z.lt block.start limit && Z.lt start block.limit

  let block_within ~(start : Z.t) ~(limit : Z.t) (block : Cell.block) : bool =
    Z.leq start block.start && Z.leq block.limit limit

  module OffsetSet = Set.Make (Z)

  (* The offsets at which each location is cut: the bounds of the ranges of
     it that are accessed. *)
  type boundaries = OffsetSet.t Prog.Mv.t

  let cut (boundaries : boundaries) ~(location : Prog.var) ~(start : Z.t)
      ~(limit : Z.t) : boundaries =
    Prog.Mv.modify_opt location
      (fun offsets ->
        let offsets = Option.value ~default:OffsetSet.empty offsets in
        Some (OffsetSet.add start (OffsetSet.add limit offsets)))
      boundaries

  type t = Cell.block list Prog.Mv.t

  let of_boundaries (boundaries : boundaries) : t =
    Prog.Mv.mapi
      (fun location offsets ->
        blocks_of_offsets location (OffsetSet.elements offsets))
      boundaries
end

module MemLayout = struct
  type t = Partition.t

  let overlapping_blocks (layout : t) (region : Region.t) :
      Cell.block list =
    match Prog.Mv.find_opt region.mem_slot layout with
    | None -> []
    | Some blocks ->
        List.filter
          (Partition.block_overlaps ~start:region.offset
             ~limit:(Region.limit region))
          blocks

  let blocks_of_regions (layout : t) (regions : Region.t list) :
      Cell.block list =
    match regions with
    | [] -> []
    | _ ->
        let seen = ref CS.empty in
        let is_new (block : Cell.block) =
          let cell = Cell.of_slot block in
          if CS.mem cell !seen then false
          else begin
            seen := CS.add cell !seen; true
          end
        in
        regions
        |> List.concat_map (overlapping_blocks layout)
        |> List.filter is_new

  let slots (layout : t) : Cell.t list =
    layout
    |> Prog.Mv.bindings
    |> List.concat_map (fun (_, blocks) -> List.map Cell.of_slot blocks)
    |> Cell.by_name

  let stack_frame_cells (layout : t) f_def : CS.t =
    let blocks slot =
      Option.bind (IInfo.slot_var slot) (fun x ->
          Prog.Mv.find_opt (Conv.var_of_cvar x) layout)
      |> Option.value ~default:[]
    in
    match
      Annotations.get_stack_frame_annot (FInfo.user_annot f_def.asm_fd_info)
    with
    | None -> CS.empty
    | Some stack_frame ->
        List.concat_map
          (fun (mem_slot, _) -> List.map Cell.of_slot (blocks mem_slot))
          stack_frame
        |> CS.of_list

  type translated_block = {
    callee_block : Cell.block;
    caller_region : Region.t;
  }

  let translate_blocks (callee_layout : t) (callee_reg : Region.t)
      (caller_reg : Region.t) : translated_block list option =
    match Region.translation callee_reg caller_reg with
    | None -> None
    | Some translate ->
        let subregion (block : Cell.block) : Region.t =
          { callee_reg with
            offset = block.start;
            size = Partition.block_size block }
        in
        Some
          (List.map
             (fun block ->
               { callee_block = block;
                 caller_region = translate (subregion block) })
             (overlapping_blocks callee_layout callee_reg))

  let of_annots layout_of_callee annots : t =
    let cut_regions boundaries regions =
      List.fold_left
        (fun boundaries (region : Region.t) ->
          Partition.cut boundaries ~location:region.mem_slot
            ~start:region.offset ~limit:(Region.limit region))
        boundaries
        (List.filter (fun r -> not (Region.is_global r)) regions)
    in
    let cut_inst_entry callee_layout boundaries (callee_reg, caller_regs) =
      let boundaries = cut_regions boundaries caller_regs in
      match callee_layout, caller_regs with
      | Some callee_layout, [ caller_reg ] ->
          translate_blocks callee_layout callee_reg caller_reg
          |> Option.value ~default:[]
          |> List.map (fun (b : translated_block) -> b.caller_region)
          |> cut_regions boundaries
      | _ -> boundaries
    in
    let cut_annot boundaries = function
      | Annots.Access regions -> cut_regions boundaries regions
      | Annots.Call { callee; inst } ->
          List.fold_left (cut_inst_entry (layout_of_callee callee)) boundaries inst
    in
    let collect_boundaries = Array.fold_left cut_annot Prog.Mv.empty in
    annots |> collect_boundaries |> Partition.of_boundaries

  (* The caller cell that a callee block represents.
   [covers] is true when the caller cell is covered exactly. *)
  type caller_cell = { cell : Cell.t; covers : bool }

  type instantiation = caller_cell list CM.t

  let caller_cells covers (blocks : Cell.block list) : caller_cell list =
    List.map (fun block -> { cell = Cell.of_slot block; covers }) blocks

  let instantiate_entry caller_layout callee_layout
      (callee_region, caller_regions) : (Cell.t * caller_cell list) list =
    let translated_bindings translated =
      List.map
        (fun { callee_block; caller_region } ->
          ( Cell.of_slot callee_block,
            caller_cells true
              (overlapping_blocks caller_layout caller_region) ))
        translated
    in
    let cover_bindings () =
      let caller_blocks = blocks_of_regions caller_layout caller_regions in
      let caller_bytes = Partition.blocks_size caller_blocks in
      List.map
        (fun callee_block ->
          ( Cell.of_slot callee_block,
            caller_cells
              (Z.equal caller_bytes (Partition.block_size callee_block))
              caller_blocks ))
        (overlapping_blocks callee_layout callee_region)
    in
    (* A global is never written, so no callee block covers it. *)
    let global_bindings () =
      List.map
        (fun callee_block ->
          ( Cell.of_slot callee_block,
            [ { cell = Cell.Memory Global; covers = false } ] ))
        (overlapping_blocks callee_layout callee_region)
    in
    if List.exists Region.is_global caller_regions then global_bindings ()
    else
    match caller_regions with
    | [ caller_region ] -> (
        match translate_blocks callee_layout callee_region caller_region with
        | Some translated -> translated_bindings translated
        | None -> cover_bindings ())
    | _ -> cover_bindings ()

  let instantiate caller_layout callee_layout entries : instantiation =
    let add inst (callee_cell, cells) =
      CM.update callee_cell
        (fun previous ->
          Some (List.rev_append cells (Option.value ~default:[] previous)))
        inst
    in
    List.concat_map (instantiate_entry caller_layout callee_layout) entries
    |> List.fold_left add CM.empty
end

type signature = {
  layout : MemLayout.t;
  pre : Env.t;
  post : Env.t option; (* [None] if no exit *)
}

module MemoryAccess = struct
  type caller_cell = MemLayout.caller_cell = { cell : Cell.t; covers : bool }

  type binding = { callee_cell : Cell.t; caller_cells : caller_cell list }

  type t = {
    ac_cells : Cell.t list; (* The slots the instruction reads or writes *)
    ac_bytes : Z.t; (* How many bytes the instruction reads or writes. *)
    ac_unannotated : bool; (* True if the instruction has no array annotation. *)
    ac_bindings : binding list; (* On a CALL; empty otherwise. *)
  }

  let cell_bindings callee_sig (inst : MemLayout.instantiation) :
      binding list =
    List.map
      (fun callee_cell ->
        let caller_cells =
          match callee_cell with
          | Cell.Memory (Slot _) ->
              Option.value ~default:[] (CM.find_opt callee_cell inst)
          | Cell.Register _ | Cell.Memory (Unknown | Global) ->
              [ { cell = callee_cell; covers = true } ]
        in
        { callee_cell; caller_cells })
      (* The leak reported for a call is the first one met: visit the cells
         in the order of their names, not in the order of the env. *)
      (Cell.by_name (Env.keys callee_sig.pre))

  let shared_cells (bindings : binding list) : CS.t =
    List.concat_map
      (fun b -> List.map (fun c -> c.cell) b.caller_cells)
      bindings
    |> List.fold_left
         (fun (seen, shared) cell ->
           if CS.mem cell seen then (seen, CS.add cell shared)
           else (CS.add cell seen, shared))
         (CS.empty, CS.empty)
    |> snd

  let weaken_shared (bindings : binding list) : binding list =
    let shared = shared_cells bindings in
    List.map
      (fun b ->
        { b with
          caller_cells =
            List.map
              (fun c ->
                { c with covers = c.covers && not (CS.mem c.cell shared) })
              b.caller_cells })
      bindings

  let resolve signatures layout : Annots.t -> t = function
    | Annots.Access regions ->
        let blocks = MemLayout.blocks_of_regions layout regions in
        let global = List.exists Region.is_global regions in
        { ac_cells =
            (if global then [ Cell.Memory Global ]
             else List.map Cell.of_slot blocks);
          ac_bytes = Partition.blocks_size blocks;
          ac_unannotated = regions = [];
          ac_bindings = [] }
    | Annots.Call { callee; inst } ->
        let bindings =
          match CoreIdent.Hf.find_opt signatures callee with
          | Some callee_sig ->
              MemLayout.instantiate layout callee_sig.layout inst
              |> cell_bindings callee_sig
              |> weaken_shared
          | None -> []
        in
        { ac_cells = []; ac_bytes = Z.zero; ac_unannotated = true;
          ac_bindings = bindings }

  let resolve_all signatures layout (annots : Annots.t array) : t array =
    Array.map (resolve signatures layout) annots
end

module Calls = struct
  let join_into map key level : Level.t Prog.Mv.t =
    Prog.Mv.modify_opt key
      (function None -> Some level | Some prev -> Some (Level.join level prev))
      map

  let cells_of (caller_cells : MemoryAccess.caller_cell list) : Cell.t list =
    List.map (fun (c : MemoryAccess.caller_cell) -> c.cell) caller_cells

  (* What the callee takes as public must be public in the caller. *)
  let use_public_cells public_vars caller callee
      (bindings : MemoryAccess.binding list) : unit =
    List.iter
      (fun ({ callee_cell; caller_cells } : MemoryAccess.binding) ->
        match Env.get callee.pre callee_cell with
        | Level.Public ->
            if caller_cells = [] then
              error
                "leak: caller has no instantiation for callee's public array %s"
                (Cell.name callee_cell);
            List.iter
              (PublicVars.use public_vars caller)
              (cells_of caller_cells)
        | Level.Secret | Level.Poly _ -> ())
      bindings

  (* The level each type variable of the callee stands for at this call. *)
  let type_substitution caller callee (bindings : MemoryAccess.binding list) :
      Level.t Prog.Mv.t =
    let infer substitution
        ({ callee_cell; caller_cells } : MemoryAccess.binding) =
      match Env.get callee.pre callee_cell with
      | Level.Public | Level.Secret -> substitution
      | Level.Poly variables ->
          let actual_level =
            if caller_cells = [] then Level.Secret
            else
              Level.join_list (List.map (Env.get caller) (cells_of caller_cells))
          in
          Prog.Sv.fold
            (fun variable acc -> join_into acc variable actual_level)
            variables substitution
    in
    List.fold_left infer Prog.Mv.empty bindings

  let apply_postconditions caller callee_post substitution
      (bindings : MemoryAccess.binding list) : Env.t =
    let apply env ({ callee_cell; caller_cells } : MemoryAccess.binding) :
        Env.t =
      let return_level =
        Level.subst substitution (Env.get callee_post callee_cell)
      in
      List.fold_left
        (fun env ({ cell; covers } : MemoryAccess.caller_cell) ->
          if covers then Env.set env cell return_level
          else Env.weaken env cell return_level)
        env caller_cells
    in
    List.fold_left apply caller bindings

  let call_env public_vars caller callee bindings : Env.t option =
    use_public_cells public_vars caller callee bindings;
    let substitution = type_substitution caller callee bindings in
    Option.map
      (fun callee_post ->
        apply_postconditions caller callee_post substitution bindings)
      callee.post

  (* The substitution of each reachable CALL of [body], by instruction. *)
  let type_substitutions signatures body (accesses : MemoryAccess.t array)
      (envs : Env.t option array) : Level.t Prog.Mv.t option array =
    Array.mapi
      (fun i instr ->
        match instr.asmi_i, envs.(i) with
        | CALL (fn, _), Some caller ->
            Option.map
              (fun callee ->
                type_substitution caller callee accesses.(i).ac_bindings)
              (CoreIdent.Hf.find_opt signatures fn)
        | _ -> None)
      body
end

module Dataflow = struct
  let label_map body : int LM.t =
    let m = ref LM.empty in
    Array.iteri
      (fun i instr ->
        match instr.asmi_i with
        | LABEL (_, lbl) -> m := LM.add lbl i !m
        | _ -> ())
      body;
    !m

  module IS = Set.Make (Stdlib.Int)

  let fixpoint ~step body pre : Env.t option array =
    let labels = label_map body in
    let exit = Array.length body in
    let envs : Env.t option array = Array.make (exit + 1) None in
    let work = ref IS.empty in

    let flow (instr_i, new_env) : unit =
      let update env =
        envs.(instr_i) <- Some env;
        if instr_i < exit then work := IS.add instr_i !work
      in
      match envs.(instr_i) with
      | None -> update new_env
      | Some old_env ->
          let joined = Env.join old_env new_env in
          if not (Env.le joined old_env) then update joined
    in

    flow (0, pre);
    while not (IS.is_empty !work) do
      let i = IS.min_elt !work in
      work := IS.remove i !work;
      match envs.(i) with
      | None -> ()
      | Some env ->
          let instr = body.(i) in
          let next =
            try step ~labels ~exit i env instr
            with CtTypeError msg ->
              error "%a:@ %t" Location.pp_iloc (fst instr.asmi_ii) msg
          in
          List.iter flow next
    done;
    envs
end

let collect_cells (arch_cells : Cell.t list) (layout : MemLayout.t) :
    Cell.t list =
  arch_cells @ MemLayout.slots layout

let callees f_def : CoreIdent.funname list =
  List.filter_map
    (fun instr -> match instr.asmi_i with CALL (fn, _) -> Some fn | _ -> None)
    f_def.asm_fd_body

(* Post-order DFS of the call graph, so that every callee
   is typed before its callers. *)
let callees_first funcs :
    (CoreIdent.funname * (_, _, _, _, _, _) Arch_decl.asm_fundef) list =
  let defs = CoreIdent.Hf.create 17 in
  List.iter (fun (f_name, f_def) -> CoreIdent.Hf.replace defs f_name f_def) funcs;
  let seen = CoreIdent.Hf.create 17 in
  let acc = ref [] in
  let rec visit (f_name, f_def) : unit =
    if not (CoreIdent.Hf.mem seen f_name) then begin
      CoreIdent.Hf.replace seen f_name ();
      List.iter
        (fun callee ->
          Option.iter
            (fun def -> visit (callee, def))
            (CoreIdent.Hf.find_opt defs callee))
        (callees f_def);
      acc := (f_name, f_def) :: !acc
    end
  in
  List.iter visit funcs;
  List.rev !acc


type signature_hashtbl = signature CoreIdent.Hf.t

type analysis = {
  signatures : signature_hashtbl;
  globals : Prog.Sv.t;
}

let create ~globals () : analysis =
  { signatures = CoreIdent.Hf.create 17; globals }

let callee_layout analysis fn : MemLayout.t option =
  Option.map (fun s -> s.layout) (CoreIdent.Hf.find_opt analysis.signatures fn)

let init_pre_env ~stack_frame_cells cells : Env.t =
  let env =
    List.fold_left
      (fun env cell ->
        Env.set env cell
          (if CS.mem cell stack_frame_cells then Level.Secret
           else Level.fresh (Cell.name cell)))
      Env.empty cells
  in
  let env = Env.set env (Cell.Memory Unknown) Level.Secret in
  Env.set env (Cell.Memory Global) Level.Public

let string_of_level : Level.t -> string = function
  | Level.Public -> "public"
  | Level.Secret -> "secret"
  | Level.Poly s ->
      let names =
        List.map (fun (v : Prog.var) -> v.v_name) (Prog.Sv.elements s)
      in
      "poly{" ^ String.concat "," (List.sort String.compare names) ^ "}"

let shown_cells (cells : Cell.t list) (s : signature) : Cell.t list * int =
  let uses = Prog.Hv.create 97 in
  let count : Level.t -> unit = function
    | Level.Poly vars ->
        Prog.Sv.iter
          (fun v ->
            Prog.Hv.replace uses v
              (1 + Option.value ~default:0 (Prog.Hv.find_opt uses v)))
          vars
    | Level.Public | Level.Secret -> ()
  in
  List.iter
    (fun cell ->
      count (Env.get s.pre cell);
      Option.iter (fun post -> count (Env.get post cell)) s.post)
    cells;
  let occurrences v = Option.value ~default:0 (Prog.Hv.find_opt uses v) in
  let shown cell =
    match
      (Env.get s.pre cell, Option.map (fun p -> Env.get p cell) s.post)
    with
    | Level.Poly pre, Some (Level.Poly post) when Prog.Sv.equal pre post ->
        Prog.Sv.exists (fun v -> occurrences v > 2) pre
    | Level.Poly pre, None -> Prog.Sv.exists (fun v -> occurrences v > 1) pre
    | _ -> true
  in
  let shown = List.filter shown cells in
  (shown, List.length cells - List.length shown)

let pp_cell ~cell_width ~pre_width s fmt cell : unit =
  let pad width text =
    text ^ String.make (max 0 (width - String.length text)) ' '
  in
  match s.post with
  | Some post ->
      Format.fprintf fmt "%s %s -> %s" (pad cell_width (Cell.name cell))
        (pad pre_width (string_of_level (Env.get s.pre cell)))
        (string_of_level (Env.get post cell))
  | None ->
      Format.fprintf fmt "%s %s" (pad cell_width (Cell.name cell))
        (string_of_level (Env.get s.pre cell))

let pp_signature arch_cells fmt ((name : string), (s : signature)) : unit =
  let cells, omitted =
    shown_cells (collect_cells arch_cells s.layout) s
  in
  let width f =
    List.fold_left (fun w x -> max w (String.length (f x))) 0 cells
  in
  let pp_cell =
    pp_cell
      ~cell_width:(width Cell.name)
      ~pre_width:
        (width (fun cell -> string_of_level (Env.get s.pre cell)))
      s
  in
  let pp_omitted fmt n =
    Format.fprintf fmt "(%d slot%s preserved, named nowhere else, omitted)" n
      (if n = 1 then "" else "s")
  in
  let header = if s.post = None then name ^ ": does not return" else name ^ ":" in
  match (cells, omitted) with
  | [], 0 -> Format.fprintf fmt "%s" header
  | [], n -> Format.fprintf fmt "@[<v2>%s@,%a@]" header pp_omitted n
  | cells, 0 ->
      Format.fprintf fmt "@[<v2>%s@,%a@]" header
        (Utils.pp_list "@," pp_cell) cells
  | cells, n ->
      Format.fprintf fmt "@[<v2>%s@,%a@,%a@]" header
        (Utils.pp_list "@," pp_cell) cells pp_omitted n

let pp_result arch_cells fmt (name, r) : unit =
  match r with
  | Some s -> pp_signature arch_cells fmt (name, s)
  | None -> Format.fprintf fmt "%s: rejected" name

let pp_signatures arch_cells fmt results : unit =
  Format.fprintf fmt "@[<v>==== asmCtChecker: signatures ====@,%a@,%s@]@."
    (Utils.pp_list "@," (pp_result arch_cells))
    results "==== end signatures ===="

module Asm_ct_checker
    (Arch : Arch_full.Arch)
    (Program : sig
       val prog :
         ( Arch.reg,
           Arch.regx,
           Arch.xreg,
           Arch.rflag,
           Arch.cond,
           Arch.asm_op )
         Arch_decl.asm_prog
     end) =
struct

  module Arch_utils = struct
    let arch = Arch.asm_e._asm
    let arch_decl = arch._arch_decl

    let instr_desc op : _ Arch_decl.instr_desc_t =
      arch._asm_op_decl.instr_desc_op op

    (* Whether all outputs are input-independent constants: XOR r,r and
       VPXOR x,y,y. Note that this level affects the set flags too (VPXOR
       sets none). *)
    let constant_output op args : bool =
      match (instr_desc op).id_str_jas (), args with
      | ("XOR_32" | "XOR_64"), [ Reg r1; Reg r2 ] -> r1 = r2
      | ("VPXOR_128" | "VPXOR_256"), [ _; XReg r1; XReg r2 ] -> r1 = r2
      | _ -> false

    let size_of_ltype : Type.ltype -> int = function
      | Type.Coq_lword ws -> Prog.size_of_ws ws
      | Type.Coq_lbool -> 1

    let register_of_arg : _ Arch_decl.asm_arg -> Prog.var option = function
      | Reg r -> Some (Arch.var_of_reg r)
      | Regx r -> Some (Arch.var_of_regx r)
      | XReg r -> Some (Arch.var_of_xreg r)
      | Condt _ | Addr _ | Imm _ -> None

    (* The register an operand reads or writes, and how many of its bytes. *)
    let operand_register args (op_desc, ty) : (Prog.var * int) option =
      let register =
        match op_desc with
        | ADImplicit (IAreg r) -> Some (Arch.var_of_reg r)
        | ADImplicit (IArflag _) -> None
        | ADExplicit (_, n, _) ->
            Option.bind (List.nth_opt args (Conv.int_of_nat n)) register_of_arg
      in
      Option.map (fun reg -> (reg, size_of_ltype ty)) register

    (* The range [start, limit) of its register that an operand of [bytes]
       bytes is its lowest bytes. *)
    let operand_range (bytes : int) : Z.t * Z.t = (Z.zero, Z.of_int bytes)

    let convention_registers tys regs : Prog.var list =
      List.map Arch.var_of_reg (List.take (List.length tys) regs)

    let syscall_arg_registers o : Prog.var list =
      convention_registers
        (Syscall.syscall_sig_s Arch.reg_size o).Syscall.scs_tin
        Arch.call_conv.call_reg_args

    let syscall_ret_registers o : Prog.var list =
      convention_registers
        (Syscall.syscall_sig_s Arch.reg_size o).Syscall.scs_tout
        Arch.call_conv.call_reg_ret
  end

  (* The registers and flags of [Program.prog], cut into blocks where it
     accesses them partially, and the cells they give. *)
  module Registers = struct
    open Arch_utils

    let access_widths prog : int list Prog.Mv.t =
      let accesses instr : (Prog.var * int) list =
        match instr.asmi_i with
        | AsmOp (op, args) ->
            let desc = instr_desc op in
            List.combine desc.id_in desc.id_tin
            @ List.combine desc.id_out desc.id_tout
            |> List.filter_map (operand_register args)
        | Declassify_val (lty, arg) -> (
            match register_of_arg arg with
            | Some reg -> [ (reg, size_of_ltype lty) ]
            | None -> [])
        | _ -> []
      in
      let add widths (reg, bytes) =
        Prog.Mv.modify_opt reg
          (fun known -> Some (bytes :: Option.value ~default:[] known))
          widths
      in
      prog.asm_funcs
      |> List.concat_map (fun (_, f_def) ->
             List.concat_map accesses f_def.asm_fd_body)
      |> List.fold_left add Prog.Mv.empty

    let registers : Partition.t =
      let widths = access_widths Program.prog in
      let cut width boundaries location =
        let width = Z.of_int width in
        let boundaries =
          Partition.cut boundaries ~location ~start:Z.zero ~limit:width
        in
        List.fold_left
          (fun boundaries bytes ->
            let start, limit = operand_range bytes in
            if Z.leq limit width then
              Partition.cut boundaries ~location ~start ~limit
            else boundaries)
          boundaries
          (Option.value ~default:[] (Prog.Mv.find_opt location widths))
      in
      let cut_all width locations boundaries =
        List.fold_left (cut width) boundaries locations
      in
      let reg_bytes = Prog.size_of_ws arch_decl.reg_size in
      let xreg_bytes = Prog.size_of_ws arch_decl.xreg_size in
      Prog.Mv.empty
      |> cut_all reg_bytes Arch.reg_vars
      |> cut_all reg_bytes Arch.regx_vars
      |> cut_all xreg_bytes Arch.xreg_vars
      |> cut_all 1 Arch.flag_vars
      |> Partition.of_boundaries

    let blocks (reg : Prog.var) : Cell.block list =
      match Prog.Mv.find_opt reg registers with
      | Some blocks -> blocks
      | None -> error "unknown register: %s" reg.CoreIdent.v_name

    type coverage = {
      within : Cell.t list;
      straddling : Cell.t list;
      outside : Cell.t list;
    }

    let coverage (reg : Prog.var) (bytes : int) : coverage =
      let start, limit = operand_range bytes in
      let within, rest =
        List.partition (Partition.block_within ~start ~limit) (blocks reg)
      in
      let straddling, outside =
        List.partition (Partition.block_overlaps ~start ~limit) rest
      in
      { within = List.map Cell.of_register within;
        straddling = List.map Cell.of_register straddling;
        outside = List.map Cell.of_register outside }

    (* The cells of a whole register or flag. *)
    let whole (reg : Prog.var) : Cell.t list =
      List.map Cell.of_register (blocks reg)

    let rsp = whole Arch.rsp_var

    let condt_cells c : Cell.t list =
      List.concat_map whole (Arch.vars_of_condt c)

    let regs_of_address : _ Arch_decl.address -> Cell.t list = function
      | Areg { ad_base; ad_offset; _ } ->
          List.concat_map whole
            (List.filter_map (Option.map Arch.var_of_reg)
               [ ad_base; ad_offset ])
      | Arip _ -> []
  end

  module Instruction = struct
    let process_address public_vars env mem_cells kind address : Cell.t list =
      let address_cells = Registers.regs_of_address address in
      match kind with
      | AK_compute -> address_cells
      | AK_mem _ ->
          List.iter (PublicVars.use public_vars env) address_cells;
          if mem_cells = [] then [ Cell.Memory Unknown ] else mem_cells

    let operand_cells public_vars env args mem_cells op_desc : Cell.t list =
      match op_desc with
      | ADImplicit (IArflag f) -> Registers.whole (Arch.var_of_flag f)
      | ADImplicit (IAreg _) -> []
      | ADExplicit (kind, n, _) -> (
          match List.nth_opt args (Conv.int_of_nat n) with
          | Some (Addr address) ->
              process_address public_vars env mem_cells kind address
          | Some (Condt c) -> Registers.condt_cells c
          | _ -> [])

    let input_cells public_vars env args mem_cells operand : Cell.t list =
      match Arch_utils.operand_register args operand with
      | Some (reg, bytes) ->
          let { Registers.within; straddling; _ } =
            Registers.coverage reg bytes
          in
          within @ straddling
      | None -> operand_cells public_vars env args mem_cells (fst operand)

    (* What an output operand writes, and how many bytes. *)
    type output =
      | To_register of Prog.var * int
      | To_cell of Cell.t * int

    let outputs public_vars env args mem_cells ((op_desc, ty) as operand) :
        output list =
      match Arch_utils.operand_register args operand with
      | Some (reg, bytes) -> [ To_register (reg, bytes) ]
      | None ->
          let bytes = Arch_utils.size_of_ltype ty in
          List.map
            (fun cell -> To_cell (cell, bytes))
            (operand_cells public_vars env args mem_cells op_desc)

    let write_register env msb reg bytes level : Env.t =
      let { Registers.within; straddling; outside } =
        Registers.coverage reg bytes
      in
      let set level env cell = Env.set env cell level in
      let env = List.fold_left (set level) env within in
      match msb with
      | MSB_CLEAR ->
          let env = List.fold_left (set Level.Public) env outside in
          List.fold_left (set level) env straddling
      | MSB_MERGE ->
          List.fold_left (fun env cell -> Env.weaken env cell level) env straddling

    let write_cell env (access : MemoryAccess.t) cell bytes level : Env.t =
      match cell with
      | Cell.Memory Unknown -> env
      | Cell.Register _ | Cell.Memory (Slot _ | Global) ->
          if
            (not (List.exists (Cell.equal cell) access.ac_cells))
            || Z.equal (Z.of_int bytes) access.ac_bytes
          then Env.set env cell level
          else Env.weaken env cell level

    let write_output msb (access : MemoryAccess.t) level env : output -> Env.t =
      function
      | To_register (reg, bytes) -> write_register env msb reg bytes level
      | To_cell (cell, bytes) -> write_cell env access cell bytes level

    let declassify_cells env cells : Env.t =
      List.fold_left
        (fun env cell -> Env.set env cell Level.Public)
        env cells

    let declassify_region env (access : MemoryAccess.t) instr size : Env.t =
      let loc = fst instr.asmi_ii in
      if access.ac_unannotated then begin
        Utils.warning Utils.Always loc
          "asmCtChecker: ignore declassify of an unannotated memory region";
        env
      end
      else if Z.equal access.ac_bytes (Z.of_int size) then
        declassify_cells env access.ac_cells
      else begin
        Utils.warning Utils.Always loc
          "asmCtChecker: ignore declassify of %d byte(s), the annotation \
           only locates them within a region of %s byte(s)"
          size (Z.to_string access.ac_bytes);
        env
      end

    (* Only the cells the declassified operand covers whole. *)
    let declassify_register env instr reg bytes : Env.t =
      let { Registers.within; straddling; _ } = Registers.coverage reg bytes in
      List.iter
        (fun cell ->
          Utils.warning Utils.Always (fst instr.asmi_ii)
            "asmCtChecker: ignore declassify of the bytes of %s in %s, they \
             share the cell with bytes above"
            reg.CoreIdent.v_name (Cell.name cell))
        straddling;
      declassify_cells env within

    let ty_declassify_val env (access : MemoryAccess.t) instr lty arg : Env.t =
      let bytes = Arch_utils.size_of_ltype lty in
      match Arch_utils.register_of_arg arg with
      | Some reg -> declassify_register env instr reg bytes
      | None -> (
          match arg with
          | Condt c -> declassify_cells env (Registers.condt_cells c)
          | Addr _ -> declassify_region env access instr bytes
          | _ -> env)

    let ty_declassify_mem env (access : MemoryAccess.t) instr len : Env.t =
      declassify_region env access instr (Conv.int_of_cz len)

    let ty_asmop public_vars env (access : MemoryAccess.t) op args : Env.t =
      let op_desc = Arch_utils.instr_desc op in
      let in_cells =
        List.concat_map
          (input_cells public_vars env args access.ac_cells)
          (List.combine op_desc.id_in op_desc.id_tin)
      in
      let outs =
        List.concat_map
          (outputs public_vars env args access.ac_cells)
          (List.combine op_desc.id_out op_desc.id_tout)
      in
      let level =
        if Arch_utils.constant_output op args then Level.Public
        else Level.join_list (List.map (Env.get env) in_cells)
      in
      List.fold_left (write_output op_desc.id_msb_flag access level) env outs

    let syscall_arg_cells o : Cell.t list =
      List.concat_map Registers.whole (Arch_utils.syscall_arg_registers o)

    let syscall_ret_cells o : Cell.t list =
      List.concat_map Registers.whole (Arch_utils.syscall_ret_registers o)

    let syscall_writes_memory : _ Syscall_t.syscall_t -> bool = function
      | Syscall_t.RandomBytes _ -> true

    let syscall_ret_level : _ Syscall_t.syscall_t -> Level.t = function
      | Syscall_t.RandomBytes _ -> Level.Public

    let ty_syscall public_vars env (access : MemoryAccess.t) o : Env.t =
      List.iter (PublicVars.use public_vars env)
        (Registers.rsp @ syscall_arg_cells o);
      let regions = access.ac_cells in
      if syscall_writes_memory o && access.ac_unannotated then
        error "no annotation names the region this syscall fills";
      let clobbered =
        List.concat_map Registers.whole (Prog.Sv.elements Arch.syscall_kill)
        @ syscall_ret_cells o @ regions
      in
      let env =
        List.fold_left
          (fun env cell -> Env.set env cell Level.Secret) env clobbered
      in
      List.fold_left
        (fun env cell -> Env.set env cell (syscall_ret_level o))
        env (syscall_ret_cells o)

    let step f_name labels ~exit accesses public_vars env i instr signatures :
        (int * Env.t) list =
      let target lbl : int = LM.find lbl labels in
      let access : MemoryAccess.t = accesses.(i) in
      match instr.asmi_i with
      | ALIGN | LABEL _ -> [ (i + 1, env) ]
      | AsmOp (op, args) ->
          [ (i + 1, ty_asmop public_vars env access op args) ]
      | Declassify_val (lty, arg) ->
          [ (i + 1, ty_declassify_val env access instr lty arg) ]
      | Declassify_mem (len, _) ->
          [ (i + 1, ty_declassify_mem env access instr len) ]
      | SysCall o -> [ (i + 1, ty_syscall public_vars env access o) ]
      | JMP (fn, lbl) ->
          if not (CoreIdent.F.equal fn f_name) then
            error "jump to another function is not supported"
          else [ (target lbl, env) ]
      | Jcc (lbl, c) ->
          List.iter (PublicVars.use public_vars env) (Registers.condt_cells c);
          [ (target lbl, env); (i + 1, env) ]
      | POPPC -> [ (exit, env) ]
      | CALL (fn, _) -> (
          match CoreIdent.Hf.find_opt signatures fn with
          | Some callee -> (
              List.iter (PublicVars.use public_vars env) Registers.rsp;
              match Calls.call_env public_vars env callee access.ac_bindings with
              | Some after -> [ (i + 1, after) ]
              | None -> [])
          | None ->
              error "signature not available for %s" fn.CoreIdent.fn_name)
      | _ -> error "unsupported instruction"
  end

  (* The typing as an oracle for the Rocq checker (proofs/ct/types.v). *)
  module CTOracle = struct
    let block (b : Cell.block) : Types.block =
      { Types.b_var = Conv.cvar_of_var b.location;
        b_offset = Conv.cz_of_z b.start;
        b_size = Conv.cz_of_z (Partition.block_size b) }

    let convert_cell : Cell.t -> Types.cell = function
      | Cell.Register b -> Types.CReg (block b)
      | Cell.Memory (Slot b) -> Types.CMem (Types.MSlot (block b))
      | Cell.Memory Unknown -> Types.CMem Types.MUnknown
      | Cell.Memory Global -> Types.CMem Types.MGlobal

    (* The same cells appear in every env of the oracle: convert each one once
       and reuse the result, to save memory. *)
    let cells : Types.cell CM.t ref = ref CM.empty

    let cell (c : Cell.t) : Types.cell =
      match CM.find_opt c !cells with
      | Some converted -> converted
      | None ->
          let converted = convert_cell c in
          cells := CM.add c converted !cells;
          converted

    let level : Level.t -> Types.coq_Level = function
      | Level.Public -> Types.Public
      | Level.Secret -> Types.Secret
      | Level.Poly vars -> Types.Poly (Conv.csv_of_sv vars)

    (* The same levels appear in every env of the oracle: convert each one once
       and reuse the result, to save memory. *)
    let level_types : Types.ty LevelMap.t ref = ref LevelMap.empty

    let level_type (l : Level.t) : Types.ty =
      match LevelMap.find_opt l !level_types with
      | Some t -> t
      | None ->
          let t = Types.TyLvl (level l) in
          level_types := LevelMap.add l t !level_types;
          t

    (* TODO: this takes the return address to be in the same cells from entry
       to return, which holds when the CALL pushes it (x86). After a JAL it
       arrives in a register, and the function may save it on the stack and
       overwrite the register with its own calls: the cells depend on the
       index. *)
    let ret_addr_cells body (accesses : MemoryAccess.t array) : CS.t =
      Array.mapi
        (fun i instr ->
          match instr.asmi_i with
          | POPPC -> accesses.(i).MemoryAccess.ac_cells
          | _ -> [])
        body
      |> Array.to_list |> List.concat |> CS.of_list

    (* The inference gives the cells of [ret_addr] a level; here they hold
       [ret_addr_ty]. *)
    let env ~(ret_addr : CS.t) ~(ret_addr_ty : Types.ty) (e : Env.t) : Types.env =
      List.map
        (fun (c, l) ->
          (cell c, if CS.mem c ret_addr then ret_addr_ty else level_type l))
        (CM.bindings e)

    (* [code(post)], or Secret for a function that never returns. In [post]
       the return address is popped. *)
    let ret_addr_ty ~(ret_addr : CS.t) (post : Env.t option) : Types.ty =
      match post with
      | Some post ->
          Types.TyCode
            ([], env ~ret_addr ~ret_addr_ty:(Types.TyLvl Types.Secret) post)
      | None -> Types.TyLvl Types.Secret

    (* What an export function guarantees at the end of its body: anything, if
       it never gets there. *)
    let export_post (s : signature) : Env.t =
      match s.post with
      | Some post -> post
      | None -> Env.map (fun _ -> Level.Public) s.pre

    let type_variables_of ~(ret_addr : CS.t) (e : Env.t) : Var0.Var.var list =
      CM.fold
        (fun c l vars ->
          match l with
          | Level.Poly vs when not (CS.mem c ret_addr) -> Prog.Sv.union vs vars
          | Level.Poly _ | Level.Public | Level.Secret -> vars)
        e Prog.Sv.empty
      |> Prog.Sv.elements
      |> List.map Conv.cvar_of_var

    let substitution (sigma : Level.t Prog.Mv.t) :
        Types.coq_Level Var0.Mvar.t =
      Prog.Mv.fold
        (fun v l m -> Var0.Mvar.set m (Obj.magic (Conv.cvar_of_var v)) (level l))
        sigma Var0.Mvar.empty

    (* Linearization puts the return label right after the call. *)
    let return_label body i : Label.label =
      let next =
        if i + 1 < Array.length body then Some body.(i + 1).asmi_i else None
      in
      match next with
      | Some (LABEL (_, lbl)) -> lbl
      | Some _ | None -> error "call without a return label"

    (* Rocq names a call by the label it returns to. *)
    let call_tausf body i (sigma : Level.t Prog.Mv.t option) :
        (Label.label * Types.coq_Level Var0.Mvar.t) option =
      Option.map (fun sigma -> (return_label body i, substitution sigma)) sigma

    (* [envs] and [substitutions] have one entry per instruction of [body];
       the envs are normalized like [s]. *)
    let of_fundef (s : signature) ~(export : bool) body accesses
        (envs : Env.t option array)
        (substitutions : Level.t Prog.Mv.t option array) : Types.fun_oracle =
      let ret_addr = ret_addr_cells body accesses in
      let env = env ~ret_addr ~ret_addr_ty:(ret_addr_ty ~ret_addr s.post) in
      let label_env i instr =
        match instr.asmi_i, envs.(i) with
        | LABEL (_, lbl), Some e -> Some (lbl, env e)
        | _ -> None
      in
      let vars = type_variables_of ~ret_addr s.pre in
      { Types.fo_sig =
          (if export then
             Types.SigExport (vars, env s.pre, env (export_post s))
           else Types.SigSubroutine (vars, env s.pre));
        fo_labels = List.filter_map Fun.id (Array.to_list (Array.mapi label_env body));
        fo_tausf =
          List.filter_map Fun.id
            (Array.to_list
               (Array.mapi (call_tausf body) substitutions)) }
  end

  let arch_cells : Cell.t list =
    List.concat_map Registers.whole Arch.all_registers

  let ty_fundef analysis (f_name, f_def) : Types.fun_oracle =
    let body = Array.of_list f_def.asm_fd_body in
    let annots = Annots.of_body ~globals:analysis.globals body in
    let layout = MemLayout.of_annots (callee_layout analysis) annots in
    let accesses = MemoryAccess.resolve_all analysis.signatures layout annots in
    let cells = collect_cells arch_cells layout in
    let pre =
      init_pre_env
        ~stack_frame_cells:(MemLayout.stack_frame_cells layout f_def) cells
    in
    let public_vars = PublicVars.create () in
    let step ~labels ~exit i env instr =
      Instruction.step f_name labels ~exit accesses public_vars env i instr
        analysis.signatures
    in
    let envs =
      Array.map
        (Option.map (PublicVars.apply public_vars))
        (Dataflow.fixpoint ~step body pre)
    in
    let exit = Array.length body in
    let f_sig =
      { layout; pre = PublicVars.apply public_vars pre; post = envs.(exit) }
    in
    CoreIdent.Hf.replace analysis.signatures f_name f_sig;
    CTOracle.of_fundef f_sig ~export:f_def.asm_fd_export body accesses
      (Array.sub envs 0 exit)
      (Calls.type_substitutions analysis.signatures body accesses envs)

  let signatures () :
      analysis
      * Types.prog_oracle
      * (Format.formatter -> unit) list =
    let globals =
      List.fold_left
        (fun globals ((x, _), _) -> Prog.Sv.add (Conv.var_of_cvar x) globals)
        Prog.Sv.empty Program.prog.asm_glob_names
    in
    let analysis = create ~globals () in
    let oracle = ref [] in
    let errors = ref [] in
    let in_function (name : CoreIdent.funname) msg fmt : unit =
      Format.fprintf fmt "@[<v>in function %s:@,%t@]" name.CoreIdent.fn_name msg
    in
    List.iter
      (fun ((name : CoreIdent.funname), def) ->
        try oracle := (name, ty_fundef analysis (name, def)) :: !oracle
        with CtTypeError msg -> errors := in_function name msg :: !errors)
      (callees_first Program.prog.asm_funcs);
    (analysis, List.rev !oracle, List.rev !errors)

  (* proofs/ct/ct_check.v. TODO: a rejection only prints, until the Rocq
     checker covers what the inference does. *)
  let annotations () : Types.prog_annot =
    List.map
      (fun (name, def) -> (name, Annots.fun_annot def))
      Program.prog.asm_funcs

  let rocq_chk oracle : unit =
    match
      Ct_check.check_prog Arch_utils.arch Arch.asm_e._atoI Program.prog
        (annotations ()) oracle
    with
    | exception CtTypeError msg ->
        Format.eprintf "Rocq CT checker: fails@.%t@." msg
    | Utils0.Ok () -> Format.eprintf "Rocq CT checker: ok@."
    | Utils0.Error e ->
        let e = Conv.error_of_cerror (Printer.pp_err ~debug:false) e in
        Format.eprintf "%a@." Utils.pp_hierror
          { e with err_kind = "Rocq CT checker: fails";
                   err_sub_kind = None }

  let chk () : unit =
    let analysis, oracle, errors = signatures () in
    let results =
      List.map
        (fun (name, _) ->
          (name.CoreIdent.fn_name,
           CoreIdent.Hf.find_opt analysis.signatures name))
        Program.prog.asm_funcs
    in
    pp_signatures arch_cells Format.err_formatter results;
    match errors with
    | [] -> rocq_chk oracle
    | [ msg ] ->
        Utils.hierror ~loc:Utils.Lnone ~kind:"constant-time checker" "%t" msg
    | _ ->
        Utils.hierror ~loc:Utils.Lnone ~kind:"constant-time checker"
          "@[<v>%d functions rejected:@,%a@]" (List.length errors)
          (Utils.pp_list "@," (fun fmt msg -> msg fmt))
          errors
end
