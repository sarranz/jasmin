From mathcomp Require Import ssreflect ssrfun ssrbool ssrnat eqtype seq.
From mathcomp Require Import word_ssrZ.
From Coq Require Import ZArith.
Require Import xseq strings utils wsize type var label compiler_util arch_decl arch_extra asm_gen
  types.

(* -------------------------------------------------------------------- *)
(** * Checker for the oracle of the OCaml inference

   [check_prog p annots oracle] replays the typing of every function of [p]
   from its signature in [oracle], and compares the env it computes with the
   one the oracle gives at each label and, for an export function, with its
   post. [annots] are the annotations of [p], taken to be valid.

   First version: only [ALIGN], [LABEL] and the [AsmOp]s whose operands are
   registers, flags and immediates. Every other instruction is rejected. *)

Module Import E.

  Definition pass : string := "constant-time checker".

  Definition ct_error (msg : string) : pp_error_loc := {|
    pel_msg := pp_s msg;
    pel_fn := None;
    pel_fi := None;
    pel_ii := None;
    pel_vi := None;
    pel_pass := Some pass;
    pel_internal := false
  |}.

End E.

Section CT_CHECK.

Context `{asm_d : asm} {atoI : arch_toIdent}.

(* -------------------------------------------------------------------- *)
(** * Operands

   An operand is the lowest [op_bytes] bytes of a register. A flag is a
   register of one byte. *)

Record operand := {
  op_reg   : asm_typed_reg;
  op_bytes : Z;
}.

Definition register_bytes (r : asm_typed_reg) : Z :=
  match r with
  | ARReg _ | ARegX _ => wsize_size reg_size
  | AXReg _ => wsize_size xreg_size
  | ABReg _ => 1
  end.

Definition cell_range (r : asm_typed_reg) (c : cell) : option (Z * Z) :=
  if c is CReg b then
    if b_var b == var_of_asm_typed_reg r then Some (b_offset b, b_size b)
    else None
  else None.

Definition in_operand (x : operand) (c : cell) : bool :=
  if cell_range (op_reg x) c is Some (o, s) then (o + s <=? op_bytes x)%Z
  else false.

Fixpoint chain (fuel : nat) (ranges : seq (Z * Z)) (from to : Z) : bool :=
  (from == to)
  || if fuel is fuel.+1 then
       if assoc ranges from is Some s then
         (0 <? s)%Z && chain fuel ranges (from + s)%Z to
       else false
     else false.

Definition tiles (G : env) (x : operand) : bool :=
  let ranges := pmap (cell_range (op_reg x)) (map fst G) in
  let bytes := Z.min (op_bytes x) (register_bytes (op_reg x)) in
  all (fun '(o, s) => (o + s <=? bytes)%Z || (bytes <=? o)%Z) ranges
  && chain (size ranges) ranges 0 bytes.

Definition whole_cells (G : env) (x : operand) : cexec unit :=
  assert (tiles G x)
         (ct_error "the oracle's cells do not line up with an operand").

(* An [AsmOp] never yields a code type: [read] sees one as Secret and [write]
   replaces it with the level of the value written. Keeping it would need to
   know which operations copy a whole address. For example `add x, 8` with 
   `x: TyCode(G)` should not be typed with `TyCode(G)`. x86 doesn't need to 
   support this because a return address goes from the call to the return 
   through its stack cell, so only their rules deal with code types. 
   TODO: to support calls in ARM or RISCV we need to do something smarter
   because addresses are moved with asmop. *)
Definition read (G : env) (x : operand) : cexec Level :=
  Let _ := whole_cells G x in
  ok (foldr lvl_join Public [seq ty_lvl p.2 | p <- G & in_operand x p.1]).

Definition write (msb : msb_flag) (l : Level) (x : operand) (G : env) :
    cexec env :=
  let in_register c := isSome (cell_range (op_reg x) c) in
  let new_ty c t :=
    if in_operand x c then TyLvl l
    else if in_register c && (msb == MSB_CLEAR) then TyLvl Public
    else t
  in
  Let _ := whole_cells G x in
  ok [seq (c, new_ty c t) | '(c, t) <- G].

Definition operand_of (args : asm_args) (ad : arg_desc) (lty : ltype) :
    cexec (option operand) :=
  let bytes := if lty is lword ws then wsize_size ws else 1%Z in
  let reg r := ok (Some {| op_reg := r; op_bytes := bytes |}) in
  match ad with
  | ADImplicit (IArflag f) => reg (ABReg f)
  | ADImplicit (IAreg r) => reg (ARReg r)
  | ADExplicit _ n _ =>
    match onth args n with
    | Some (Reg r) => reg (ARReg r)
    | Some (Regx r) => reg (ARegX r)
    | Some (XReg r) => reg (AXReg r)
    | Some (Imm _ _) => ok None
    | Some (Condt _) => Error (ct_error "condition operands are not supported yet")
    | Some (Addr _) => Error (ct_error "memory operands are not supported yet")
    | None => Error (ct_error "missing operand")
    end
  end.

Definition operands (args : asm_args) (ads : seq arg_desc) (ltys : seq ltype) :
    cexec (seq (option operand)) :=
  mapM2 (ct_error "ill-formed instruction description") (operand_of args) ads ltys.

(* -------------------------------------------------------------------- *)
(** * Instructions *)

Definition check_asmop (G : env) (o : asm_op_t') (args : asm_args) : cexec env :=
  let d := instr_desc_op o in
  Let ins := operands args (id_in d) (id_tin d) in
  Let outs := operands args (id_out d) (id_tout d) in
  Let outs := mapM (o2r (ct_error "an immediate is written")) outs in
  Let in_lvls := mapM (read G) (pmap id ins) in
  foldM (write (id_msb_flag d) (foldr lvl_join Public in_lvls)) G outs.

Definition check_label (fo : fun_oracle) (G : env) (l : label) : cexec env :=
  Let Gl := o2r (ct_error "no env for this label") (assoc (fo_labels fo) l) in
  Let _ :=
    assert (env_le G Gl)
           (ct_error "cannot confirm the types inferred at this label")
  in
  ok Gl.

Definition check_instr (fo : fun_oracle) (i : asm_i) (G : env) : cexec env :=
  add_iinfo (asmi_ii i)
    match asmi_i i with
    | ALIGN => ok G
    | LABEL _ l => check_label fo G l
    | AsmOp o args => check_asmop G o args
    | _ => Error (ct_error "instruction not supported yet")
    end.

(* -------------------------------------------------------------------- *)
(** * Functions and programs *)

Definition check_fd (fd : asm_fundef) (fa : fun_annot) (fo : fun_oracle) :
    cexec unit :=
  Let _ :=
    assert (size (fa_instrs fa) == size (asm_fd_body fd))
           (ct_error "the annotations given do not match the function body")
  in
  let check_instrs G := foldM (check_instr fo) G (asm_fd_body fd) in
  match asm_fd_export fd, fo_sig fo with
  | false, SigSubroutine _ G => Let _ := check_instrs G in ok tt
  | true, SigExport _ Gpre Gpost => Let Gpost' := check_instrs Gpre in
    assert (env_le Gpost' Gpost)
           (ct_error "cannot confirm the types inferred at the function's end")
  | _, _ => Error (ct_error "the signature and the function disagree on export")
  end.

Definition check_prog (p : asm_prog) (annots : prog_annot) (oracle : prog_oracle) :
    cexec unit :=
  Let _ :=
    mapM
      (fun '(fn, fd) =>
         add_funname fn
           match assoc annots fn, assoc oracle fn with
           | Some fa, Some fo => check_fd fd fa fo
           | None, _ => Error (ct_error "no annotations for this function")
           | _, None => Error (ct_error "no oracle entry for this function")
           end)
      (asm_funcs p)
  in
  ok tt.

End CT_CHECK.
