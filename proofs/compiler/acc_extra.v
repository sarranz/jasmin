From elpi.apps Require Import derive.std.
From HB Require Import structures.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssralg.

Require Import
  compiler_util
  expr
  fexpr
  acc_options
  sopn
  utils.
Require Import
  arch_decl
  arch_utils
  arch_extra.
Require Import
  acc
  acc_decl
  acc_instr_decl
  acc_params_core
.
Require arm_extra.
Require asm_gen.

Module E.

  Import compiler_util.

  Definition pass_name : string := "assembly generation".

  Definition internal_error (msg : string) (ii : instr_info) : pp_error_loc :=
    (pp_internal_error_s_at pass_name ii msg).

  Definition internal_error_pp (pp : pp_error) (ii : instr_info) : pp_error_loc :=
    pp_at_ii ii (pp_internal_error pass_name pp).

  Definition invalid_rexprs := internal_error "invalid arguments".
  Definition invalid_args := internal_error "invalid destination or arguments".

  (* [assemble_swap] errors. *)
  Definition bad_swap_lexprs := internal_error "bad swap: invalid destinations".
  Definition bad_swap_rexprs := internal_error "bad swap: invalid sources".
  Definition bad_swap_size (ws : wsize) (ii : instr_info) : pp_error_loc :=
    internal_error_pp
      (pp_box
         [:: pp_s "bad swap: expected size"
          ; pp_s (string_of_wsize reg_size)
          ; pp_s "or"
          ; pp_s (string_of_wsize xreg_size)
          ; pp_s "but got"
          ; pp_s (string_of_wsize ws) ])
      ii.
  Definition bad_swap_dst_arg :=
    internal_error
      "bad swap arguments: first destination should be different from last argument".
  Definition bad_swap_dsts :=
    internal_error "bad swap arguments: destination registers should be different".
  Definition bad_swap_ty :=
    internal_error "bad swap: operands must be a register or a wide register".

  (* [assemble_SELECT] error: a user-facing error, not an internal one, since
     it can be triggered by a legitimate but unsupported source program (a
     composite combine-flags label used as a [BN.SEL] condition). *)
  Definition bad_select_cond (ii : instr_info) (fe : fexpr) : pp_error_loc :=
    asm_gen.E.berror ii fe
      ("the BN.SEL condition must be a single flag or its negation; " ++
       "the composite labels <=u, >u, <=s, >s are not supported here, " ++
       "use the opposite label or swap the compared operands").

End E.

Definition asm_args_of_opn_args
  : seq ACCFopn_core.opn_args -> seq (asm_op_msb_t * lexprs * rexprs) :=
  map (fun '(les, aop, res) => ((None, aop), les, res)).

Section WITH_PARAMS.

Import sopn.

Context {atoI : arch_toIdent}.

Let acc_mod : seq var := map to_var acc_mod.
Let E n := ADExplicit n (sopn.ACR_subset acc_mod).
Let F (f : rflag) := ADImplicit (to_var f).

#[only(eqbOK)] derive
Variant extra_op :=
| set0 of wsize & bn_flag_group (* The flag group receives the flags of a wide
                                   [set0]; it is ignored for narrow ones. *)
| MOV  (* [ADDI x, y, 0]. *)
| NOT  (* [XORI x, y, -1]. *)
| SUBI (* [ADDI x, y, -imm]. *)
| ADD_LARGE_IMM (* [LI x, imm; ADD x, x, y]. *)
| SWAP of wsize & bn_flag_group (* Three [XOR]s. The flag group receives the
                                   flags of the wide [XOR]s; it is ignored for
                                   narrow swaps. *)
| BN_SELECT_MASKED (* [BN_SEL fg] with its three arguments in different
                      registers; the flag group [fg] is that of the flag
                      argument *)
| ZEROIZE_MASKED of wsize & bn_flag_group (* [set0] forcing first argument to
                                             be allocated to output
                                             register *)
| SELECT (* [BN_SEL fg] with the flag group taken from the condition flag; a
            negated condition swaps the sources. *)
.

HB.instance Definition _ := hasDecEq.Build extra_op extra_op_eqb_OK.

#[export]
Instance eqTC_acc_extra_op : eqTypeC extra_op := { ceqP := extra_op_eqb_OK }.

Definition fg_suffix (fg : bn_flag_group) : string :=
  match fg with
  | FG0 => ""
  | FG1 => "_FG1"
  end.

Definition string_of_extra_op (eo : extra_op) : string :=
  match eo with
  | set0 _ fg => ("set0" ++ fg_suffix fg)%string
  | MOV => "MOV"
  | NOT => "NOT"
  | SUBI => "SUBI"
  | ADD_LARGE_IMM => "add_large_imm"
  | SWAP _ fg => ("swap" ++ fg_suffix fg)%string
  | BN_SELECT_MASKED => "BN_SELECT_MASKED"
  | ZEROIZE_MASKED _ fg => ("ZEROIZE_MASKED" ++ fg_suffix fg)%string
  | SELECT => "BN_SEL"
  end.

Definition desc_set0_small : instruction_desc :=
  mk_instr_desc_safe
    (pp_s (string_of_extra_op (set0 U8 FG0)))
    [::] [::]
    [:: aword U32 ] [:: E 0 ]
    0%R
    [:: IBool true ]
    true DOIT.

Definition desc_set0_large (fg : bn_flag_group) : instruction_desc :=
  let vf := false in
  let vt := true in
  let '(mf, lf, zf) :=
    match fg with
    | FG0 => (MF0, LF0, ZF0)
    | FG1 => (MF1, LF1, ZF1)
    end
  in
  mk_instr_desc_safe
    (pp_s (string_of_extra_op (set0 U8 fg)))
    [::] [::]
    [:: abool; abool; abool; aword U256 ] ([:: F mf; F lf; F zf; E 0 ])
    (:: vf, vf, vt & 0%R)
    (nseq 4 (IBool true))
    true DOIT.

Definition desc_MOV : instruction_desc :=
  mk_instr_desc_safe
    (pp_s (string_of_extra_op MOV))
    [:: aword U32 ] [:: E 1 ]
    [:: aword U32 ] [:: E 0 ]
    id
    [:: IBool true ]
    true DOIT.

Definition desc_NOT : instruction_desc :=
  mk_instr_desc_safe
    (pp_s (string_of_extra_op NOT))
    [:: aword U32 ] [:: E 1 ]
    [:: aword U32 ] [:: E 0 ]
    wnot
    [:: IBool true ]
    true DOIT.

Definition desc_SUBI : instruction_desc :=
  mk_instr_desc_safe
    (pp_s (string_of_extra_op SUBI))
    [:: aword U32; aword U32 ] [:: E 1; E 2 ]
    [:: aword U32 ] [:: E 0 ]
    (fun x y => x - y)%R
    [:: IBool true ]
    true DOIT.

(* [conflicts] ensures that the destination register is distinct from the
   first argument: the expansion [LI x, imm; ADD x, x, y] uses the
   destination as a temporary. *)
Definition desc_ADD_LARGE_IMM : instruction_desc :=
  let ty := aword U32 in
  let cty := eval_atype ty in
  let ctin := [:: cty; cty ] in
  let semi := fun (x y : word U32) => (x + y)%R in
  {| str := pp_s (string_of_extra_op ADD_LARGE_IMM)
   ; tin := [:: ty; ty ]
   ; i_in := [:: E 1; E 2 ]
   ; tout := [:: ty ]
   ; i_out := [:: E 0 ]
   ; conflicts := [:: (APout 0, APin 0) ]
   ; i_semi_total := semi
   ; i_safe := [::]
   ; i_err := ErrSemUndef
   ; i_init := [:: IBool true ]
   ; i_valid := true
   ; i_doit := DOIT
   ; i_wf := refl_equal
   ; semu :=
       @values.vuincl_app_sopn_v ctin [:: cty ]
         (@mk_semi _ ctin [:: cty ] [::] ErrSemUndef [:: IBool true ] semi)
         refl_equal
   ; i_init_dflt := init_dflt_true erefl erefl;
   |}.

Definition desc_swap_large (fg : bn_flag_group) : instruction_desc :=
  let '(mf, lf, zf) :=
    match fg with
    | FG0 => (MF0, LF0, ZF0)
    | FG1 => (MF1, LF1, ZF1)
    end
  in
  mk_instr_desc_safe
    (pp_s (string_of_extra_op (SWAP U256 fg)))
    [:: aword U256; aword U256 ] [:: E 0; E 1 ]
    [:: abool; abool; abool; aword U256; aword U256 ]
    [:: F mf; F lf; F zf; E 0; E 1 ]
    (fun z w => (:: MF_of_word w, LF_of_word w, ZF_of_word w, w & z))
    (nseq 5 (IBool true))
    true DOIT.

Definition desc_BN_SELECT_MASKED : instruction_desc :=
  let ty := aword U256 in
  let cty := eval_atype ty in
  let ctin := [:: cty; cty; cbool ] in
  let semi := fun (wn wm : word U256) (b : bool) => if b then wn else wm in
  {|
    str := pp_s (string_of_extra_op BN_SELECT_MASKED);
    tin := [:: ty; ty; abool ];
    i_in := [:: E 1; E 2; E 3 ];
    tout := [:: ty ];
    i_out := [:: E 0 ];
    conflicts := [:: (APout 0, APin 0); (APout 0, APin 1); (APin 0, APin 1) ];
    i_semi_total := semi;
    i_safe := [::];
    i_err := ErrSemUndef;
    i_init := [:: IBool true ];
    i_valid := true;
    i_doit := DOIT;
    i_wf := refl_equal;
    semu :=
      @values.vuincl_app_sopn_v ctin [:: cty ]
        (@mk_semi _ ctin [:: cty ] [::] ErrSemUndef [:: IBool true ] semi)
        refl_equal;
    i_init_dflt := init_dflt_true erefl erefl;
  |}.

(* [conflicts] forces the two inputs into different registers:
   [assemble_zeroize_masked] requires the destination to alias the first
   input, while the second input is XOR-ed with itself to produce the zero
   value; letting the allocator merge the two inputs would corrupt that
   XOR. *)
Definition desc_zeroize_masked_small : instruction_desc :=
  let ty := aword U32 in
  let cty := eval_atype ty in
  let ctin := [:: cty; cty ] in
  let semi := fun (_ _ : word U32) => 0%R in
  {| str := pp_s (string_of_extra_op (ZEROIZE_MASKED U8 FG0))
   ; tin := [:: ty; ty ]
   ; i_in := [:: E 0; E 1 ]
   ; tout := [:: ty ]
   ; i_out := [:: E 0 ]
   ; conflicts := [:: (APin 0, APin 1) ]
   ; i_semi_total := semi
   ; i_safe := [::]
   ; i_err := ErrSemUndef
   ; i_init := [:: IBool true ]
   ; i_valid := true
   ; i_doit := DOIT
   ; i_wf := refl_equal
   ; semu :=
       @values.vuincl_app_sopn_v ctin [:: cty ]
         (@mk_semi _ ctin [:: cty ] [::] ErrSemUndef [:: IBool true ] semi)
         refl_equal
   ; i_init_dflt := init_dflt_true erefl erefl
   |}.

Definition desc_zeroize_masked_large (fg : bn_flag_group) : instruction_desc :=
  let vf := false in
  let vt := true in
  let '(mf, lf, zf) :=
    match fg with
    | FG0 => (MF0, LF0, ZF0)
    | FG1 => (MF1, LF1, ZF1)
    end
  in
  let ty := aword U256 in
  let cty := eval_atype ty in
  let ctin := [:: cty; cty ] in
  let semi := fun (_ _ : word U256) => (:: vf, vf, vt & 0%R) in
  {| str := pp_s (string_of_extra_op (ZEROIZE_MASKED U8 fg))
   ; tin := [:: ty; ty ]
   ; i_in := [:: E 0; E 1 ]
   ; tout := [:: abool; abool; abool; ty ]
   ; i_out := [:: F mf; F lf; F zf; E 0 ]
   ; conflicts := [:: (APin 0, APin 1) ]
   ; i_semi_total := semi
   ; i_safe := [::]
   ; i_err := ErrSemUndef
   ; i_init := nseq 4 (IBool true)
   ; i_valid := true
   ; i_doit := DOIT
   ; i_wf := refl_equal
   ; semu :=
       @values.vuincl_app_sopn_v ctin [:: cbool; cbool; cbool; cty ]
         (@mk_semi _ ctin [:: cbool; cbool; cbool; cty ] [::] ErrSemUndef
            (nseq 4 (IBool true)) semi)
         refl_equal
   ; i_init_dflt := init_dflt_true erefl erefl
   |}.

(* [BN.SEL]'s condition (the third source) picks the flag group at
   assembly time ([assemble_SELECT]); as an extra op it is a plain flag
   argument, with no flag group of its own. *)
Definition desc_SELECT : instruction_desc :=
  mk_instr_desc_safe
    (pp_s (string_of_extra_op SELECT))
    [:: aword U256; aword U256; abool ] [:: E 1; E 2; ADExplicit 3 ACR_any ]
    [:: aword U256 ] [:: E 0 ]
    (fun a b c => if c then a else b)
    [:: IBool true ]
    true DOIT.

Definition get_instr_desc (eo : extra_op) : instruction_desc :=
  match eo with
  | set0 ws fg =>
      if (ws <= reg_size)%CMP then desc_set0_small else desc_set0_large fg
  | MOV => desc_MOV
  | NOT => desc_NOT
  | SUBI => desc_SUBI
  | ADD_LARGE_IMM => desc_ADD_LARGE_IMM
  | SWAP ws fg =>
      if (ws <= reg_size)%CMP then Oswap_instr (aword ws)
      else desc_swap_large fg
  | BN_SELECT_MASKED => desc_BN_SELECT_MASKED
  | ZEROIZE_MASKED ws fg =>
      if (ws <= reg_size)%CMP then desc_zeroize_masked_small
      else desc_zeroize_masked_large fg
  | SELECT => desc_SELECT
  end.

Definition prim_string : seq (string * prim_constructor extra_op) :=
  [:: (string_of_extra_op (set0 U8 FG0), prim_acc_ws (fun ws => set0 ws FG0))
    ; (string_of_extra_op (set0 U8 FG1), prim_acc_ws (fun ws => set0 ws FG1))
    ; (string_of_extra_op MOV, prim_acc_none MOV)
    ; (string_of_extra_op NOT, prim_acc_none NOT)
    ; (string_of_extra_op SUBI, prim_acc_none SUBI)
    ; (string_of_extra_op BN_SELECT_MASKED, prim_acc_none BN_SELECT_MASKED)
    ; (string_of_extra_op (ZEROIZE_MASKED U8 FG0),
       prim_acc_ws (fun ws => ZEROIZE_MASKED ws FG0))
    ; (string_of_extra_op (ZEROIZE_MASKED U8 FG1),
       prim_acc_ws (fun ws => ZEROIZE_MASKED ws FG1))
    ; (string_of_extra_op SELECT, prim_acc_none SELECT)
  ].

#[global]
Instance extra_op_decl : asmOp extra_op | 1 :=
  {
    asm_op_instr := get_instr_desc;
    prim_string := prim_string;
  }.


(* -------------------------------------------------------------------------- *)
(* Assembly of extra operations. *)

Section ASSEMBLE.

Context (ii : instr_info).

(* Zero [les] by XOR-ing register [v] with itself. Shared by [assemble_set0]
   (where [v] is the destination itself) and [assemble_zeroize_masked]
   (where [v] is the op's second argument). A wide XOR writes the flags of
   [fg]. *)
Definition assemble_self_xor
  (ws : wsize)
  (fg : bn_flag_group)
  (les : seq lexpr)
  (v : var_i) :
  cexec (seq (asm_op_msb_t * seq lexpr * seq rexpr)) :=
  let op := if (ws <= reg_size)%CMP then RV32 XOR else BN_basic BN_XOR fg in
  let x := rvar v in
  ok [:: ((None, op), les, [:: x; x ]) ].

(* Destructors for the head of a list of arguments. The error message is the
   prefix [pfx] (the name of the calling assembler) followed by a description
   of what was expected. *)
Definition uncons_lexpr
  (pfx : string) (les : seq lexpr) : cexec (lexpr * seq lexpr) :=
  if les is le :: les
  then ok (le, les)
  else Error (E.internal_error (pfx ++ ": not enough lexprs")%string ii).

Definition uncons_LLvar
  (pfx : string) (les : seq lexpr) : cexec (var_i * seq lexpr) :=
  if les is LLvar x :: les
  then ok (x, les)
  else Error (E.internal_error (pfx ++ ": not enough Lvars")%string ii).

Definition uncons_rvar
  (pfx : string) (res : seq rexpr) : cexec (var_i * seq rexpr) :=
  if res is Rexpr (Fvar x) :: res
  then ok (x, res)
  else Error (E.internal_error (pfx ++ ": not enough rvars")%string ii).

Definition uncons_wconst
  (pfx : string) (res : seq rexpr) : cexec (Z * seq rexpr) :=
  if res is Rexpr (Fapp1 (Oword_of_int _) (Fconst imm)) :: res'
  then ok (imm, res')
  else Error (E.internal_error (pfx ++ ": not enough wconsts")%string ii).

Definition assemble_set0
  (ws : wsize)
  (fg : bn_flag_group)
  (les : seq lexpr)
  (res : seq rexpr) :
  cexec (seq (asm_op_msb_t * seq lexpr * seq rexpr)) :=
  Let x :=
    if les is [:: _; _; _; LLvar x] then ok x
    else Let: (x, _) := uncons_LLvar "set0" les in ok x
  in
  assemble_self_xor ws fg les x.

(* [MOV x x] is removed by dead code elimination already with [is_move_op], and
   we need to produce at least one instruction for the proof, so we should not
   use [smart_mov]. *)
Definition assemble_MOV
  (les : seq lexpr)
  (res : seq rexpr) :
  cexec (seq (asm_op_msb_t * seq lexpr * seq rexpr)) :=
  Let: (x, _) := uncons_LLvar "mov" les in
  Let: (y, _) := uncons_rvar "mov" res in
  Let _ := assert (convertible x.(vtype) (aword U32))
                  (E.internal_error "mov: bad register type" ii) in
  ok (asm_args_of_opn_args [:: ACCFopn_core.mov x y ]).

Definition assemble_NOT
  (les : seq lexpr)
  (res : seq rexpr) :
  cexec (seq (asm_op_msb_t * seq lexpr * seq rexpr)) :=
  Let: (x, _) := uncons_LLvar "not" les in
  Let: (y, _) := uncons_rvar "not" res in
  Let _ := assert (convertible x.(vtype) (aword U32))
                  (E.internal_error "not: bad register type" ii) in
  ok (asm_args_of_opn_args [:: ACCFopn_core.not x y ]).

Definition assemble_SUBI
  (les : seq lexpr)
  (res : seq rexpr) :
  cexec (seq (asm_op_msb_t * seq lexpr * seq rexpr)) :=
  Let: (x, _) := uncons_LLvar "subi" les in
  Let: (y, res) := uncons_rvar "subi" res in
  Let: (imm, _) := uncons_wconst "subi" res in
  Let _ := assert (convertible x.(vtype) (aword U32))
                  (E.internal_error "subi: bad register type" ii) in
  Let _ := assert (negb ((imm =? 0)%Z && (v_var x == v_var y)))
                  (E.internal_error "subi: trivial no-op" ii) in
  Let args := o2r (E.invalid_args ii) (ACCFopn_core.smart_subi x y imm) in
  ok (asm_args_of_opn_args args).

(* [x = y + imm] with an immediate too large for [ADDI]: expand to
   [LI x, imm; ADD x, x, y] via [smart_addi]. The [conflicts] field of
   [desc_ADD_LARGE_IMM] makes register allocation keep [x <> y], which
   [smart_addi] requires when [imm] is large. *)
Definition assemble_ADD_LARGE_IMM
  (les : seq lexpr)
  (res : seq rexpr) :
  cexec (seq (asm_op_msb_t * seq lexpr * seq rexpr)) :=
  Let: (x, _) := uncons_LLvar "add_large_imm" les in
  Let: (y, res) := uncons_rvar "add_large_imm" res in
  Let: (imm, _) := uncons_wconst "add_large_imm" res in
  Let _ := assert (v_var x != v_var y)
                  (E.internal_error "add_large_imm: invalid register" ii) in
  Let _ := assert (convertible x.(vtype) (aword U32))
                  (E.internal_error "add_large_imm: bad register type" ii) in
  Let args := o2r (E.invalid_args ii) (ACCFopn_core.smart_addi x y imm) in
  ok (asm_args_of_opn_args args).

(* [x, y = swap(z, w)] using the standard three-[XOR] sequence:
   - [x = z ^ w];
   - [y = x ^ w = z];
   - [x = x ^ y = w].
   A 32-bit swap uses [RV32 XOR] with no flag dests ([fl] empty). A wide swap
   uses [BN_XOR]; its M/L/Z flag dests [fl] are the swap op's implicit
   outputs (those of the flag group [fg]), already materialized by register
   allocation (discarded -- they were [Lnone] in the lowering). *)
Definition assemble_swap
  (ws : wsize)
  (fg : bn_flag_group)
  (les : seq lexpr)
  (res : seq rexpr) :
  cexec (seq (asm_op_msb_t * seq lexpr * seq rexpr)) :=
  Let: (z, res) := uncons_rvar "bad swap" res in
  Let: (w, res) := uncons_rvar "bad swap" res in
  Let _ := assert (nilp res) (E.bad_swap_rexprs ii) in
  Let: (op, fl, x, y) :=
    if (ws == reg_size)%CMP then
      Let: (x, les) := uncons_LLvar "bad swap" les in
      Let: (y, les) := uncons_LLvar "bad swap" les in
      Let _ := assert (nilp les) (E.bad_swap_lexprs ii) in
      ok (RV32 XOR, [::], x, y)
    else if (ws == xreg_size)%CMP then
      Let: (fM, les) := uncons_lexpr "bad swap" les in
      Let: (fL, les) := uncons_lexpr "bad swap" les in
      Let: (fZ, les) := uncons_lexpr "bad swap" les in
      Let: (x, les) := uncons_LLvar "bad swap" les in
      Let: (y, les) := uncons_LLvar "bad swap" les in
      Let _ := assert (nilp les) (E.bad_swap_lexprs ii) in
      ok (BN_basic BN_XOR fg, [:: fM; fL; fZ ], x, y)
    else Error (E.bad_swap_size ws ii)
  in
  Let _ := assert (v_var x != v_var w) (E.bad_swap_dst_arg ii) in
  Let _ := assert (v_var y != v_var x) (E.bad_swap_dsts ii) in
  Let _ :=
    assert
      (all (fun v => convertible v.(v_var).(vtype) (aword ws)) [:: x; y; z; w ])
      (E.bad_swap_ty ii)
  in
  let xor (d a b : var_i) :=
    ((None, op), fl ++ [:: LLvar d ], [:: Rexpr (Fvar a); Rexpr (Fvar b) ])
  in
  ok [:: xor x z w; xor y x w; xor x x y ].

Definition assemble_bn_select_masked
  (les : seq lexpr)
  (res : seq rexpr) :
  cexec (seq (asm_op_msb_t * seq lexpr * seq rexpr)) :=
  Let: (x, _) := uncons_LLvar "bn_select_masked" les in
  Let: (wn, res1) := uncons_rvar "bn_select_masked" res in
  Let: (wm, res2) := uncons_rvar "bn_select_masked" res1 in
  Let _ :=
    assert
      (uniq [:: v_var x; v_var wn; v_var wm ])
      (E.internal_error
         "bn_select_masked: destination and arguments must be pairwise distinct"
         ii)
  in
  Let: (fv, _) := uncons_rvar "bn_select_masked" res2 in
  Let flag :=
    o2r
      (E.internal_error "bn_select_masked: condition variable is not a flag" ii)
      (of_var (v_var fv) : option rflag)
  in
  ok [:: ((None, BN_SEL (bn_flag_group_of_rflag flag)), les, res) ].

Definition assemble_zeroize_masked
  (ws : wsize)
  (fg : bn_flag_group)
  (les : seq lexpr)
  (res : seq rexpr) :
  cexec (seq (asm_op_msb_t * seq lexpr * seq rexpr)) :=
  Let: (y1, res) := uncons_rvar "zeroize_masked" res in
  Let: (y2, _) := uncons_rvar "zeroize_masked" res in
  Let x :=
    if les is [:: _; _; _; LLvar x] then ok x
    else Let: (x, _) := uncons_LLvar "zeroize_masked" les in ok x
  in
  Let _ :=
    assert
      (all (fun v => convertible v.(v_var).(vtype) (aword ws)) [:: x; y1; y2])
      (E.internal_error "zeroize_masked: bad register type" ii)
  in
  Let _ :=
    assert (v_var x == v_var y1)
      (E.internal_error
         "zeroize_masked: destination must alias first argument" ii)
  in
  Let _ :=
    assert (v_var y1 != v_var y2)
      (E.internal_error
         "zeroize_masked: arguments must be different registers" ii)
  in
  assemble_self_xor ws fg les y2.

(* [x = a if c] / [x = #BN_SEL(a, b, c)]: the condition [c] is either a bare
   flag [f] or its negation [!f]; a negated condition swaps the two sources
   so the base op [BN_SEL fg] always tests the non-negated flag [f], with
   [fg] the flag group of [f]. *)
Definition assemble_SELECT
  (les : seq lexpr)
  (res : seq rexpr) :
  cexec (seq (asm_op_msb_t * seq lexpr * seq rexpr)) :=
  Let: (a, b, c) :=
    if res is [:: a; b; Rexpr c ] then ok (a, b, c)
    else Error (E.invalid_rexprs ii)
  in
  Let: (fv, negated) :=
    match c with
    | Fvar fv => ok (fv, false)
    | Fapp1 Onot (Fvar fv) => ok (fv, true)
    | _ => Error (E.bad_select_cond ii c)
    end
  in
  Let flag :=
    o2r
      (E.internal_error "select: condition variable is not a flag" ii)
      (of_var (v_var fv) : option rflag)
  in
  let fg := bn_flag_group_of_rflag flag in
  let res' :=
    if negated then [:: b; a; Rexpr (Fvar fv) ] else [:: a; b; Rexpr (Fvar fv) ]
  in
  ok [:: ((None, BN_SEL fg), les, res') ].

Definition assemble_extra
  (eo : extra_op)
  (les : seq lexpr)
  (res : seq rexpr) :
  cexec (seq (asm_op_msb_t * seq lexpr * seq rexpr)) :=
  match eo with
  | set0 ws fg => assemble_set0 ws fg les res
  | MOV => assemble_MOV les res
  | NOT => assemble_NOT les res
  | SUBI => assemble_SUBI les res
  | ADD_LARGE_IMM => assemble_ADD_LARGE_IMM les res
  | SWAP ws fg => assemble_swap ws fg les res
  | BN_SELECT_MASKED => assemble_bn_select_masked les res
  | ZEROIZE_MASKED ws fg => assemble_zeroize_masked ws fg les res
  | SELECT => assemble_SELECT les res
  end.

End ASSEMBLE.

#[export]
Instance acc_extra :
  asm_extra register empty wide_register rflag condition acc_op extra_op :=
  { to_asm := assemble_extra; }.

(* This concise name is convenient in OCaml code. *)
Definition acc_extended_op : Type := extended_op (asm_e := acc_extra).

Definition Oacc (o : acc_op) : sopn := Oasm (BaseOp (None, o)).

End WITH_PARAMS.
