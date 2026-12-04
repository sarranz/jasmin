Require Import
  expr
  fexpr
  label
  linear
  linear_util
  stack_zero_strategy
  arch_decl
  arch_extra
  x86_decl
  x86_extra
  x86_instr_decl.
Require Import compiler_util.

Section STACK_ZEROIZATION.

Context {atoI : arch_toIdent}.

Let vflags := map (fun f => mk_var_i (to_var f)) [:: OF; CF; SF; PF; ZF ].
Let flags_lexprs := map LLvar vflags.

Section RSP.

Context (rspn : Ident.ident).
Let rspi := vid rspn.

Let vlocal {t T} {_ : ToString t T} {_ : ToIdent T} (x : T) : gvar :=
  mk_lvar (mk_var_i (to_var x)).
(* TODO: the gvar versions are not used, we should define only the var_i *)
Let tmp : gvar := vlocal RSI.
Let off : gvar := vlocal RDI.
Let vlr : gvar := vlocal XMM2.

Let rsp : gvar := mk_lvar rspi.
Let zf : gvar := vlocal ZF.
Let tmpi : var_i := gv tmp.
Let offi : var_i := gv off.
Let vlri : var_i := gv vlr.
Let zfi : var_i := gv zf.

Notation rvar v := (Rexpr (Fvar v)) (only parsing).
Notation rconst ws imm := (Rexpr (fconst ws imm)) (only parsing).

Definition loop_small_cmd (lbl : label) ws_align ws (stk_max : Z) : lcmd :=
  (* tmp = rsp; *)
  let i0 := Lopn [:: LLvar tmpi ] (Ox86 (MOV U64)) [:: rvar rspi ] in

  (* rsp &= - (wsize_size ws_align); *)
  let i1 :=
    Lopn
      (flags_lexprs ++ [:: LLvar rspi ])
      (Ox86 (AND U64))
      [:: rvar rspi; rconst U64 (- wsize_size ws_align) ]
  in

  (* rsp -= stk_max *)
  let i2 :=
    Lopn
      (flags_lexprs ++ [:: LLvar rspi ])
      (Ox86 (SUB U64))
      [:: rvar rspi; rconst U64 stk_max ]
  in

  (* off = stk_max; *)
  let i3 :=
    Lopn
      [:: LLvar offi ]
      (Ox86 (MOV U64))
      [:: rconst U64 stk_max ]
  in

  (* l1: *)
  let i4 := Llabel InternalLabel lbl in

  (* ?{zf}, off = #SUB(off, wsize_size ws); *)
  let i5 :=
    Lopn
      (flags_lexprs ++ [:: LLvar offi ])
      (Ox86 (SUB U64))
      [:: rvar offi; rconst U64 (wsize_size ws) ]
  in

  (* (ws)[rsp + off] = 0; *)
  let i6 :=
    Lopn [:: Store Aligned ws (faddv Uptr rspi (Fvar offi)) ] (Ox86 (MOV ws)) [:: rconst ws 0 ]
  in

  (* if (!zf) goto l1 *)
  let i7 := Lcond (Fapp1 Onot (Fvar zfi)) lbl in

  (* rsp = tmp *)
  let i8 :=
    Lopn [:: LLvar rspi ] (Ox86 (MOV U64)) [:: rvar tmpi ] in

  map (MkLI dummy_instr_info) [:: i0; i1; i2; i3; i4; i5; i6; i7; i8 ].

Definition loop_small_vars :=
  sv_of_list v_var [:: tmpi, offi & vflags].

(* FIXME: Is this comment still true?
   we read rsp first, so that we are sure that we don't modify it ; otherwise,
   we would have to add hypotheses like rsp <> XMM2 *)
Definition loop_large_cmd (lbl : label) ws_align ws (stk_max : Z) : lcmd :=
  (* tmp = rsp; *)
  let i0 := Lopn [:: LLvar tmpi ] (Ox86 (MOV U64)) [:: rvar rspi ] in

  (* ymm = #set0_ws(); *)
  let i1 := Lopn [:: LLvar vlri ] (Oasm (ExtOp (Oset0 ws))) [::] in

  (* rsp &= - (wsize_size ws_align); *)
  let i2 :=
    Lopn
      (flags_lexprs ++ [:: LLvar rspi ])
      (Ox86 (AND U64))
      [:: rvar rspi; rconst U64 (- wsize_size ws_align) ]
  in

  (* rsp -= stk_max *)
  let i3 :=
    Lopn
      (flags_lexprs ++ [:: LLvar rspi ])
      (Ox86 (SUB U64))
      [:: rvar rspi; rconst U64 stk_max ]
  in

  (* off = stk_max; *)
  let i4 :=
    Lopn [:: LLvar offi ] (Ox86 (MOV U64)) [:: rconst U64 stk_max ]
  in

  (* l1: *)
  let i5 := Llabel InternalLabel lbl in

  (* ?{zf}, off = #SUB(off, wsize_size ws); *)
  let i6 :=
    Lopn
      (flags_lexprs ++ [:: LLvar offi ])
      (Ox86 (SUB U64))
      [:: rvar offi; rconst U64 (wsize_size ws) ]
  in

  (* (ws)[rsp + off] = ymm; *)
  let i7 :=
    Lopn [:: Store Aligned ws (faddv Uptr rspi (Fvar offi)) ] (Ox86 (VMOVDQU ws)) [:: rvar vlri ]
  in

  (* if (!zf) goto l1 *)
  let i8 := Lcond (Fapp1 Onot (Fvar zfi)) lbl in

  (* rsp = tmp *)
  let i9 :=
    Lopn [:: LLvar rspi ] (Ox86 (MOV U64)) [:: rvar tmpi ] in

  map (MkLI dummy_instr_info) [:: i0; i1; i2; i3; i4; i5; i6; i7; i8; i9 ].

Definition loop_large_vars :=
  sv_of_list v_var [:: vlri, tmpi, offi & vflags].

Definition x86_stack_zero_loop lbl ws_align ws stk_max :=
  if (ws <= U64)%CMP then
    (loop_small_cmd lbl ws_align ws stk_max, loop_small_vars)
  else
    (loop_large_cmd lbl ws_align ws stk_max, loop_large_vars).

(* FIXME: is the LFENCE added at the right place? *)
Definition x86_stack_zero_loopSCT lbl ws_align ws stk_max :=
  let (cmd, vars) := x86_stack_zero_loop lbl ws_align ws stk_max in
  (cmd ++ [:: MkLI dummy_instr_info (Lopn [::] (Ox86 LFENCE) [::])], vars).

Definition unrolled_small_cmd ws_align ws (stk_max : Z) : lcmd :=
  (* tmp = rsp; *)
  let i0 := Lopn [:: LLvar tmpi ] (Ox86 (MOV U64)) [:: rvar rspi ] in

  (* rsp &= - (wsize_size ws_align); *)
  let i1 :=
    Lopn
      (flags_lexprs ++ [:: LLvar rspi ])
      (Ox86 (AND U64))
      [:: rvar rspi; rconst U64 (- wsize_size ws_align) ]
  in

  (* rsp -= stk_max *)
  let i2 :=
    Lopn
      (flags_lexprs ++ [:: LLvar rspi ])
      (Ox86 (SUB U64))
      [:: rvar rspi; rconst U64 stk_max ]
  in

  (* (ws)[rsp + off] = 0; *)
  let f off :=
    Lopn
      [:: Store Aligned ws (faddv Uptr rspi (fconst U64 off)) ]
      (Ox86 (MOV ws))
      [:: rconst ws 0 ]
  in

  let offs := map (fun x => x * wsize_size ws)%Z (rev (ziota 0 (stk_max / wsize_size ws))) in

  (* rsp = tmp *)
  let i3 :=
    Lopn [:: LLvar rspi ] (Ox86 (MOV U64)) [:: rvar tmpi ] in

  map (MkLI dummy_instr_info) [:: i0, i1, i2 & map f offs ++ [:: i3]].

Definition unrolled_small_vars :=
  sv_of_list v_var [:: tmpi & vflags].

Definition unrolled_large_cmd ws_align ws (stk_max : Z) : lcmd :=
  (* tmp = rsp; *)
  let i0 := Lopn [:: LLvar tmpi ] (Ox86 (MOV U64)) [:: rvar rspi ] in

  (* ymm = #set0_ws(); *)
  let i1 := Lopn [:: LLvar vlri ] (Oasm (ExtOp (Oset0 ws))) [::] in

  (* rsp &= - (wsize_size ws_align); *)
  let i2 :=
    Lopn
      (flags_lexprs ++ [:: LLvar rspi ])
      (Ox86 (AND U64))
      [:: rvar rspi; rconst U64 (- wsize_size ws_align) ]
  in

  (* rsp -= stk_max *)
  let i3 :=
    Lopn
      (flags_lexprs ++ [:: LLvar rspi ])
      (Ox86 (SUB U64))
      [:: rvar rspi; rconst U64 stk_max ]
  in

  (* (ws)[rsp + off] = ymm; *)
  let f off :=
    Lopn
      [:: Store Aligned ws (faddv Uptr rspi (fconst U64 off)) ]
      (Ox86 (VMOVDQU ws))
      [:: rvar vlri ]
  in

  let offs := map (fun x => x * wsize_size ws)%Z (rev (ziota 0 (stk_max / wsize_size ws))) in

  (* rsp = tmp *)
  let i4 :=
    Lopn [:: LLvar rspi ] (Ox86 (MOV U64)) [:: rvar tmpi ] in

  map (MkLI dummy_instr_info) [:: i0, i1, i2, i3 & map f offs ++ [:: i4]].

Definition unrolled_large_vars :=
  sv_of_list v_var [:: vlri, tmpi & vflags].

Let acci : var_i := mk_var_i (to_var RAX).
Let cnti : var_i := mk_var_i (to_var RCX).
Let savi : var_i := mk_var_i (to_var R8).

(* [rax] is the register of the string instruction. It is read (and saved in
   [sav]) only if it is a result of the function: otherwise it may be undefined
   and the zeroization must not read it. *)
Definition hwloop_saves_rax (res : seq var_i) : bool :=
  Sv.mem (v_var acci) (sv_of_list v_var res).

Definition hwloop_cmd
  (fn : funname)
  (lbl : label)
  ws_align
  ws
  (stk_max : Z)
  (res : seq var_i) :
  lcmd :=
  let l1 := lbl in
  let l2 := next_lbl l1 in
  (* tmp = rsp; *)
  let i0 := Lopn [:: LLvar tmpi ] (Ox86 (MOV U64)) [:: rvar rspi ] in

  (* sav = rax; (only if [rax] is a result) *)
  let i1 := Lopn [:: LLvar savi ] (Ox86 (MOV U64)) [:: rvar acci ] in

  (* rsp &= - (wsize_size ws_align); *)
  let i2 :=
    Lopn
      (flags_lexprs ++ [:: LLvar rspi ])
      (Ox86 (AND U64))
      [:: rvar rspi; rconst U64 (- wsize_size ws_align) ]
  in

  (* rsp -= stk_max *)
  let i3 :=
    Lopn
      (flags_lexprs ++ [:: LLvar rspi ])
      (Ox86 (SUB U64))
      [:: rvar rspi; rconst U64 stk_max ]
  in

  (* off = rsp; *)
  let i4 := Lopn [:: LLvar offi ] (Ox86 (MOV U64)) [:: rvar rspi ] in

  (* cnt = stk_max / wsize_size ws; *)
  let i5 :=
    Lopn
      [:: LLvar cnti ]
      (Ox86 (MOV U64))
      [:: rconst U64 (stk_max / wsize_size ws) ]
  in

  (* rax = 0; *)
  let i6 := Lopn [:: LLvar acci ] (Ox86 (MOV U64)) [:: rconst U64 0 ] in

  (* loop cnt { *)
  let i7 := Lloop_begin (Fvar cnti) in

  (* the loop is entered by a jump to its end, as the loops of the
     linearization are: goto l1; l2: *)
  let i8 := Lgoto (fn, l1) in
  let i9 := Llabel InternalLabel l2 in

  (* (ws)[off], off = #STOS_ws(rax, off); *)
  let i10 :=
    Lopn
      [:: Store Aligned ws (Fvar offi); LLvar offi ]
      (Ox86 (STOS ws))
      [:: rvar acci; rvar offi ]
  in

  (* l1: } *)
  let i11 := Llabel InternalLabel l1 in
  let i12 := Lloop_end true (cnti, fnonzero Uptr cnti) l2 in

  (* rax = sav; (only if [rax] is a result) *)
  let i13 := Lopn [:: LLvar acci ] (Ox86 (MOV U64)) [:: rvar savi ] in

  (* rsp = tmp *)
  let i14 := Lopn [:: LLvar rspi ] (Ox86 (MOV U64)) [:: rvar tmpi ] in

  let save := if hwloop_saves_rax res then [:: i1 ] else [::] in
  let restore := if hwloop_saves_rax res then [:: i13 ] else [::] in

  map
    (MkLI dummy_instr_info)
    ([:: i0 ] ++ save
      ++ [:: i2; i3; i4; i5; i6; i7; i8; i9; i10; i11; i12 ]
      ++ restore ++ [:: i14 ]).

(* If [rax] is a result of the function, it is saved in [sav] and restored, so
   it is not written ([sav] is). Otherwise it is clobbered and [sav] is not
   used. *)
Definition hwloop_vars (res : seq var_i) :=
  if hwloop_saves_rax res then
    sv_of_list v_var [:: tmpi, offi, cnti, savi & vflags]
  else
    sv_of_list v_var [:: tmpi, offi, cnti, acci & vflags].

Definition x86_stack_zero_unrolled ws_align ws stk_max :=
  if (ws <= U64)%CMP then
    (unrolled_small_cmd ws_align ws stk_max, unrolled_small_vars)
  else
    (unrolled_large_cmd ws_align ws stk_max, unrolled_large_vars).

(* There is no vector form of [stos]. *)
Definition x86_stack_zero_hwloop fn lbl ws_align ws stk_max res :
  cexec (lcmd * Sv.t) :=
  let msg :=
    "The clear step of the hwloop strategy must be at most u64"%string
  in
  let err :=
    {|
      pel_msg := compiler_util.pp_s msg;
      pel_fn := None;
      pel_fi := None;
      pel_ii := None;
      pel_vi := None;
      pel_pass := Some "stack zeroization"%string;
      pel_internal := false;
    |}
  in
  Let _ := assert (ws <= U64)%CMP err in
  ok (hwloop_cmd fn lbl ws_align ws stk_max res, hwloop_vars res).

End RSP.

Definition x86_stack_zero_cmd
  (szs : stack_zero_strategy)
  rspn
  (lbl : label)
  ws_align
  ws
  (stk_max : Z)
  (res : seq var_i)
  (fn : funname) :
  cexec (lcmd * Sv.t) :=
  match szs with
  | SZSloop => ok (x86_stack_zero_loop rspn lbl ws_align ws stk_max)
  | SZSloopSCT => ok (x86_stack_zero_loopSCT rspn lbl ws_align ws stk_max)
  | SZSunrolled => ok (x86_stack_zero_unrolled rspn ws_align ws stk_max)
  | SZShwloop => x86_stack_zero_hwloop rspn fn lbl ws_align ws stk_max res
  end.

End STACK_ZEROIZATION.
