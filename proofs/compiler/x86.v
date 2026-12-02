From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssralg.
Require Import sem_type word arch_decl x86_decl x86_instr_decl.

Definition x86_eval_cond (get : rflag -> result error bool) (c : condt) :=
  match c with
  | O_ct   => get OF
  | NO_ct  => Let b := get OF in ok (~~ b)
  | B_ct   => get CF
  | NB_ct  => Let b := get CF in ok (~~ b)
  | E_ct   => get ZF
  | NE_ct  => Let b := get ZF in ok (~~ b)
  | S_ct   => get SF
  | NS_ct  => Let b := get SF in ok (~~ b)
  | P_ct   => get PF
  | NP_ct  => Let b := get PF in ok (~~ b)

  | BE_ct =>
      Let cf := get CF in
      Let zf := get ZF in ok (cf || zf)

  | NBE_ct =>
      Let cf := get CF in
      Let zf := get ZF in ok (~~ cf && ~~ zf)

  | L_ct =>
      Let sf  := get SF in
      Let of_ := get OF in ok (sf != of_)

  | NL_ct =>
      Let sf  := get SF in
      Let of_ := get OF in ok (sf == of_)

  | LE_ct =>
      Let zf  := get ZF in
      Let sf  := get SF in
      Let of_ := get OF in ok (zf || (sf != of_))

  | NLE_ct =>
      Let zf  := get ZF in
      Let sf  := get SF in
      Let of_ := get OF in ok (~~ zf && (sf == of_))
  end.

(* The loop goes on while RCX, which has just received the decremented count,
   is nonzero. *)
Definition x86_eval_loop_cond
  (regs : register -> word x86_reg_size) (get : rflag -> result error bool)
  (k : word x86_reg_size) (c : x86_loop_cond) : result error bool :=
  match c with
  | LoopCond_RCX_nz => ok (regs RCX != 0%R)
  end.

Definition x86_loop_cond_commit (c : x86_loop_cond) : option register :=
  match c with
  | LoopCond_RCX_nz => Some RCX
  end.

#[global]
Instance x86 : asm register register_ext xmm_register rflag condt x86_op :=
  {| eval_cond := fun _ => x86_eval_cond
   ; eval_loop_cond := x86_eval_loop_cond
   ; loop_cond_commit := x86_loop_cond_commit |}.
