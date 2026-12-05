(* -------------------------------------------------------------------- *)
(* Introduction of the instruction [REP]: a loop that repeats a single
   operation while a register is not zero, that is
     BEGINLOOP r; JMP (fn, l1); l2: op; l1: ENDLOOP c l2
   is replaced by [REP r op].
   The pass is a total function. A window is replaced only if the
   architecture accepts it and if its two labels are defined once in the
   function and are referred to by no other instruction of the program. *)

From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq.
Require Import
  utils
  expr
  label
  arch_decl
  arch_extra.

Section REP.

Context `{asm_e : asm_extra}.

Context
  (window_ok : reg_t -> loop_cond_t -> asm_op_t' -> asm_args -> bool).

Definition rep_is_label (l : label) (i : asm_i) : bool :=
  if asmi_i i is LABEL _ l' then l' == l else false.

(* The instructions that jump to the label [l] of the function [fn]. *)
Definition rep_jumps_to (fn : funname) (l : label) (i : asm_i) : bool :=
  match asmi_i i with
  | JMP (fn', l')
  | CALL (fn', l')
  | JAL _ (fn', l') => [&& fn' == fn & l' == l]
  | _ => false
  end.

(* The instructions that refer to the label [l] of their own function. *)
Definition rep_refers_to (l : label) (i : asm_i) : bool :=
  match asmi_i i with
  | Jcc l' _
  | STORELABEL _ l'
  | ENDLOOP _ l' => l' == l
  | _ => false
  end.

(* The number of instructions of the program that refer to the label [l] of
   the function [fn], whose body is [body]. *)
Definition rep_nb_refs
  (funcs : seq (funname * asm_fundef)) (fn : funname) (body : asm_code)
  (l : label) : nat :=
  count (rep_refers_to l) body
  + sumn [seq count (rep_jumps_to fn l) (asm_fd_body f.2) | f <- funcs].

(* [once] tells which labels may be removed. *)
Fixpoint rep_c (once : label -> bool) (fn : funname) (c : asm_code) :
  asm_code :=
  match c with
  | [::] => [::]
  | i :: c' =>
    match i, c' with
    | MkAI ii (BEGINLOOP (LCReg r)),
      MkAI _ (JMP (fn', l1)) ::
      MkAI _ (LABEL InternalLabel l2) ::
      MkAI _ (AsmOp o args) ::
      MkAI _ (LABEL InternalLabel l1') ::
      MkAI _ (ENDLOOP lc l2') :: c'' =>
      if [&& fn' == fn, l1' == l1, l2' == l2, l1 != l2, once l1, once l2
            & window_ok r lc o args]
      then MkAI ii (REP r o args) :: rep_c once fn c''
      else i :: rep_c once fn c'
    | _, _ => i :: rep_c once fn c'
    end
  end.

Definition rep_fd
  (funcs : seq (funname * asm_fundef)) (fn : funname) (fd : asm_fundef) :
  asm_fundef :=
  let body := asm_fd_body fd in
  let once l :=
    [&& count (rep_is_label l) body == 1
      & rep_nb_refs funcs fn body l == 1]
  in
  {| asm_fd_align := asm_fd_align fd
   ; asm_fd_arg := asm_fd_arg fd
   ; asm_fd_body := rep_c once fn body
   ; asm_fd_res := asm_fd_res fd
   ; asm_fd_export := asm_fd_export fd
   ; asm_fd_total_stack := asm_fd_total_stack fd
   ; asm_fd_align_args := asm_fd_align_args fd
   ; asm_fd_info := asm_fd_info fd
   ; asm_fd_max_loop_depth := asm_fd_max_loop_depth fd
  |}.

Definition rep_prog (p : asm_prog) : asm_prog :=
  {| asm_globs := asm_globs p
   ; asm_glob_names := asm_glob_names p
   ; asm_funcs := [seq (f.1, rep_fd (asm_funcs p) f.1 f.2) | f <- asm_funcs p]
  |}.

End REP.
