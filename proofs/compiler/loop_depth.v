(* ** Nesting depth of [repeat] loops
 * -------------------------------------------------------------------- *)

(* The depth bounds the number of loop counters that are alive at the same time
   during an execution, which is what a hardware loop stack must be able to
   hold. *)

From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq.
From Coq Require Import ZArith.
Require Import expr.

Local Open Scope Z_scope.

Section LOOP_DEPTH.

Context {asm_op : Type} {asmop : asmOp asm_op}.

Section COMMAND.

(* The depth of a function that is called. *)
Context (callee_depth : funname -> Z).

(* [d] is the depth already found in the previous instructions. A [repeat]
   loop is one level deeper than its body; a [for] loop over a range is not a
   loop of the back end and adds no level. *)
Fixpoint loop_depth_i_rec (d : Z) (i : instr_r) : Z :=
  match i with
  | Cassgn _ _ _ _ | Copn _ _ _ _ | Cassert _ => d
  | Csyscall _ _ _ => d (* TODO the syscall can overflow the buffer itself.
                           We should attach a precondition for syscalls. *)
  | Cif _ c1 c2 => foldl loop_depth_I_rec (foldl loop_depth_I_rec d c2) c1
  | Cfor (FIrange _ _ _ _) c => foldl loop_depth_I_rec d c
  | Cfor (FIrepeat _) c => Z.max d (foldl loop_depth_I_rec 0 c + 1)
  | Cwhile _ c _ _ c' => foldl loop_depth_I_rec (foldl loop_depth_I_rec d c') c
  | Ccall _ fn _ => Z.max d (callee_depth fn)
  end
with loop_depth_I_rec (d : Z) (i : instr) : Z :=
  match i with
  | MkI _ i => loop_depth_i_rec d i
  end.

Definition loop_depth_i := loop_depth_i_rec 0.

Definition loop_depth_I := loop_depth_I_rec 0.

Definition loop_depth_c_rec := foldl loop_depth_I_rec.

Definition loop_depth_c := loop_depth_c_rec 0.

End COMMAND.

Context {pT : progT}.

(* The depth of the function [fn] of [funcs]. The functions are listed in an
   order such that a function only calls the functions that come before it, so
   there are at most [size funcs] nested calls and that many levels of fuel are
   enough. *)
Fixpoint loop_depth_fuel (funcs : fun_decls) (fuel : nat) (fn : funname)
    {struct fuel} : Z :=
  if fuel is S fuel' then
    if get_fundef funcs fn is Some fd then
      loop_depth_c (loop_depth_fuel funcs fuel') (f_body fd)
    else 0
  else 0.

Definition loop_depth (funcs : fun_decls) (fn : funname) : Z :=
  loop_depth_fuel funcs (size funcs) fn.

End LOOP_DEPTH.
