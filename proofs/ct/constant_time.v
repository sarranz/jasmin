From ITree Require Import Basics ITree ITreeFacts.

From mathcomp Require Import ssreflect ssrfun ssrbool ssrnat eqtype seq.

Require Import
  utils
  syscall syscall_sem
  var
  arch_decl
  arch_sem.

Variant ObsEvent : Type -> Type :=
| Eobs : observation -> ObsEvent unit.

Section SEM.

Context
  {syscall_state : Type}
  {sc_sem : syscall_sem syscall_state}
  `{asm_d : asm}
  {call_conv : calling_convention}
  {asm_scsem : asm_syscall_sem}.

Section ITREE.

Context
  {E E0}
  {wE : with_Error E E0}
  {wO : ObsEvent -< E}.

Local Notation continue_loop s := (ret (inl s)).
Local Notation exit_loop s := (ret (inr s)).

Import MonadNotation.
Local Open Scope monad_scope.

Definition trigger_obs (os : seq observation) : itree E unit :=
  foldr (fun o t => trigger (Eobs o);; t) (Ret tt) os.

Definition ifetch_and_eval (p : asm_prog) (s : asm_state) : itree E asm_state :=
  '(s, os) <- iresult (fetch_and_eval p s);;
  trigger_obs os;;
  Ret s.

Definition iasmsem_body (p : asm_prog) (endpc : funname * nat) (s : asm_state) :=
  if endpc == (s.(asm_f), s.(asm_ip)) then exit_loop s
  else
    s <- ifetch_and_eval p s;;
    continue_loop s.

Definition iasmsem (p : asm_prog) (endpc : funname * nat) (s : asm_state) :=
  ITree.iter (iasmsem_body p endpc) s.

Definition iasmsem_exportcall (p : asm_prog) (fn : funname) (m : asmmem) :=
  fd <- ioget ErrType (get_fundef (asm_funcs p) fn);;
  _ <- iresult (assert (asm_fd_export fd) ErrSemUndef);;
  _ <- iresult (assert (check_call_conv fd) ErrSemUndef);;
  let s := {| asm_m := m
            ; asm_f := fn
            ; asm_c := asm_fd_body fd
            ; asm_ip := 0
           |} in
  s' <- iasmsem p (fn, size (asm_fd_body fd)) s;;
  let m' := s'.(asm_m) in
  _ <- iresult
         (assert (all (fun x => preserved_registerb x m m') callee_saved) ErrSemUndef);;
  Ret m'.

End ITREE.

Fixpoint collect {X} (n : nat) (t : itree (ErrEvent +' ObsEvent) X) : seq observation :=
  match n with
  | 0 => [::]
  | S n =>
    match observe t with
    | RetF _ => [::]
    | TauF t' => collect n t'
    | VisF _ (inl1 _) _ => [::]
    | VisF _ (inr1 e) k =>
      match e in ObsEvent T return (T -> _) -> _ with
      | Eobs o => fun k => o :: collect n (k tt)
      end k
    end
  end.


Definition constant_time (proj : funname -> asmmem -> asmmem) (Q : asm_prog) : Prop :=
  forall fn, exists L : asmmem -> nat -> seq observation,
    forall (m : asmmem) (n : nat),
      let o := collect n (iasmsem_exportcall Q fn m) in
      o = take (size o) (L (proj fn m) n).

End SEM.
