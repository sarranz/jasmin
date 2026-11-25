From HB Require Import structures.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype seq.
From mathcomp Require Import word_ssrZ.
From Coq Require Import ZArith.
Require Import xseq utils var label iinfo_types arch_decl.

(** * Security levels *)

Variant Level := Public | Poly (s : Sv.t) | Secret.

Definition lvl_join (a b : Level) : Level :=
  match a, b with
  | Secret, _ | _, Secret => Secret
  | Public, l | l, Public => l
  | Poly s1, Poly s2 => Poly (Sv.union s1 s2)
  end.

Definition lvl_le (a b : Level) : bool :=
  match a, b with
  | Public, _ | _, Secret => true
  | Poly s1, Poly s2 => Sv.subset s1 s2
  | _, _ => false
  end.

(** * Cells *)

Variant mem_cell :=
  | MRegion (m : var) (offset size : Z)
  | MUnknown
  | MGlobal.

Definition mem_cell_beq (c1 c2 : mem_cell) : bool :=
  match c1, c2 with
  | MRegion m1 o1 s1, MRegion m2 o2 s2 => [&& m1 == m2, o1 == o2 & s1 == s2]
  | MUnknown, MUnknown | MGlobal, MGlobal => true
  | _, _ => false
  end.

Lemma mem_cell_eq_axiom : Equality.axiom mem_cell_beq.
Proof.
  case=> [m1 o1 s1||] [m2 o2 s2||] /=; try by constructor.
  by apply: (iffP and3P) => [[/eqP -> /eqP -> /eqP ->] | [-> -> ->]] //;
    rewrite !eqxx.
Qed.

HB.instance Definition _ := hasDecEq.Build mem_cell mem_cell_eq_axiom.

Section CT_TYPES.

Context {reg regx xreg rflag cond: Type}
        `{arch : arch_decl reg regx xreg rflag cond}.

Variant cell :=
  | CReg (r : reg_t) (offset size : Z)
  | CRegx (rx : regx_t) (offset size : Z)
  | CXReg (xr : xreg_t) (offset size : Z)
  | CFlag (f : rflag_t)
  | CMem (m : mem_cell).

Definition cell_beq (c1 c2 : cell) : bool :=
  match c1, c2 with
  | CReg r1 o1 s1, CReg r2 o2 s2 => [&& r1 == r2 ::>, o1 == o2 & s1 == s2]
  | CRegx rx1 o1 s1, CRegx rx2 o2 s2 => [&& rx1 == rx2 ::>, o1 == o2 & s1 == s2]
  | CXReg xr1 o1 s1, CXReg xr2 o2 s2 => [&& xr1 == xr2 ::>, o1 == o2 & s1 == s2]
  | CFlag f1, CFlag f2 => (f1 == f2 ::>)
  | CMem m1, CMem m2 => m1 == m2
  | _, _ => false
  end.

Lemma cell_eq_axiom : Equality.axiom cell_beq.
Proof.
  case=> [r1 o1 s1|r1 o1 s1|r1 o1 s1|f1|m1] [r2 o2 s2|r2 o2 s2|r2 o2 s2|f2|m2] /=;
    try by constructor.
  1-3: by apply: (iffP and3P) => [[/eqP -> /eqP -> /eqP ->] | [-> -> ->]] //;
    rewrite !eqxx.
  all: by apply: (iffP eqP) => [-> | []].
Qed.

HB.instance Definition _ := hasDecEq.Build cell cell_eq_axiom.

(** * Types and contexts *)

Inductive ty :=
  | TyLvl (l : Level)
  | TyCode (vs : seq var) (g : seq (cell * ty)).

Definition env := (seq (cell * ty)).

Definition is_public (t : ty) : bool :=
  if t is TyLvl Public then true else false.

(* A code type is below Secret. *)
Definition ty_lvl (t : ty) : Level := if t is TyLvl l then l else Secret.

(** * Subtyping *)

Definition ty_le_lvl (t u : ty) : bool :=
  match t, u with
  | _, TyLvl l => lvl_le (ty_lvl t) l
  | TyLvl _, _ => is_public t
  | _, _ => false
  end.

Fixpoint ty_le (t u : ty) {struct t} : bool := 
  match t, u with
  | TyCode xs g, TyCode xs' g' =>
    [&& xs == xs',
        all (fun '(c, tc) => if assoc g' c is Some uc then ty_ge tc uc else false) g
      & all (fun '(c, _) => c \in map fst g) g']
  | _, _ => ty_le_lvl t u
  end

with ty_ge (t u : ty) {struct t} : bool :=
  match t, u with
  | TyCode xs g, TyCode xs' g' =>
    [&& xs == xs',
        all (fun '(c, tc) => if assoc g' c is Some uc then ty_le tc uc else false) g
      & all (fun '(c, _) => c \in map fst g) g']
  | _, _ => ty_le_lvl u t
  end.

Definition env_le (E E' : env) : bool :=
  ty_le (TyCode [::] E') (TyCode [::] E).


(** * Signatures

   - [SigSubroutine xs Γ] is [∀xs. code(Γ)], the signature of a function that
     ends with a return instruction. The post is in Γ(ret_addr)
   - [SigExport xs Γpre Γpost] is [∀xs. (code(Γpre), code(Γpost))], the
     signature of an export function. *)

Variant signature :=
  | SigSubroutine (vs : seq var) (g : env)
  | SigExport (vs : seq var) (pre post : env).

(** * Annotations

   TODO: for now annotations are in the function info and the instruction info,
   which are not visible for the Rocq side, so OCaml reads them and hands them over. *)

Variant instr_annot :=
  | AnnotAccess of ii_mem_annot
  | AnnotInstantiation of ii_inst_annot.

Record fun_annot := {
  fa_frame  : seq (var * (Z * Z)); (* seq (stack_slot * (offset * size)) *)
  fa_instrs : seq (option instr_annot);
}.

Definition prog_annot := seq (funname * fun_annot).

(** * Oracle. *)

Record fun_oracle := {
  fo_sig    : signature;
  fo_labels : seq (label * env); (* the env at each reachable label *)
  fo_tausf  : seq (label * Mvar.t Level);
    (* for each call to a function f, the types tau_f on which the function
       signature is instantiated with Sig(f)[tau_f] *)
}.

Definition prog_oracle := seq (funname * fun_oracle).

End CT_TYPES.
