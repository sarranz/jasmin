From mathcomp Require Import ssreflect ssrfun ssrbool eqtype.
From Coq Require Import Utf8.
Require Import expr.

(* Expressions without memory accesses *)
Inductive fexpr :=
| Fconst of Z
| Fvar of var_i
| Fapp1 of sop1 & fexpr
| Fapp2 of sop2 & fexpr & fexpr
| Fif of fexpr & fexpr & fexpr.

(* --------------------------------------------------------------------------- *)
Definition fconst (ws: wsize) (z: Z) : fexpr :=
  Fapp1 (Oword_of_int ws) (Fconst z).

Definition fadd (ws : wsize) :=
  Fapp2 (Oadd (Op_w ws)).

Definition faddv ws x := fadd ws (Fvar x).

(* The 16-bit halves of a [ws]-sized expression, zero-extended back to [ws]. *)
Definition flo16 (ws : wsize) (e : fexpr) : fexpr :=
  Fapp1 (Ozeroext ws U16) (Fapp1 (Ozeroext U16 ws) e).

Definition fhi16 (ws : wsize) (e : fexpr) : fexpr :=
  flo16 ws (Fapp2 (Olsr ws) e (fconst U8 16)).

(* The canonical test that the [ws]-sized variable [x] is not zero. *)
Definition fnonzero (ws : wsize) (x : var_i) : fexpr :=
  Fapp2 (Oneq (Op_w ws)) (Fvar x) (fconst ws 0).

(* Syntactic equality of expressions. The variables are compared by name and
   type, the information they carry is ignored. *)
Fixpoint fexpr_beq (e1 e2 : fexpr) : bool :=
  match e1, e2 with
  | Fconst z1, Fconst z2 => Z.eqb z1 z2
  | Fvar x1, Fvar x2 => v_var x1 == v_var x2
  | Fapp1 o1 f1, Fapp1 o2 f2 => [&& o1 == o2 & fexpr_beq f1 f2]
  | Fapp2 o1 f11 f12, Fapp2 o2 f21 f22 =>
    [&& o1 == o2, fexpr_beq f11 f21 & fexpr_beq f12 f22]
  | Fif f11 f12 f13, Fif f21 f22 f23 =>
    [&& fexpr_beq f11 f21, fexpr_beq f12 f22 & fexpr_beq f13 f23]
  | _, _ => false
  end.

(* --------------------------------------------------------------------------- *)
(* Right-expressions *)
Variant rexpr :=
  | Load of aligned & wsize & fexpr
  | Rexpr of fexpr.

(* Left-expressions *)
Variant lexpr :=
  | Store of aligned & wsize & fexpr
  | LLvar of var_i.

Notation rexprs := (seq rexpr).
Notation lexprs := (seq lexpr).

(* -------------------------------------------------------------------------- *)
Fixpoint fexpr_of_pexpr (e: pexpr) : option fexpr :=
  match e with
  | Pconst z => Some (Fconst z)
  | Pvar {| gs := Slocal ; gv := x |} => Some (Fvar x)
  | Papp1 op a => omap (Fapp1 op) (fexpr_of_pexpr a)
  | Papp2 op a b =>
      obind (λ a,
          omap (Fapp2 op a) (fexpr_of_pexpr b)
        ) (fexpr_of_pexpr a)
  | Pif abool a b c =>
      obind (λ a,
      obind (λ b,
        omap (Fif a b) (fexpr_of_pexpr c))
        (fexpr_of_pexpr b))
        (fexpr_of_pexpr a)
  | _ => None
  end.

Definition rexpr_of_pexpr (e: pexpr) : option rexpr :=
  if e is Pload al ws e then omap (Load al ws) (fexpr_of_pexpr e) else omap Rexpr (fexpr_of_pexpr e).

Definition lexpr_of_lval (e: lval) : option lexpr :=
  match e with
  | Lvar x => Some (LLvar x)
  | Lmem al ws _ e =>
      omap (Store al ws) (fexpr_of_pexpr e)
  | _ => None
  end.

(* -------------------------------------------------------------------------- *)
Fixpoint free_vars_rec (s: Sv.t) (e: fexpr) : Sv.t :=
  match e with
  | Fconst _ => s
  | Fvar x => Sv.add x s
  | Fapp1 _ f => free_vars_rec s f
  | Fapp2 _ f1 f2 => free_vars_rec (free_vars_rec s f1) f2
  | Fif f1 f2 f3 => free_vars_rec (free_vars_rec (free_vars_rec s f1) f2) f3
  end.

Definition free_vars (e: fexpr) : Sv.t :=
  free_vars_rec Sv.empty e.

Definition free_vars_r (r:rexpr) : Sv.t :=
  match r with
  | Load _ _ e | Rexpr e => free_vars e
  end.

Definition rvar (x : var_i) : rexpr := Rexpr (Fvar x).
Definition rconst (ws : wsize) (z : Z) : rexpr := Rexpr (fconst ws z).

(* Non-empty lists whose head is built with a given constructor: the children
   are the ones of the head, and the tail. *)
Definition is_cons_LLvar (les : seq lexpr) : option (var_i * seq lexpr) :=
  if les is LLvar x :: les' then Some (x, les') else None.

Definition is_cons_rvar (res : seq rexpr) : option (var_i * seq rexpr) :=
  if res is Rexpr (Fvar x) :: res' then Some (x, res') else None.

(* A constant of any word size. *)
Definition is_cons_rwconst (res : seq rexpr) : option (Z * seq rexpr) :=
  if res is Rexpr (Fapp1 (Oword_of_int _) (Fconst imm)) :: res'
  then Some (imm, res')
  else None.
Definition lstore {_ : PointerData} al ws x z :=
   Store al ws (Fapp2 (Oadd (Op_w Uptr)) (Fvar x) (fconst Uptr z)).
