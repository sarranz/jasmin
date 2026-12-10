From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq.
From mathcomp Require Import fintype finfun ssralg.
From Coq Require Import Lia.
From Paco Require Import paco.
From ITree Require Import
  ITree
  ITreeFacts
  Basics.HeterogeneousRelations.
Require Import
  utils
  expr
  label
  memory_model
  syscall_sem
  arch_decl
  arch_extra
  arch_sem
  asm_rep
  oseq
  while
  xrutt
  xrutt_facts
  core_logics.

Section PROOF.

Context
  {syscall_state : Type}
  {sc_sem : syscall_sem syscall_state}
  `{asm_e : asm_extra}
  {call_conv : calling_convention}
  {asm_scsem : asm_syscall_sem}
  {vregs : veneer_regs_info}
  {avs : asm_veneer_sem}
  {lbll : label_layout}.

Section SCAN.

Context
  (window_ok : reg_t -> loop_cond_t -> asm_op_t' -> asm_args -> bool).

(* The window at the head of a command, if the pass replaces it: the
   instruction that replaces it and the rest of the command. *)
Definition rep_win
  (once : label -> bool) (fn : funname) (c : asm_code) :
  option (asm_i * asm_code) :=
  match c with
  | MkAI ii (BEGINLOOP (LCReg r)) ::
    MkAI _ (JMP (fn', l1)) ::
    MkAI _ (LABEL InternalLabel l2) ::
    MkAI _ (AsmOp o args) ::
    MkAI _ (LABEL InternalLabel l1') ::
    MkAI _ (ENDLOOP lc l2') :: c'' =>
    if [&& fn' == fn, l1' == l1, l2' == l2, l1 != l2, once l1, once l2
          & window_ok r lc o args]
    then Some (MkAI ii (REP r o args), c'')
    else None
  | _ => None
  end.

Lemma rep_c_cons once fn i c :
  rep_c window_ok once fn (i :: c) =
    if rep_win once fn (i :: c) is Some (j, c'')
    then j :: rep_c window_ok once fn c''
    else i :: rep_c window_ok once fn c.
Proof.
  case: i => ii [] //= l.
  case: l => //= r.
  case: c => //= -[? []] //= [fn' l1] c.
  case: c => //= -[? []] //= [] // l2 c.
  case: c => //= -[? []] //= o args c.
  case: c => //= -[? []] //= [] // l1' c.
  case: c => //= -[? []] //= lc l2' c.
  by case: ifP.
Qed.

(* The six instructions of a window. *)
Definition rep_window
  fn ii r lc o args l1 l2 ii1 ii2 ii3 ii4 ii5 : asm_code :=
  [:: MkAI ii (BEGINLOOP (LCReg r))
    ; MkAI ii1 (JMP (fn, l1))
    ; MkAI ii2 (LABEL InternalLabel l2)
    ; MkAI ii3 (AsmOp o args)
    ; MkAI ii4 (LABEL InternalLabel l1)
    ; MkAI ii5 (ENDLOOP lc l2) ].

Lemma rep_winP once fn c j c'' :
  rep_win once fn c = Some (j, c'') ->
  exists ii r lc o args l1 l2 ii1 ii2 ii3 ii4 ii5,
    [/\ c = rep_window fn ii r lc o args l1 l2 ii1 ii2 ii3 ii4 ii5 ++ c''
      , j = MkAI ii (REP r o args)
      , [&& once l1, once l2, l1 != l2 & window_ok r lc o args]
      & True].
Proof.
  case: c => // -[ii []] // [] // r c.
  case: c => // -[ii1 []] // [fn' l1] c.
  case: c => // -[ii2 []] // [] // l2 c.
  case: c => // -[ii3 []] // o args c.
  case: c => // -[ii4 []] // [] // l1' c.
  case: c => // -[ii5 []] // lc l2' c' /=.
  case: ifP => // /andP [/eqP ?] /andP [/eqP ?] /andP [/eqP ?]
    /andP [h1] /andP [h2] /andP [h3 h4] [<- <-]; subst.
  do 12 eexists; split => //.
  by rewrite h1 h2 h3 h4.
Qed.

Lemma rep_winE once fn ii r lc o args l1 l2 ii1 ii2 ii3 ii4 ii5 d :
  [&& once l1, once l2, l1 != l2 & window_ok r lc o args] ->
  rep_win once fn
    (rep_window fn ii r lc o args l1 l2 ii1 ii2 ii3 ii4 ii5 ++ d) =
  Some (MkAI ii (REP r o args), d).
Proof.
  move=> /and4P [h1 h2 h3 h4].
  by rewrite /rep_win /rep_window /= !eqxx h1 h2 h3 h4.
Qed.

Lemma size_rep_window fn ii r lc o args l1 l2 ii1 ii2 ii3 ii4 ii5 :
  size (rep_window fn ii r lc o args l1 l2 ii1 ii2 ii3 ii4 ii5) = 6.
Proof. by []. Qed.

Lemma drop_rep_window
  fn ii r lc o args l1 l2 ii1 ii2 ii3 ii4 ii5 d :
  drop 6 (rep_window fn ii r lc o args l1 l2 ii1 ii2 ii3 ii4 ii5 ++ d) = d.
Proof. by rewrite /rep_window /= drop0. Qed.

Lemma take_rep_window
  fn ii r lc o args l1 l2 ii1 ii2 ii3 ii4 ii5 d :
  take 6 (rep_window fn ii r lc o args l1 l2 ii1 ii2 ii3 ii4 ii5 ++ d) =
  rep_window fn ii r lc o args l1 l2 ii1 ii2 ii3 ii4 ii5.
Proof. by rewrite take_size_cat // /rep_window. Qed.

Lemma rep_win_size once fn c j c'' :
  rep_win once fn c = Some (j, c'') ->
  size c = size c'' + 6.
Proof.
  move=> /rep_winP
    [ii [r [lc [o [args [l1 [l2 [ii1 [ii2 [ii3 [ii4 [ii5]]]]]]]]]]]]
    [-> _ _ _].
  by rewrite size_cat addnC.
Qed.

Lemma rep_c_nil once fn : rep_c window_ok once fn [::] = [::].
Proof. by []. Qed.

Lemma rep_c_plain once fn i c :
  rep_win once fn (i :: c) = None ->
  rep_c window_ok once fn (i :: c) = i :: rep_c window_ok once fn c.
Proof. by rewrite rep_c_cons => ->. Qed.

Lemma rep_c_win once fn c j c'' :
  rep_win once fn c = Some (j, c'') ->
  rep_c window_ok once fn c = j :: rep_c window_ok once fn c''.
Proof.
  case: c => [|i c] //.
  by rewrite rep_c_cons => ->.
Qed.

Lemma rep_c_nil_inv once fn c :
  rep_c window_ok once fn c = [::] -> c = [::].
Proof.
  case: c => // i c; rewrite rep_c_cons.
  by case: rep_win => [[j c'']|].
Qed.

(* A position of the command that is not inside a window the pass
   replaces. *)
Inductive rep_pos once fn (body : asm_code) : nat -> Prop :=
| RP0 : rep_pos 0
| RPP n :
    rep_pos n ->
    n < size body ->
    rep_win once fn (drop n body) = None ->
    rep_pos n.+1
| RPW n j c'' :
    rep_pos n ->
    rep_win once fn (drop n body) = Some (j, c'') ->
    rep_pos (n + 6).

Arguments RP0 {once fn body}.

Lemma rep_pos_le once fn body n :
  rep_pos once fn body n -> n <= size body.
Proof.
  elim => [|n' _ ih hlt _|n' j c'' _ ih hw] //.
  have := rep_win_size hw; rewrite size_drop => h.
  move: ih => /leP ih; apply/leP.
  rewrite /subn /addn /= in h |- *.
  by lia.
Qed.

Lemma rep_pos_zip once fn body n :
  rep_pos once fn body n ->
  exists pre_t,
    [/\ rep_c window_ok once fn body =
          pre_t ++ rep_c window_ok once fn (drop n body)
      & forall l,
          has (is_label l) pre_t -> has (is_label l) (take n body)].
Proof.
  elim => [|n' _ [pre_t [h1 h2]] hlt hw|n' j c'' _ [pre_t [h1 h2]] hw].
  + by exists [::]; rewrite drop0.
  + set x0 := MkAI dummy_instr_info ALIGN.
    exists (rcons pre_t (nth x0 body n')); split.
    + rewrite h1 (drop_nth x0 hlt) rep_c_plain; last first.
      + by rewrite -(drop_nth x0 hlt).
      by rewrite cat_rcons.
    move=> l; rewrite (take_nth x0 hlt) !has_rcons => /orP [hh|hh]; apply/orP.
    + by left.
    by right; apply: h2 hh.
  have hw' := hw.
  case/rep_winP: hw' =>
    ii [r [lc [o [args [l1 [l2 [ii1 [ii2 [ii3 [ii4 [ii5
    [hc hj _ _]]]]]]]]]]]]; subst j.
  have hd : drop (n' + 6) body = c''.
  + by rewrite addnC -drop_drop hc drop_rep_window.
  exists (rcons pre_t (MkAI ii (REP r o args))); split.
  + by rewrite h1 cat_rcons (rep_c_win hw) hd.
  move=> l; rewrite has_rcons => /orP [|/h2 h].
  + by rewrite /is_label.
  by rewrite takeD has_cat h.
Qed.

Lemma rep_pos_cons once fn i c n :
  rep_win once fn (i :: c) = None ->
  rep_pos once fn c n ->
  rep_pos once fn (i :: c) n.+1.
Proof.
  move=> hw; elim => [|n' _ ih hlt hw'|n' j c'' _ ih hw'].
  + by apply: (RPP RP0).
  + by apply: (RPP ih).
  by apply: (RPW ih hw').
Qed.

Lemma rep_pos_win once fn c j c'' n :
  rep_win once fn c = Some (j, c'') ->
  rep_pos once fn c'' n ->
  rep_pos once fn c (n + 6).
Proof.
  move=> hw.
  have hd : drop 6 c = c''.
  + have hw' := hw.
    case/rep_winP: hw' =>
      ii [r [lc [o [args [l1 [l2 [ii1 [ii2 [ii3 [ii4 [ii5
      [hc _ _ _]]]]]]]]]]]]; subst c.
    by rewrite drop_rep_window.
  have hs := rep_win_size hw.
  elim => [|n' _ ih hlt hw'|n' j' c1 _ ih hw'].
  + have h0 : rep_win once fn (drop 0 c) = Some (j, c'') by rewrite drop0.
    exact: (RPW RP0 h0).
  + have hd' : drop (n' + 6) c = drop n' c''.
    + by rewrite -hd drop_drop addnC.
    apply: (RPP ih).
    + by rewrite hs ltn_add2r.
    by rewrite hd'.
  have hd' : drop (n' + 6) c = drop n' c''.
  + by rewrite -hd drop_drop addnC.
  have h1 : rep_win once fn (drop (n' + 6) c) = Some (j', c1).
  + by rewrite hd'.
  exact: (RPW ih h1).
Qed.

Lemma rep_win_inner once fn c j c'' d :
  rep_win once fn c = Some (j, c'') ->
  0 < d -> d < 6 ->
  rep_win once fn (drop d c) = None.
Proof.
  move=> hw.
  case/rep_winP: hw =>
    ii [r [lc [o [args [l1 [l2 [ii1 [ii2 [ii3 [ii4 [ii5
    [hc _ _ _]]]]]]]]]]]]; subst c.
  by case: d => [|[|[|[|[|[|d]]]]]] //=.
Qed.

Lemma rep_pos_interior once fn body n :
  rep_pos once fn body n ->
  forall m j c'',
    rep_win once fn (drop m body) = Some (j, c'') ->
    m < n -> m + 6 <= n.
Proof.
  elim => [|n' _ ih hlt hw|n' j' c1 hn' ih hw'] m j c'' hm hmn //.
  + case: (ltnP m n') => [h|h].
    + by apply: leq_trans (ih _ _ _ hm h) (leqnSn _).
    have e : m = n' by apply/eqP; rewrite eqn_leq h andbT -ltnS.
    by rewrite e hw in hm.
  case: (ltnP m n') => [h|h].
  + by apply: leq_trans (ih _ _ _ hm h) (leq_addr _ _).
  case: (ltnP n' m) => [h'|h'].
  + have hdm : drop m body = drop (m - n') (drop n' body).
    + by rewrite drop_drop subnK // ltnW.
    have h0 : 0 < m - n' by rewrite subn_gt0.
    have h6 : m - n' < 6 by rewrite ltn_subLR // addnC.
    by rewrite hdm (rep_win_inner hw' h0 h6) in hm.
  have e : m = n' by apply/eqP; rewrite eqn_leq h h'.
  by rewrite e.
Qed.

Lemma rep_pos_label once fn body idx ii k lbl :
  onth body idx = Some (MkAI ii (LABEL k lbl)) ->
  (rep_pos once fn body idx /\ rep_win once fn (drop idx body) = None) \/
  (exists m j c'',
    [/\ rep_pos once fn body m
      , rep_win once fn (drop m body) = Some (j, c'')
      & idx = m + 2 \/ idx = m + 4]).
Proof.
  move: {-1}(size body) (leqnn (size body)) => N.
  elim: N body idx => [|N ih] body idx hsz hon.
  + by case: body hsz hon => [|i c] // _; by case: idx.
  case: body hsz hon => [|i c] hsz hon; first by case: idx hon.
  case hw: (rep_win once fn (i :: c)) => [[j c'']|]; last first.
  + case: idx hon => [|idx] hon.
    + by left; split; [exact: RP0|exact: hw].
    have hc : size c <= N by [].
    case: (ih c idx hc hon) => [[h1 h2]|[m [j [c'' [h1 h2 h3]]]]].
    + by left; split; [exact: rep_pos_cons hw h1|exact: h2].
    right; exists m.+1, j, c''; split.
    + exact: rep_pos_cons hw h1.
    + exact: h2.
    by case: h3 => ->; [left|right].
  have hs := rep_win_size hw.
  have hc'' : size c'' <= N.
  + move: hsz; rewrite hs => /leP; rewrite /addn /= => h.
    by apply/leP; lia.
  have hw' := hw.
  case/rep_winP: hw' =>
    ii0 [r [lc [o [args [l1 [l2 [ii1 [ii2 [ii3 [ii4 [ii5
    [hc _ _ _]]]]]]]]]]]]; rewrite hc in hon.
  case: (ltnP idx 6) => hidx.
  + case: idx hidx hon => [|[|[|[|[|[|idx]]]]]] // _ /= [].
    + right; exists 0, j, c''; split => //.
      + exact: RP0.
      by left.
    right; exists 0, j, c''; split => //.
    + exact: RP0.
    by right.
  have hidx' : idx = (idx - 6) + 6 by rewrite subnK.
  have hd6 : drop 6 (i :: c) = c''.
  + by rewrite hc drop_rep_window.
  have hd : drop idx (i :: c) = drop (idx - 6) c''.
  + by rewrite {1}hidx' -drop_drop hd6.
  rewrite onth_cat size_rep_window ltnNge hidx /= in hon.
  case: (ih c'' (idx - 6) hc'' hon) => [[h1 h2]|[m [j' [c1 [h1 h2 h3]]]]].
  + left; split.
    + by rewrite hidx'; apply: rep_pos_win hw h1.
    by rewrite hd.
  right; exists (m + 6), j', c1; split.
  + exact: rep_pos_win hw h1.
  + by rewrite -drop_drop hd6.
  by case: h3 => h3; [left|right]; rewrite hidx' h3 addnAC.
Qed.

(* -------------------------------------------------------------------- *)
(* Counting. *)

Lemma is_label_rep_is_label l i : is_label l i = rep_is_label l i.
Proof.
  rewrite /is_label /rep_is_label.
  by case: (asmi_i i) => // ? l'; rewrite eq_sym.
Qed.

Lemma count_pos (P : pred asm_i) c j y :
  onth c j = Some y -> P y -> 0 < count P c.
Proof.
  elim: c j => [|a c ih] [|j] //= h py.
  + by move: h => [e]; rewrite e py.
  by have := ih _ h py; case: (P a).
Qed.

Lemma count_ge2 (P : pred asm_i) c i j x y :
  onth c i = Some x -> onth c j = Some y -> P x -> P y -> i != j ->
  2 <= count P c.
Proof.
  elim: c i j => [|a c ih] [|i] [|j] //= hx hy px py hij.
  + by move: hx => [e]; rewrite e px add1n; exact: count_pos hy py.
  + by move: hy => [e]; rewrite e py add1n; exact: count_pos hx px.
  by apply: leq_trans (ih _ _ hx hy px py hij) (leq_addl _ _).
Qed.

Lemma sumn_map_in (A : Type) (f : A -> nat) (l : seq A) a :
  List.In a l -> f a <= sumn (map f l).
Proof.
  elim: l => [|x l ih] //= [<-|h].
  + by apply: leq_addr.
  by apply: leq_trans (ih h) (leq_addl _ _).
Qed.

Lemma sumn_map_two (A : Type) (f : A -> nat) (l : seq A) a b :
  List.In a l -> List.In b l -> a <> b ->
  f a + f b <= sumn (map f l).
Proof.
  elim: l => [|x l ih] //= [ea|ha] [eb|hb] hne.
  + by elim hne; rewrite -ea -eb.
  + by rewrite ea leq_add2l; exact: sumn_map_in.
  + by rewrite eb addnC leq_add2l; exact: sumn_map_in.
  by apply: leq_trans (ih ha hb hne) (leq_addl _ _).
Qed.

Arguments sumn_map_in [A] f [l a].
Arguments sumn_map_two [A] f [l a b].

Lemma nb_a a s : a + s = 1 -> 2 <= s -> False.
Proof. by move=> h /leP h2; rewrite /addn in h; lia. Qed.

Lemma nb_b a s : a + s = 1 -> 2 <= a -> False.
Proof. by move=> h /leP h2; rewrite /addn in h; lia. Qed.

Lemma nb_c a s : a + s = 1 -> 1 <= a -> 1 <= s -> False.
Proof. by move=> h /leP h1 /leP h2; rewrite /addn in h; lia. Qed.

Lemma onth_nth_lt (A : Type) (x0 : A) (s : seq A) i :
  i < size s -> onth s i = Some (nth x0 s i).
Proof. by elim: s i => [|a s ih] [|i] //=; rewrite ltnS => /ih. Qed.

Lemma find_unique (P : pred asm_i) c k x :
  count P c == 1 -> onth c k = Some x -> P x -> find P c = k.
Proof.
  move=> /eqP hc hk px.
  have hhas : has P c.
  + by rewrite has_count hc.
  have hlt := hhas; rewrite has_find in hlt.
  have hnth := nth_find x hhas.
  have hf : onth c (find P c) = Some (nth x c (find P c)).
  + by rewrite (onth_nth_lt x).
  case: (find P c =P k) => [//|/eqP hne].
  have := count_ge2 hf hk hnth px hne.
  by rewrite hc.
Qed.

Lemma onth_win_ctx (body W c'' : asm_code) m k :
  drop m body = W ++ c'' -> m <= size body -> k < size W ->
  onth body (m + k) = onth W k.
Proof.
  move=> hc hm hk.
  have hs : size (take m body) = m.
  + rewrite size_take; case: ltnP => // h.
    by apply/eqP; rewrite eqn_leq hm h.
  have -> : body = take m body ++ drop m body by rewrite cat_take_drop.
  rewrite hc onth_cat hs ltnNge leq_addr /= addKn onth_cat hk.
  by [].
Qed.

Section UNIQ.

Context (funcs : seq (funname * asm_fundef)).

Definition once_of (fn : funname) (fd : asm_fundef) : label -> bool :=
  fun l =>
    [&& count (rep_is_label l) (asm_fd_body fd) == 1
      & rep_nb_refs funcs fn (asm_fd_body fd) l == 1].

Definition ref_to (fn : funname) (l : label) (fnx : funname) (x : asm_i) :
  bool :=
  rep_jumps_to fn l x || ((fnx == fn) && rep_refers_to l x).

Local Notation sumj fn l :=
  (sumn [seq count (rep_jumps_to fn l) (asm_fd_body f.2) | f <- funcs]).

Lemma sumj_ge fn l fnx fdx :
  List.In (fnx, fdx) funcs ->
  count (rep_jumps_to fn l) (asm_fd_body fdx) <= sumj fn l.
Proof.
  move=> h.
  exact: (sumn_map_in
    (fun f => count (rep_jumps_to fn l) (asm_fd_body f.2)) h).
Qed.

Lemma sumj_two fn l fn1 fd1 fn2 fd2 :
  List.In (fn1, fd1) funcs -> List.In (fn2, fd2) funcs -> fn1 != fn2 ->
  count (rep_jumps_to fn l) (asm_fd_body fd1) +
  count (rep_jumps_to fn l) (asm_fd_body fd2) <= sumj fn l.
Proof.
  move=> h1 h2 hne.
  apply: (sumn_map_two
    (fun f => count (rep_jumps_to fn l) (asm_fd_body f.2)) h1 h2).
  by move=> e; case: e hne => -> _; rewrite eqxx.
Qed.

Lemma win_onth body fn m ii r lc o args l1 l2 ii1 ii2 ii3 ii4 ii5 c'' :
  drop m body = rep_window fn ii r lc o args l1 l2 ii1 ii2 ii3 ii4 ii5 ++ c''
  -> m <= size body ->
  [/\ onth body m = Some (MkAI ii (BEGINLOOP (LCReg r)))
    , onth body (m + 1) = Some (MkAI ii1 (JMP (fn, l1)))
    , onth body (m + 2) = Some (MkAI ii2 (LABEL InternalLabel l2))
    , onth body (m + 3) = Some (MkAI ii3 (AsmOp o args))
    , onth body (m + 4) = Some (MkAI ii4 (LABEL InternalLabel l1))
    & onth body (m + 5) = Some (MkAI ii5 (ENDLOOP lc l2)) ].
Proof.
  move=> hc hm.
  have h0 := onth_win_ctx (k := 0) hc hm.
  rewrite addn0 in h0.
  split.
  + by rewrite h0.
  all: by rewrite (onth_win_ctx hc hm).
Qed.

Lemma rep_pos_inner once fn body pos m j c'' :
  rep_pos once fn body pos ->
  rep_win once fn (drop m body) = Some (j, c'') ->
  m < pos -> pos < m + 6 -> False.
Proof.
  move=> hp hw hm hp6; have := rep_pos_interior hp hw hm.
  by rewrite leqNgt hp6.
Qed.

Lemma rep_pos_inner_d once fn body pos m j c'' d :
  rep_pos once fn body pos ->
  rep_win once fn (drop m body) = Some (j, c'') ->
  pos = m + d -> 0 < d -> d < 6 -> False.
Proof.
  move=> hp hw e h0 h6; subst pos; apply: (rep_pos_inner hp hw).
  + by rewrite -{1}[m]addn0 ltn_add2l.
  by rewrite ltn_add2l.
Qed.

Lemma ref_not_window fn fd fnx fdx pos x m j c'' ii r lc o args l1 l2
  ii1 ii2 ii3 ii4 ii5 :
  get_fundef funcs fn = Some fd ->
  get_fundef funcs fnx = Some fdx ->
  drop m (asm_fd_body fd) =
    rep_window fn ii r lc o args l1 l2 ii1 ii2 ii3 ii4 ii5 ++ c'' ->
  m <= size (asm_fd_body fd) ->
  rep_win (once_of fn fd) fn (drop m (asm_fd_body fd)) = Some (j, c'') ->
  once_of fn fd l1 -> once_of fn fd l2 ->
  onth (asm_fd_body fdx) pos = Some x ->
  rep_pos (once_of fnx fdx) fnx (asm_fd_body fdx) pos ->
  ~~ ref_to fn l1 fnx x /\ ~~ ref_to fn l2 fnx x.
Proof.
  move=> hfd hfdx hc hm hwm o1 o2 hx hpx.
  have inF : List.In (fn, fd) funcs := assoc_mem' hfd.
  have inX : List.In (fnx, fdx) funcs := assoc_mem' hfdx.
  have [_ hj _ _ _ he] := win_onth hc hm.
  move: (o1) (o2) => /andP [_ /eqP h1] /andP [_ /eqP h2].
  rewrite /rep_nb_refs in h1 h2.
  have cj1 : 1 <= count (rep_jumps_to fn l1) (asm_fd_body fd).
  + by apply: (count_pos hj); rewrite /rep_jumps_to /= !eqxx.
  have cr2 : 1 <= count (rep_refers_to l2) (asm_fd_body fd).
  + by apply: (count_pos he); rewrite /rep_refers_to /= eqxx.
  have s1 := leq_trans cj1 (sumj_ge fn l1 inF).
  have hjw : rep_jumps_to fn l1 (MkAI ii1 (JMP (fn, l1))).
  + by rewrite /rep_jumps_to /= !eqxx.
  have hew : rep_refers_to l2 (MkAI ii5 (ENDLOOP lc l2)).
  + by rewrite /rep_refers_to /= eqxx.
  have same : fnx = fn -> fdx = fd.
  + by move=> e; move: hfdx; rewrite e hfd => -[->].
  split; apply/negP; rewrite /ref_to => /orP [hjmp|/andP [/eqP e hrefs]].
  + case: (fnx =P fn) => [e|/eqP ne].
    + have ? := same e; subst fdx fnx.
      have hne : m + 1 != pos.
      + apply/negP => /eqP hp.
        by apply: (rep_pos_inner_d hpx hwm (esym hp)).
      have c2 := count_ge2 hj hx hjw hjmp hne.
      by apply: (nb_a h1); apply: leq_trans c2 (sumj_ge fn l1 inF).
    have cx := count_pos hx hjmp.
    have hne : fn != fnx by rewrite eq_sym.
    have := sumj_two fn l1 inF inX hne.
    by move=> hs; apply: (nb_a h1); apply: leq_trans (leq_add cj1 cx) hs.
  + have ? := same e; subst fdx fnx.
    exact: nb_c h1 (count_pos hx hrefs) s1.
  + have cx := count_pos hx hjmp.
    exact: nb_c h2 cr2 (leq_trans cx (sumj_ge fn l2 inX)).
  have ? := same e; subst fdx fnx.
  have hne : m + 5 != pos.
  + apply/negP => /eqP hp.
    by apply: (rep_pos_inner_d hpx hwm (esym hp)).
  have c2 := count_ge2 he hx hew hrefs hne.
  exact: nb_b h2 c2.
Qed.

End UNIQ.

(* -------------------------------------------------------------------- *)
(* The operation of a window does not depend on the loop stack. *)

Lemma mem_write_ty_loops f args ad ty (w : sem_olt ty) (s : asmmem) ls :
  mem_write_ty f (mem_write_loops s ls) args ad w =
  Let m := mem_write_ty f s args ad w in ok (mem_write_loops m ls).
Proof.
  move: w; case: ty => [|sz] w /=.
  + by rewrite /mem_write_bool; case: ad => [[r|fl]|] //=.
  rewrite /mem_write_word.
  case: ad => [[r|fl]|k i or] //=.
  case: onth => [a|] //=.
  case: (assert _ _) => //= _.
  case: a => //=.
  all: try by [].
  case: k => [|al] //=.
  rewrite /mem_write_mem /= => a.
  have -> : decode_addr (mem_write_loops s ls) a = decode_addr s a by [].
  by case: (write (asm_mem s) al (decode_addr s a) w).
Qed.

Lemma mem_write_val_loops f args aty v (s : asmmem) ls :
  mem_write_val f args aty v (mem_write_loops s ls) =
  Let m := mem_write_val f args aty v s in ok (mem_write_loops m ls).
Proof.
  rewrite /mem_write_val; case: (oof_val aty.2 v) => [w|e] //=.
  exact: mem_write_ty_loops.
Qed.

Lemma mem_write_vals_loops f args a ty vs (s : asmmem) ls :
  mem_write_vals f (mem_write_loops s ls) args a ty vs =
  Let m := mem_write_vals f s args a ty vs in ok (mem_write_loops m ls).
Proof.
  rewrite /mem_write_vals.
  elim: (zip a ty) vs s => [|d l ih] [|v vs'] s' //=.
  rewrite mem_write_val_loops.
  by case: (mem_write_val f args d v s') => [s1|e] //=.
Qed.

Lemma eval_op_loops o args (m : asmmem) ls :
  eval_op o args (mem_write_loops m ls) =
  Let m' := eval_op o args m in ok (mem_write_loops m' ls).
Proof.
  rewrite /eval_op /exec_instr_op.
  have -> : eval_instr_op (instr_desc_op o) args (mem_write_loops m ls) =
            eval_instr_op (instr_desc_op o) args m by [].
  case: eval_instr_op => [vs|e] //=.
  exact: mem_write_vals_loops.
Qed.

Lemma mem_write_ty_loops_eq f args ad ty (w : sem_olt ty) (s s' : asmmem) :
  mem_write_ty f s args ad w = ok s' -> asm_loops s' = asm_loops s.
Proof.
  move: w; case: ty => [|sz] w /=.
  + rewrite /mem_write_bool; case: ad => [[r|fl]|] //=.
    by move=> /ok_inj <-.
  rewrite /mem_write_word.
  case: ad => [[r|fl]|k i or] //=.
  + by move=> /ok_inj <-.
  case: onth => [a|] //=.
  case: (assert _ _) => //= _.
  case: a => //=.
  all: try by move=> ? /ok_inj <-.
  move=> a; case: k => [|al] //=.
  rewrite /mem_write_mem /=; t_xrbindP => ? _ <- //.
Qed.

Lemma eval_op_loops_eq o args (m m' : asmmem) :
  eval_op o args m = ok m' -> asm_loops m' = asm_loops m.
Proof.
  rewrite /eval_op /exec_instr_op; t_xrbindP => vs _.
  rewrite /mem_write_vals.
  elim: (zip _ _) vs m => [|d l ih] [|v vs'] s //=.
  + by move=> /ok_inj <-.
  t_xrbindP => s1 hs1 /ih ->.
  move: hs1; rewrite /mem_write_val; t_xrbindP => w _.
  exact: mem_write_ty_loops_eq.
Qed.

(* -------------------------------------------------------------------- *)
(* Lists. *)

Lemma onth_drop_cons (c : asm_code) n x :
  onth c n = Some x -> drop n c = x :: drop n.+1 c.
Proof.
  elim: c n => [|a c ih] [|n] //=.
  + by move=> [->]; rewrite drop0.
  by apply: ih.
Qed.

Lemma onth_of_drop (c : asm_code) n x l :
  drop n c = x :: l -> onth c n = Some x.
Proof.
  elim: c n => [|a c ih] [|n] //=.
  + by move=> [-> _].
  by apply: ih.
Qed.

Lemma drop_succ (A : Type) (s : seq A) n x l :
  drop n s = x :: l -> drop n.+1 s = l.
Proof. by move=> h; rewrite -add1n -drop_drop h /= drop0. Qed.

Lemma onth_drop0 (c : asm_code) n : onth (drop n c) 0 = onth c n.
Proof. by elim: c n => [|a c ih] [|n] //=. Qed.

Definition ext_head (c : asm_code) : option label :=
  if onth c 0 is Some (MkAI _ (LABEL ExternalLabel l)) then Some l else None.

Lemma ext_head_rep once fn c :
  ext_head (rep_c window_ok once fn c) = ext_head c.
Proof.
  case: c => [|i c] //.
  rewrite rep_c_cons.
  case hw: rep_win => [[j c'']|] //.
  have hw' := hw.
  case/rep_winP: hw' =>
    ii [r [lc [o [args [l1 [l2 [ii1 [ii2 [ii3 [ii4 [ii5
    [hc hj _ _]]]]]]]]]]]]; subst j.
  by move: hc => /= [-> _].
Qed.

Lemma return_address_fromE p0 (s : asm_state) :
  return_address_from p0 s =
  obind (fun l => encode_label (label_in_asm_prog p0) (asm_f s, l))
    (ext_head (drop (asm_ip s).+1 (asm_c s))).
Proof.
  rewrite /return_address_from /ext_head onth_drop0.
  by case: onth => [[ii []]|] // k l; case: k.
Qed.

Lemma label_in_asm_rep once fn c :
  label_in_asm (rep_c window_ok once fn c) = label_in_asm c.
Proof.
  move: {-1}(size c) (leqnn (size c)) => N.
  elim: N c => [|N ih] [|i c] hsz //.
  rewrite rep_c_cons.
  case hw: (rep_win once fn (i :: c)) => [[j c'']|].
  + have hs := rep_win_size hw.
    have hc'' : size c'' <= N.
    + move: hsz; rewrite hs => /leP; rewrite /addn /= => h.
      by apply/leP; lia.
    have hw' := hw.
    case/rep_winP: hw' =>
      ii [r [lc [o [args [l1 [l2 [ii1 [ii2 [ii3 [ii4 [ii5
      [hc hj _ _]]]]]]]]]]]]; subst j.
    rewrite hc /label_in_asm pmap_cat.
    have := ih c'' hc''; rewrite /label_in_asm => <-.
    by rewrite /rep_window /=.
  have h := ih c hsz; rewrite /label_in_asm in h.
  by rewrite /label_in_asm /= h.
Qed.

(* -------------------------------------------------------------------- *)
(* Machine states. *)

Lemma word_extend_clear sz szo (w : word sz) (old : word szo) :
  word_extend MSB_CLEAR old w = zero_extend szo w.
Proof. by rewrite /word_extend /= /arch_sem.mask_word wandC wand0 wxor0. Qed.

Lemma reg_write_get r (w : word reg_size) (m : asmmem) :
  asm_reg (mem_write_reg MSB_CLEAR r w m) r = w.
Proof.
  by rewrite /= /RegMap.set /FinMap.set ffunE eqxx word_extend_clear
     zero_extend_u.
Qed.

Lemma mem_write_reg_same r (w : word reg_size) (m : asmmem) :
  asm_reg m r = w -> mem_write_reg MSB_CLEAR r w m = m.
Proof.
  move=> h; case: m h => rip scs mm rm rxm xm fm loops /= h.
  congr AsmMem; apply/ffunP => x.
  rewrite /RegMap.set /FinMap.set ffunE word_extend_clear zero_extend_u.
  by case: eqP => [->|].
Qed.

Lemma mem_write_loops_self (m : asmmem) : mem_write_loops m (asm_loops m) = m.
Proof. by case: m. Qed.

(* -------------------------------------------------------------------- *)
(* What the architecture must provide for the windows it accepts. *)

Definition rep_window_spec : Prop :=
  forall r c o args,
    window_ok r c o args ->
    [/\ ad_rep
      , loop_cond_commit c = Some r
      , forall (rr : regmap) (rf : rflag_t -> exec bool) (k : word reg_size),
          rr r = k -> eval_loop_cond rr rf k c = ok (k != 0%R)
      , (forall m m', eval_op o args m = ok m' -> asm_reg m' r = asm_reg m r)
      & forall (m : asmmem) (w : word reg_size),
          eval_op o args (mem_write_reg MSB_CLEAR r w m) =
          Let m' := eval_op o args m in
          ok (mem_write_reg MSB_CLEAR r w m')].

Section SIM.

Context (p : asm_prog).

Local Notation funcs := (asm_funcs p).
Local Notation p' := (rep_prog window_ok p).

Lemma get_fundef_rep fn :
  get_fundef (asm_funcs p') fn =
    ssrfun.omap (rep_fd window_ok funcs fn) (get_fundef funcs fn).
Proof.
  rewrite /rep_prog /get_fundef /=.
  exact: (assoc_mapE (h := fun f => (f.1, rep_fd window_ok funcs f.1 f.2))
    funcs fn (fun _ _ => erefl)).
Qed.

Lemma labels_rep : label_in_asm_prog p' = label_in_asm_prog p.
Proof.
  rewrite /label_in_asm_prog /rep_prog /= -map_comp.
  congr flatten; apply: eq_map => f /=.
  by rewrite -/(label_in_asm_prog p) /=; congr map; apply: label_in_asm_rep.
Qed.

Lemma rbody_E fn fd :
  asm_fd_body (rep_fd window_ok funcs fn fd) =
  rep_c window_ok (once_of funcs fn fd) fn (asm_fd_body fd).
Proof. by []. Qed.

Lemma find_take_false (a : pred asm_i) s i :
  find a s = i -> i < size s -> has a (take i s) = false.
Proof.
  move=> hf hi; apply/negP => h.
  have h' := h; rewrite has_find size_take hi in h'.
  have := find_cat a (take i s) (drop i s).
  rewrite cat_take_drop h => hc.
  by rewrite -hc hf ltnn in h'.
Qed.

Lemma find_label_rep fn fd lbl idx :
  find_label lbl (asm_fd_body fd) = ok idx ->
  rep_pos (once_of funcs fn fd) fn (asm_fd_body fd) idx ->
  rep_win (once_of funcs fn fd) fn (drop idx (asm_fd_body fd)) = None ->
  exists idxt,
  [/\ find_label lbl (asm_fd_body (rep_fd window_ok funcs fn fd)) = ok idxt
    , rep_pos (once_of funcs fn fd) fn (asm_fd_body fd) idx.+1
    , drop idxt.+1 (asm_fd_body (rep_fd window_ok funcs fn fd)) =
        rep_c window_ok (once_of funcs fn fd) fn
          (drop idx.+1 (asm_fd_body fd))
    & idxt.+1 <= size (asm_fd_body (rep_fd window_ok funcs fn fd))].
Proof.
  rewrite rbody_E.
  set body := asm_fd_body fd.
  move=> hfl hrp hw.
  have [hf hlt] : find (is_label lbl) body = idx /\ idx < size body.
  + by move: hfl; rewrite /find_label; case: ifP => // h [<-].
  have [pre_t [h1 h2]] := rep_pos_zip hrp.
  have hhas : has (is_label lbl) body by rewrite has_find hf.
  set x0 := MkAI dummy_instr_info ALIGN.
  have hx : is_label lbl (nth x0 body idx).
  + by have := nth_find x0 hhas; rewrite hf.
  have hd := drop_nth x0 hlt.
  have hc : rep_c window_ok (once_of funcs fn fd) fn (drop idx body) =
    nth x0 body idx ::
    rep_c window_ok (once_of funcs fn fd) fn (drop idx.+1 body).
  + by rewrite hd rep_c_plain // -hd.
  have hnh : has (is_label lbl) pre_t = false.
  + apply/negP => hh.
    by have := find_take_false hf hlt; rewrite (h2 _ hh).
  exists (size pre_t); split.
  + rewrite /find_label h1 hc find_cat hnh /= hx addn0.
    by rewrite size_cat /=; case: ifP; rewrite -addSnnS ltn_addr.
  + by apply: RPP.
  + by rewrite h1 hc drop_cat ltnNge leqnSn /= subSnn /= drop0.
  by rewrite h1 hc size_cat /= -addSnnS leq_addr.
Qed.

Lemma is_label_inv l (y : asm_i) :
  is_label l y -> exists ii k, y = MkAI ii (LABEL k l).
Proof.
  case: y => ii [] // k l' /=.
  by move=> /eqP <-; exists ii, k.
Qed.

(* A label that an instruction in the function [fnx] refers to is not
   removed by the pass. *)
Definition lbl_plain (fn : funname) (fd : asm_fundef) (l : label) : Prop :=
  forall idx,
    find_label l (asm_fd_body fd) = ok idx ->
    rep_pos (once_of funcs fn fd) fn (asm_fd_body fd) idx /\
    rep_win (once_of funcs fn fd) fn (drop idx (asm_fd_body fd)) = None.

Lemma lbl_plain_gen fn fd l :
  get_fundef funcs fn = Some fd ->
  (forall m j c'' ii r lc o args l1 l2 ii1 ii2 ii3 ii4 ii5,
    drop m (asm_fd_body fd) =
      rep_window fn ii r lc o args l1 l2 ii1 ii2 ii3 ii4 ii5 ++ c'' ->
    m <= size (asm_fd_body fd) ->
    rep_pos (once_of funcs fn fd) fn (asm_fd_body fd) m ->
    rep_win (once_of funcs fn fd) fn (drop m (asm_fd_body fd)) =
      Some (j, c'') ->
    once_of funcs fn fd l1 -> once_of funcs fn fd l2 ->
    (l = l1 \/ l = l2) -> False) ->
  lbl_plain fn fd l.
Proof.
  move=> hfd hno idx hfl.
  set body := asm_fd_body fd in hno hfl |- *.
  have [hf hlt] : find (is_label l) body = idx /\ idx < size body.
  + by move: hfl; rewrite /find_label; case: ifP => // h [<-].
  have hhas : has (is_label l) body by rewrite has_find hf.
  set x0 := MkAI dummy_instr_info ALIGN.
  have hx : is_label l (nth x0 body idx).
  + by have := nth_find x0 hhas; rewrite hf.
  have [ii [k hy]] := is_label_inv hx.
  have hon : onth body idx = Some (MkAI ii (LABEL k l)).
  + by rewrite -hy (onth_nth_lt x0 hlt).
  case: (rep_pos_label (once_of funcs fn fd) fn hon) =>
    [//|[m [j [c'' [h1 h2 h3]]]]].
  have h2' := h2.
  case/rep_winP: h2' =>
    ii0 [r [lc [o [args [l1 [l2 [ii1 [ii2 [ii3 [ii4 [ii5
    [hc hj ho _]]]]]]]]]]]].
  move: ho => /and4P [o1 o2 _ _].
  have hm := rep_pos_le h1.
  have [_ _ e2 _ e4 _] := win_onth hc hm.
  exfalso; apply: (hno m j c'' ii0 r lc o args l1 l2 ii1 ii2 ii3 ii4 ii5
    hc hm h1 h2 o1 o2).
  case: h3 => h3; rewrite h3 in hon.
  + by move: e2; rewrite hon => -[_ _ ->]; right.
  by move: e4; rewrite hon => -[_ _ ->]; left.
Qed.

Lemma label_twice body e ii l ii' pos :
  count (rep_is_label l) body == 1 ->
  onth body e = Some (MkAI ii (LABEL ExternalLabel l)) ->
  onth body pos = Some (MkAI ii' (LABEL InternalLabel l)) -> False.
Proof.
  move=> /eqP hc he hp.
  have hne : e != pos.
  + apply/negP => /eqP ee; move: he; rewrite ee hp => -[_ hh].
    by discriminate hh.
  have hl1 : rep_is_label l (MkAI ii (LABEL ExternalLabel l)).
  + by rewrite /rep_is_label /= eqxx.
  have hl2 : rep_is_label l (MkAI ii' (LABEL InternalLabel l)).
  + by rewrite /rep_is_label /= eqxx.
  by have := count_ge2 he hp hl1 hl2 hne; rewrite hc.
Qed.

Lemma lbl_plain_ref fn fd l fnx fdx pos x :
  get_fundef funcs fn = Some fd ->
  get_fundef funcs fnx = Some fdx ->
  onth (asm_fd_body fdx) pos = Some x ->
  rep_pos (once_of funcs fnx fdx) fnx (asm_fd_body fdx) pos ->
  ref_to fn l fnx x ->
  lbl_plain fn fd l.
Proof.
  move=> hfd hfdx hx hpx href.
  apply: (lbl_plain_gen hfd) => m j c'' ii r lc o args l1 l2 ii1 ii2 ii3 ii4 ii5
    hc hm _ hwm o1 o2 hl.
  have [n1 n2] := ref_not_window hfd hfdx hc hm hwm o1 o2 hx hpx.
  by case: hl => ?; subst l; [move/negP: n1|move/negP: n2].
Qed.

Lemma lbl_plain_ext fn fd l e ii :
  get_fundef funcs fn = Some fd ->
  onth (asm_fd_body fd) e = Some (MkAI ii (LABEL ExternalLabel l)) ->
  lbl_plain fn fd l.
Proof.
  move=> hfd he.
  apply: (lbl_plain_gen hfd) =>
    m j c'' ii0 r lc o args l1 l2 ii1 ii2 ii3 ii4 ii5 hc hm _ hwm o1 o2 hl.
  have [_ _ e2 _ e4 _] := win_onth hc hm.
  move: o1 o2 => /andP [c1 _] /andP [c2 _].
  by case: hl => ?; subst l; [apply: (label_twice c1 he e4)|
                              apply: (label_twice c2 he e2)].
Qed.

(* Outside of a replaced window. *)
Definition Rout (s t : asm_state) : Prop :=
  exists fd,
  [/\ get_fundef funcs (asm_f s) = Some fd
    , asm_f t = asm_f s
    , asm_c s = asm_fd_body fd
    , asm_c t =
        rep_c window_ok (once_of funcs (asm_f s) fd) (asm_f s) (asm_c s)
    , rep_pos (once_of funcs (asm_f s) fd) (asm_f s) (asm_c s) (asm_ip s)
    , drop (asm_ip t) (asm_c t) =
        rep_c window_ok (once_of funcs (asm_f s) fd) (asm_f s)
          (drop (asm_ip s) (asm_c s))
    , asm_ip t <= size (asm_c t)
    & asm_m t = asm_m s].

(* At the end of a replaced window, the source being on [ENDLOOP]. *)
Definition Rin (s t : asm_state) : Prop :=
  exists fd m ii r o args c'',
  [/\ get_fundef funcs (asm_f s) = Some fd
    , asm_f t = asm_f s
    , asm_c s = asm_fd_body fd
    , asm_c t =
        rep_c window_ok (once_of funcs (asm_f s) fd) (asm_f s) (asm_c s)
    , rep_pos (once_of funcs (asm_f s) fd) (asm_f s) (asm_c s) m
    , rep_win (once_of funcs (asm_f s) fd) (asm_f s) (drop m (asm_c s)) =
        Some (MkAI ii (REP r o args), c'')
    , asm_ip s = m + 5
    & [/\ drop (asm_ip t) (asm_c t) =
            rep_c window_ok (once_of funcs (asm_f s) fd) (asm_f s)
              (drop m (asm_c s))
        , asm_ip t <= size (asm_c t)
        & asm_m s =
            mem_write_loops (asm_m t)
              (asm_reg (asm_m t) r :: asm_loops (asm_m t))]].

Lemma eval_JMP_rep fn' lbl fd' (s0 s0' t0 : asm_state) :
  get_fundef funcs fn' = Some fd' ->
  lbl_plain fn' fd' lbl ->
  asm_m t0 = asm_m s0 ->
  eval_JMP p (fn', lbl) s0 = ok s0' ->
  exists2 t0', eval_JMP p' (fn', lbl) t0 = ok t0' & Rout s0' t0'.
Proof.
  move=> hfd hpl hm.
  rewrite /eval_JMP hfd /=; t_xrbindP => idx hidx <-.
  have [hrp hw] := hpl _ hidx.
  have [idxt [hf' hrp' hdr hle]] := find_label_rep hidx hrp hw.
  rewrite get_fundef_rep hfd /= hf' /=.
  eexists; first reflexivity.
  by exists fd'; split => //=.
Qed.

Lemma Rout_next s t ms mt fd :
  Rout s t -> mt = ms ->
  get_fundef funcs (asm_f s) = Some fd ->
  rep_win (once_of funcs (asm_f s) fd) (asm_f s)
    (drop (asm_ip s) (asm_c s)) = None ->
  asm_ip s < size (asm_c s) ->
  Rout (st_update_next ms s) (st_update_next mt t).
Proof.
  move=> [fd0 [hfd hf hc hct hrp hdr hle hm]] hmt hfd' hw hlt.
  move: hfd'; rewrite hfd => -[?]; subst fd0.
  set x0 := MkAI dummy_instr_info ALIGN.
  have hd := drop_nth x0 hlt.
  have hcc : drop (asm_ip t) (asm_c t) =
    nth x0 (asm_c s) (asm_ip s) ::
    rep_c window_ok (once_of funcs (asm_f s) fd) (asm_f s)
      (drop (asm_ip s).+1 (asm_c s)).
  + by rewrite hdr hd rep_c_plain // -hd.
  have hlt' : asm_ip t < size (asm_c t).
  + by apply: onth_size (onth_of_drop hcc).
  exists fd; split => //=.
  + exact: RPP hrp hlt hw.
  exact: drop_succ hcc.
Qed.

Lemma Rout_stay s t ms mt :
  Rout s t -> mt = ms ->
  Rout (st_write_ip (asm_ip s) (st_update_next ms s))
       (st_write_ip (asm_ip t) (st_update_next mt t)).
Proof.
  move=> [fd [hfd hf hc hct hrp hdr hle hm]] hmt.
  by exists fd; split => //=.
Qed.

Lemma Rout_jump s t fd lbl idx :
  Rout s t ->
  get_fundef funcs (asm_f s) = Some fd ->
  lbl_plain (asm_f s) fd lbl ->
  find_label lbl (asm_c s) = ok idx ->
  exists idxt,
    find_label lbl (asm_c t) = ok idxt /\
    forall ms mt,
      mt = ms ->
      Rout (st_write_ip idx.+1 (st_update_next ms s))
           (st_write_ip idxt.+1 (st_update_next mt t)).
Proof.
  move=> [fd0 [hfd hf hc hct hrp hdr hle hm]] hfd' hpl hfl.
  move: hfd'; rewrite hfd => -[?]; subst fd0.
  have hfl' : find_label lbl (asm_fd_body fd) = ok idx by rewrite -hc.
  have [hrp' hw] := hpl _ hfl'.
  have [idxt [hf' hrp'' hdr' hle']] := find_label_rep hfl' hrp' hw.
  exists idxt; split.
  + by rewrite hct hc.
  move=> ms mt hmt.
  exists fd; split => //=.
  + by rewrite hc.
  + by rewrite hct hc; exact: hdr'.
  by rewrite hct hc; exact: hle'.
Qed.

Lemma eval_JMP_rep_ref fn' lbl (s0 s0' t0 : asm_state) fnx fdx pos x :
  get_fundef funcs fnx = Some fdx ->
  onth (asm_fd_body fdx) pos = Some x ->
  rep_pos (once_of funcs fnx fdx) fnx (asm_fd_body fdx) pos ->
  ref_to fn' lbl fnx x ->
  asm_m t0 = asm_m s0 ->
  eval_JMP p (fn', lbl) s0 = ok s0' ->
  exists2 t0', eval_JMP p' (fn', lbl) t0 = ok t0' & Rout s0' t0'.
Proof.
  move=> hfdx hx hpx href hm hev.
  have [fd' hfd'] : exists fd', get_fundef funcs fn' = Some fd'.
  + by move: hev; rewrite /eval_JMP; case: get_fundef => // fd'; eauto.
  exact: (eval_JMP_rep hfd' (lbl_plain_ref hfd' hfdx hx hpx href) hm hev).
Qed.

Lemma eval_JMP_rep_ext fn' lbl (s0 s0' t0 : asm_state) fd' e ii :
  get_fundef funcs fn' = Some fd' ->
  onth (asm_fd_body fd') e = Some (MkAI ii (LABEL ExternalLabel lbl)) ->
  asm_m t0 = asm_m s0 ->
  eval_JMP p (fn', lbl) s0 = ok s0' ->
  exists2 t0', eval_JMP p' (fn', lbl) t0 = ok t0' & Rout s0' t0'.
Proof.
  move=> hfd' he hm hev.
  exact: (eval_JMP_rep hfd' (lbl_plain_ext hfd' he) hm hev).
Qed.

Lemma ret_addr_rep s t fd :
  Rout s t ->
  get_fundef funcs (asm_f s) = Some fd ->
  rep_win (once_of funcs (asm_f s) fd) (asm_f s)
    (drop (asm_ip s) (asm_c s)) = None ->
  asm_ip s < size (asm_c s) ->
  return_address_from p' t = return_address_from p s.
Proof.
  move=> hR hfd hw hlt.
  have [fd0 [hfd0 hf hc hct hrp hdr hle hm]] := hR.
  have hR' := Rout_next hR hm hfd hw hlt.
  have [fd1 [_ _ _ _ _ hdr1 _ _]] := hR'.
  rewrite /= in hdr1.
  rewrite !return_address_fromE labels_rep hf.
  by rewrite hdr1 ext_head_rep.
Qed.

Lemma eval_PUSH_rep w (s t s1 : asm_state) :
  asm_m t = asm_m s ->
  eval_PUSH w s = ok s1 ->
  exists2 t1, eval_PUSH w t = ok t1 & asm_m t1 = asm_m s1.
Proof.
  move=> hmt; rewrite /eval_PUSH hmt; t_xrbindP => sp hsp m hm <-.
  by rewrite hsp /= hm /=; eexists.
Qed.

Lemma eval_POP_rep (s t s1 : asm_state) v :
  asm_m t = asm_m s ->
  eval_POP s = ok (s1, v) ->
  exists2 t1, eval_POP t = ok (t1, v) & asm_m t1 = asm_m s1.
Proof.
  move=> hmt; rewrite /eval_POP hmt; t_xrbindP => sp hsp w hw <- <-.
  by rewrite hsp /= hw /=; eexists.
Qed.

Definition decode_ext : Prop :=
  forall w fn' lbl,
    decode_label (label_in_asm_prog p) w = Some (fn', lbl) ->
    exists fd' e ii,
      get_fundef funcs fn' = Some fd' /\
      onth (asm_fd_body fd') e = Some (MkAI ii (LABEL ExternalLabel lbl)).

(* One step of the semantics. *)
Lemma fe_onth (s : asm_state) ii ir :
  onth (asm_c s) (asm_ip s) = Some (MkAI ii ir) ->
  fetch_and_eval p s = eval_instr p ir s.
Proof. by rewrite /fetch_and_eval => ->. Qed.

Lemma fe_onth' (q : asm_prog) (s : asm_state) ii ir :
  onth (asm_c s) (asm_ip s) = Some (MkAI ii ir) ->
  fetch_and_eval q s = eval_instr q ir s.
Proof. by rewrite /fetch_and_eval => ->. Qed.

Lemma body_n_succ endpc n (s : asm_state) x :
  endpc != (asm_f s, asm_ip s) ->
  asmsem_body_n p endpc n.+1 s = ok x ->
  exists s1,
    fetch_and_eval p s = ok s1 /\ asmsem_body_n p endpc n s1 = ok x.
Proof.
  move=> hne; rewrite asmsem_body_nE /asmsem_body (negbTE hne).
  by t_xrbindP => ins s0 hs0 <- /= hrun; exists s0.
Qed.

Lemma body_n_zero endpc (s : asm_state) x :
  endpc != (asm_f s, asm_ip s) ->
  asmsem_body_n p endpc 0 s = ok x ->
  exists s1, fetch_and_eval p s = ok s1 /\ x = inl s1.
Proof.
  move=> hne; rewrite asmsem_body_nE /asmsem_body (negbTE hne).
  by t_xrbindP => ins s0 hs0 <- <-; exists s0.
Qed.

(* A window of the source. *)
Definition wfacts fn fd m r lc o args l1 l2 : Prop :=
  exists ii ii1 ii2 ii3 ii4 ii5 c'',
  [/\ get_fundef funcs fn = Some fd
    , drop m (asm_fd_body fd) =
        rep_window fn ii r lc o args l1 l2 ii1 ii2 ii3 ii4 ii5 ++ c''
    , m <= size (asm_fd_body fd)
    , once_of funcs fn fd l1
    , once_of funcs fn fd l2
    & window_ok r lc o args].

Lemma wfacts_find fn fd m r lc o args l1 l2 :
  wfacts fn fd m r lc o args l1 l2 ->
  find_label l1 (asm_fd_body fd) = ok (m + 4) /\
  find_label l2 (asm_fd_body fd) = ok (m + 2).
Proof.
  move=> [ii [ii1 [ii2 [ii3 [ii4 [ii5 [c'' [_ hc hm o1 o2 _]]]]]]]].
  have [_ _ e2 _ e4 _] := win_onth hc hm.
  have key : forall l k ii' kk,
    once_of funcs fn fd l ->
    onth (asm_fd_body fd) k = Some (MkAI ii' (LABEL kk l)) ->
    find_label l (asm_fd_body fd) = ok k.
  + move=> l k ii' kk /andP [ho _] hk.
    have hcnt : count (is_label l) (asm_fd_body fd) == 1.
    + by rewrite (eq_count (is_label_rep_is_label l)).
    have hP : is_label l (MkAI ii' (LABEL kk l)).
    + by rewrite /is_label /= eqxx.
    have hf := find_unique hcnt hk hP.
    rewrite /find_label /= hf.
    by move: (onth_size hk) => h; rewrite h.
  by split; [exact: key o1 e4|exact: key o2 e2].
Qed.

(* The end of a window, seen from the source. *)
Lemma ENDLOOP_inv lc r l2 k L i2 (s2 s3 : asm_state) :
  loop_cond_commit lc = Some r ->
  (forall (rr : regmap) (rf : rflag_t -> exec bool) (k0 : word reg_size),
     rr r = k0 -> eval_loop_cond rr rf k0 lc = ok (k0 != 0%R)) ->
  asm_loops (asm_m s2) = k :: L ->
  asm_reg (asm_m s2) r = k ->
  find_label l2 (asm_c s2) = ok i2 ->
  eval_ENDLOOP lc l2 s2 = ok s3 ->
  s3 = if k != 0%R
       then
         st_write_ip i2.+1
           (st_update_next
              (mem_write_loops
                 (mem_write_reg MSB_CLEAR r (k - 1)%R (asm_m s2))
                 ((k - 1)%R :: L)) s2)
       else
         st_update_next
           (mem_write_loops (mem_write_reg MSB_CLEAR r k (asm_m s2)) L) s2.
Proof.
  move=> hc hevc hl hr hf; rewrite /eval_ENDLOOP; t_xrbindP => z hz [k0 ks0] hk.
  move: hk; rewrite hl /= => -[? ?]; subst k0 ks0.
  rewrite hc /= (hevc _ _ _ (reg_write_get r k (asm_m s2))) /=.
  case: (k != 0%R) => /=.
  + by rewrite hf /= => -[<-].
  by move=> [<-].
Qed.

Lemma wfacts_onth fn fd m r lc o args l1 l2 :
  wfacts fn fd m r lc o args l1 l2 ->
  [/\ exists ii, onth (asm_fd_body fd) m =
        Some (MkAI ii (BEGINLOOP (LCReg r)))
    , exists ii, onth (asm_fd_body fd) (m + 1) =
        Some (MkAI ii (JMP (fn, l1)))
    , exists ii, onth (asm_fd_body fd) (m + 3) = Some (MkAI ii (AsmOp o args))
    , exists ii, onth (asm_fd_body fd) (m + 4) =
        Some (MkAI ii (LABEL InternalLabel l1))
    & exists ii, onth (asm_fd_body fd) (m + 5) =
        Some (MkAI ii (ENDLOOP lc l2))].
Proof.
  move=> [ii [ii1 [ii2 [ii3 [ii4 [ii5 [c'' [_ hc hm _ _ _]]]]]]]].
  have [e0 e1 _ e3 e4 e5] := win_onth hc hm.
  by split; eexists; eauto.
Qed.

(* The beginning of a window, seen from the source. *)
Lemma enter_src fn fd m r lc o args l1 l2 (s s1 u : asm_state) :
  wfacts fn fd m r lc o args l1 l2 ->
  asm_f s = fn -> asm_c s = asm_fd_body fd -> asm_ip s = m ->
  fetch_and_eval p s = ok s1 ->
  fetch_and_eval p s1 = ok u ->
  [/\ asm_m u = mem_write_loops (asm_m s)
                  (asm_reg (asm_m s) r :: asm_loops (asm_m s))
    , asm_f u = fn, asm_c u = asm_fd_body fd & asm_ip u = m + 5].
Proof.
  move=> hw hf hc hip hs1 hu.
  have [[ii0 h0] [ii1 h1] _ _ _] := wfacts_onth hw.
  have [hf1 _] := wfacts_find hw.
  have [ii [ia [ib [ic [id [ie [c'' [hfd _ _ _ _ _]]]]]]]] := hw.
  have hs1e : s1 = st_update_next
      (mem_write_loops (asm_m s)
         (asm_reg (asm_m s) r :: asm_loops (asm_m s))) s.
  + move: hs1; rewrite (fe_onth (ii := ii0) (ir := BEGINLOOP (LCReg r))).
    + by rewrite /= /eval_BEGINLOOP; t_xrbindP => depth hd hl <-.
    by rewrite hc hip; exact: h0.
  subst s1.
  move: hu; rewrite (fe_onth (ii := ii1) (ir := JMP (fn, l1))); last first.
  + by rewrite /= hc hip -addn1; exact: h1.
  rewrite /= /eval_JMP hfd hf1 /= => -[<-].
  by split => //=; exact: esym (addnS m 4).
Qed.

Lemma begin_src fn fd m r lc o args l1 l2 (s s1 : asm_state) :
  wfacts fn fd m r lc o args l1 l2 ->
  asm_c s = asm_fd_body fd -> asm_ip s = m ->
  fetch_and_eval p s = ok s1 ->
  s1 = st_update_next
         (mem_write_loops (asm_m s)
            (asm_reg (asm_m s) r :: asm_loops (asm_m s))) s.
Proof.
  move=> hw hc hip hs1.
  have [[ii0 h0] _ _ _ _] := wfacts_onth hw.
  move: hs1; rewrite (fe_onth (ii := ii0) (ir := BEGINLOOP (LCReg r))).
  + by rewrite /= /eval_BEGINLOOP; t_xrbindP => depth hd hl <-.
  by rewrite hc hip; exact: h0.
Qed.

Lemma win_size fn fd m r lc o args l1 l2 :
  wfacts fn fd m r lc o args l1 l2 -> m + 6 <= size (asm_fd_body fd).
Proof.
  move=> [ii [ii1 [ii2 [ii3 [ii4 [ii5 [c'' [_ hc hm _ _ _]]]]]]]].
  have := congr1 size hc; rewrite size_drop size_cat size_rep_window => h.
  move: hm => /leP hm; apply/leP.
  by rewrite /subn /addn /= in h |- *; lia.
Qed.

Lemma wfacts_of fn fd m j c'' :
  get_fundef funcs fn = Some fd ->
  m <= size (asm_fd_body fd) ->
  rep_win (once_of funcs fn fd) fn (drop m (asm_fd_body fd)) = Some (j, c'') ->
  exists ii r lc o args l1 l2,
    j = MkAI ii (REP r o args) /\ wfacts fn fd m r lc o args l1 l2.
Proof.
  move=> hfd hm hw.
  case/rep_winP: hw =>
    ii0 [r [lc [o [args [l1 [l2 [ii1 [ii2 [ii3 [ii4 [ii5
    [hc hj ho _]]]]]]]]]]]].
  move: ho => /and4P [o1 o2 _ hwo].
  exists ii0, r, lc, o, args, l1, l2; split => //.
  by exists ii0, ii1, ii2, ii3, ii4, ii5, c''; split.
Qed.

Lemma rep_win_drop6 once fn c j c'' :
  rep_win once fn c = Some (j, c'') -> drop 6 c = c''.
Proof.
  case/rep_winP =>
    ii [r [lc [o [args [l1 [l2 [ii1 [ii2 [ii3 [ii4 [ii5
    [hc _ _ _]]]]]]]]]]]].
  by rewrite hc drop_rep_window.
Qed.

Lemma Rout_exit fd m ii r o args c'' (s t s3 t' : asm_state) :
  Rout s t -> get_fundef funcs (asm_f s) = Some fd -> asm_ip s = m ->
  rep_win (once_of funcs (asm_f s) fd) (asm_f s) (drop m (asm_c s)) =
    Some (MkAI ii (REP r o args), c'') ->
  asm_f s3 = asm_f s -> asm_c s3 = asm_c s -> asm_ip s3 = m + 6 ->
  asm_f t' = asm_f t -> asm_c t' = asm_c t -> asm_ip t' = (asm_ip t).+1 ->
  asm_m t' = asm_m s3 ->
  Rout s3 t'.
Proof.
  move=> [fd0 [hfd0 hf hc hct hrp hdr hle hm]] hfd hip hw hf3 hc3 hip3 hft
    hct' hipt hmt'.
  have ? : fd0 = fd by move: hfd0; rewrite hfd => -[].
  subst fd0.
  have hd6 := rep_win_drop6 hw.
  have hcc : drop (asm_ip t) (asm_c t) =
    MkAI ii (REP r o args) ::
    rep_c window_ok (once_of funcs (asm_f s) fd) (asm_f s) c''.
  + by rewrite hdr hip (rep_c_win hw).
  have hlt := onth_size (onth_of_drop hcc).
  have hdm : drop (m + 6) (asm_c s) = c''.
  + by rewrite addnC -drop_drop hd6.
  exists fd; split.
  + by rewrite hf3.
  + by rewrite hft hf hf3.
  + by rewrite hc3 hc.
  + by rewrite hct' hct hc3 hf3.
  + by rewrite hf3 hc3 hip3 -hip; apply: RPW hrp _; rewrite hip; exact: hw.
  + by rewrite hipt hct' hc3 hf3 hip3 hdm; exact: drop_succ hcc.
  + by rewrite hipt hct'.
  by rewrite hmt'.
Qed.

Lemma Rout_exit2 fd m ii r o args c'' (s t s3 t' : asm_state) :
  get_fundef funcs (asm_f s) = Some fd ->
  asm_f t = asm_f s -> asm_c s = asm_fd_body fd ->
  asm_c t = rep_c window_ok (once_of funcs (asm_f s) fd) (asm_f s) (asm_c s) ->
  rep_pos (once_of funcs (asm_f s) fd) (asm_f s) (asm_c s) m ->
  rep_win (once_of funcs (asm_f s) fd) (asm_f s) (drop m (asm_c s)) =
    Some (MkAI ii (REP r o args), c'') ->
  drop (asm_ip t) (asm_c t) =
    rep_c window_ok (once_of funcs (asm_f s) fd) (asm_f s) (drop m (asm_c s)) ->
  asm_f s3 = asm_f s -> asm_c s3 = asm_c s -> asm_ip s3 = m + 6 ->
  asm_f t' = asm_f t -> asm_c t' = asm_c t -> asm_ip t' = (asm_ip t).+1 ->
  asm_m t' = asm_m s3 ->
  Rout s3 t'.
Proof.
  move=> hfd hf hc hct hrp hw hdr hf3 hc3 hip3 hft hct' hipt hmt'.
  have hd6 := rep_win_drop6 hw.
  have hcc : drop (asm_ip t) (asm_c t) =
    MkAI ii (REP r o args) ::
    rep_c window_ok (once_of funcs (asm_f s) fd) (asm_f s) c''.
  + by rewrite hdr (rep_c_win hw).
  have hlt := onth_size (onth_of_drop hcc).
  have hdm : drop (m + 6) (asm_c s) = c''.
  + by rewrite addnC -drop_drop hd6.
  exists fd; split.
  + by rewrite hf3.
  + by rewrite hft hf hf3.
  + by rewrite hc3 hc.
  + by rewrite hct' hct hc3 hf3.
  + by rewrite hf3 hc3 hip3; apply: RPW hrp hw.
  + by rewrite hipt hct' hc3 hf3 hip3 hdm; exact: drop_succ hcc.
  + by rewrite hipt hct'.
  by rewrite hmt'.
Qed.

Lemma Rin_of fd m ii r o args c'' (s t s5 t' : asm_state) :
  get_fundef funcs (asm_f s) = Some fd ->
  asm_f t = asm_f s -> asm_c s = asm_fd_body fd ->
  asm_c t = rep_c window_ok (once_of funcs (asm_f s) fd) (asm_f s) (asm_c s) ->
  rep_pos (once_of funcs (asm_f s) fd) (asm_f s) (asm_c s) m ->
  rep_win (once_of funcs (asm_f s) fd) (asm_f s) (drop m (asm_c s)) =
    Some (MkAI ii (REP r o args), c'') ->
  drop (asm_ip t) (asm_c t) =
    rep_c window_ok (once_of funcs (asm_f s) fd) (asm_f s) (drop m (asm_c s)) ->
  asm_ip t <= size (asm_c t) ->
  asm_f s5 = asm_f s -> asm_c s5 = asm_c s -> asm_ip s5 = m + 5 ->
  asm_f t' = asm_f t -> asm_c t' = asm_c t -> asm_ip t' = asm_ip t ->
  asm_m s5 =
    mem_write_loops (asm_m t') (asm_reg (asm_m t') r :: asm_loops (asm_m t')) ->
  Rin s5 t'.
Proof.
  move=> hfd hf hc hct hrp hw hdr hle hf5 hc5 hip5 hft hct' hipt hm5.
  exists fd, m, ii, r, o, args, c''; split.
  + by rewrite hf5.
  + by rewrite hft hf hf5.
  + by rewrite hc5 hc.
  + by rewrite hct' hct hc5 hf5.
  + by rewrite hf5 hc5.
  + by rewrite hf5 hc5.
  + exact: hip5.
  split.
  + by rewrite hipt hct' hf5 hc5.
  + by rewrite hipt hct'.
  exact: hm5.
Qed.

Lemma add_succ_3 m : (m + 2).+1 = m + 3.
Proof. by rewrite !addnS. Qed.

Lemma add_succ_4 m : ((m + 2).+1).+1 = m + 4.
Proof. by rewrite !addnS. Qed.

Lemma add_succ_5 m : (((m + 2).+1).+1).+1 = m + 5.
Proof. by rewrite !addnS. Qed.

Lemma add_succ_6 m : (m + 5).+1 = m + 6.
Proof. by rewrite !addnS. Qed.

(* A round of a window, seen from the source. *)
Lemma round_src fn fd m r lc o args l1 l2 endpc (u : asm_state) k L m0 x :
  wfacts fn fd m r lc o args l1 l2 ->
  loop_cond_commit lc = Some r ->
  (forall (rr : regmap) (rf : rflag_t -> exec bool) (k0 : word reg_size),
     rr r = k0 -> eval_loop_cond rr rf k0 lc = ok (k0 != 0%R)) ->
  (forall (m1 : asmmem) (w : word reg_size),
     eval_op o args (mem_write_reg MSB_CLEAR r w m1) =
     Let m' := eval_op o args m1 in ok (mem_write_reg MSB_CLEAR r w m')) ->
  asm_f u = fn -> asm_c u = asm_fd_body fd -> asm_ip u = m + 5 ->
  asm_m u = mem_write_loops m0 (k :: L) ->
  asm_reg m0 r = k -> asm_loops m0 = L -> k != 0%R ->
  (forall i, m <= i -> i <= m + 5 -> endpc != (fn, i)) ->
  asmsem_body_n p endpc 2 u = ok x ->
  exists mA s5,
    [/\ eval_op o args m0 = ok mA
      , x = inl s5
      , asm_m s5 =
          mem_write_loops (mem_write_reg MSB_CLEAR r (k - 1)%R mA)
            ((k - 1)%R :: L)
      , asm_f s5 = fn
      , asm_c s5 = asm_fd_body fd
      & asm_ip s5 = m + 5].
Proof.
  move=> hw hcm hevc hcomm hf hc hip hmu hr hl hk hend H.
  have [_ _ [ii3 h3] [ii4 h4] [ii5 h5]] := wfacts_onth hw.
  have [_ hf2] := wfacts_find hw.
  have hne : endpc != (asm_f u, asm_ip u).
  + by rewrite hf hip; apply: hend; [exact: leq_addr|exact: leqnn].
  have [s1 [hs1 H1]] := body_n_succ hne H.
  have hon5 : onth (asm_c u) (asm_ip u) = Some (MkAI ii5 (ENDLOOP lc l2)).
  + by rewrite hc hip.
  have hs1' : eval_ENDLOOP lc l2 u = ok s1.
  + by rewrite -hs1 (fe_onth hon5).
  have hl' : asm_loops (asm_m u) = k :: L by rewrite hmu.
  have hr' : asm_reg (asm_m u) r = k by rewrite hmu /=.
  have hf2' : find_label l2 (asm_c u) = ok (m + 2) by rewrite hc.
  have hs1e := ENDLOOP_inv hcm hevc hl' hr' hf2' hs1'.
  rewrite hk /= in hs1e.
  have hs1f : asm_f s1 = fn by rewrite hs1e.
  have hs1c : asm_c s1 = asm_fd_body fd by rewrite hs1e.
  have hs1ip : asm_ip s1 = m + 3 by rewrite hs1e /= add_succ_3.
  have hs1m : asm_m s1 =
    mem_write_loops (mem_write_reg MSB_CLEAR r (k - 1)%R (asm_m u))
      ((k - 1)%R :: L) by rewrite hs1e.
  have hne1 : endpc != (asm_f s1, asm_ip s1).
  + by rewrite hs1f hs1ip; apply: hend; [exact: leq_addr|rewrite leq_add2l].
  have [s2 [hs2 H2]] := body_n_succ hne1 H1.
  have hon3 : onth (asm_c s1) (asm_ip s1) = Some (MkAI ii3 (AsmOp o args)).
  + by rewrite hs1c hs1ip.
  have hs2' : eval_instr p (AsmOp o args) s1 = ok s2.
  + by rewrite -hs2 (fe_onth hon3).
  move: hs2'; rewrite /=; t_xrbindP => mB hmB hs2e.
  rewrite hs1m hmu in hmB.
  have e1 : mem_write_reg MSB_CLEAR r (k - 1)%R (mem_write_loops m0 (k :: L)) =
            mem_write_loops (mem_write_reg MSB_CLEAR r (k - 1)%R m0) (k :: L)
    by [].
  rewrite e1 eval_op_loops eval_op_loops hcomm in hmB.
  case hA: (eval_op o args m0) hmB => [mA|e] //= -[hmB].
  have hs2f : asm_f s2 = fn by rewrite -hs2e /=.
  have hs2c : asm_c s2 = asm_fd_body fd by rewrite -hs2e /=.
  have hs2ip : asm_ip s2 = m + 4.
  + by rewrite -hs2e /= hs1ip; exact: esym (addnS m 3).
  have hs2m : asm_m s2 = mB by rewrite -hs2e.
  have hne2 : endpc != (asm_f s2, asm_ip s2).
  + by rewrite hs2f hs2ip; apply: hend; [exact: leq_addr|rewrite leq_add2l].
  have [s5 [hs5 hx]] := body_n_zero hne2 H2.
  have hon4 : onth (asm_c s2) (asm_ip s2) =
              Some (MkAI ii4 (LABEL InternalLabel l1)).
  + by rewrite hs2c hs2ip.
  have hs5e : s5 = st_write_ip (asm_ip s2).+1 s2.
  + by move: hs5; rewrite (fe_onth hon4) /= => -[<-].
  exists mA, s5; split => //.
  + by rewrite hs5e /= hs2m -hmB.
  + by rewrite hs5e /= hs2f.
  + by rewrite hs5e /= hs2c.
  by rewrite hs5e /= hs2ip; exact: esym (addnS m 4).
Qed.

(* The last round of a window, seen from the source. *)
Lemma endz_src fn fd m r lc o args l1 l2 (u : asm_state) k L m0 s3 :
  wfacts fn fd m r lc o args l1 l2 ->
  loop_cond_commit lc = Some r ->
  (forall (rr : regmap) (rf : rflag_t -> exec bool) (k0 : word reg_size),
     rr r = k0 -> eval_loop_cond rr rf k0 lc = ok (k0 != 0%R)) ->
  asm_f u = fn -> asm_c u = asm_fd_body fd -> asm_ip u = m + 5 ->
  asm_m u = mem_write_loops m0 (k :: L) ->
  asm_reg m0 r = k -> asm_loops m0 = L -> k = 0%R ->
  fetch_and_eval p u = ok s3 ->
  [/\ asm_m s3 = m0, asm_f s3 = fn, asm_c s3 = asm_fd_body fd
    & asm_ip s3 = m + 6].
Proof.
  move=> hw hcm hevc hf hc hip hmu hr hl hk hs3.
  have [_ _ _ _ [ii5 h5]] := wfacts_onth hw.
  have [_ hf2] := wfacts_find hw.
  have hon5 : onth (asm_c u) (asm_ip u) = Some (MkAI ii5 (ENDLOOP lc l2)).
  + by rewrite hc hip.
  have hs3' : eval_ENDLOOP lc l2 u = ok s3.
  + by rewrite -hs3 (fe_onth hon5).
  have hl' : asm_loops (asm_m u) = k :: L by rewrite hmu.
  have hr' : asm_reg (asm_m u) r = k by rewrite hmu /=.
  have hf2' : find_label l2 (asm_c u) = ok (m + 2) by rewrite hc.
  have hs3e := ENDLOOP_inv hcm hevc hl' hr' hf2' hs3'.
  have hk0 : (k != 0%R) = false by rewrite hk eqxx.
  rewrite hk0 /= in hs3e.
  rewrite hs3e /=; split => //=.
  + rewrite hmu.
    have -> : mem_write_loops
                (mem_write_reg MSB_CLEAR r k (mem_write_loops m0 (k :: L))) L =
              mem_write_loops (mem_write_reg MSB_CLEAR r k m0) L by [].
    by rewrite (mem_write_reg_same hr) -hl mem_write_loops_self.
  by rewrite hip; exact: add_succ_6.
Qed.

Lemma drop_nil_iff (A : Type) (s : seq A) n : drop n s = [::] <-> size s <= n.
Proof.
  split => [h|h]; last exact: drop_oversize h.
  have := congr1 size h; rewrite size_drop /= => h0.
  by rewrite -subn_eq0 h0.
Qed.

Definition Rres (x y : asm_state + asm_state) : Prop :=
  match x, y with
  | inl s, inl t => Rout s t \/ Rin s t
  | inr s, inr t => asm_m t = asm_m s
  | _, _ => False
  end.

Lemma end_out fn fd s t :
  get_fundef funcs fn = Some fd -> Rout s t ->
  ((fn, size (asm_fd_body fd)) == (asm_f s, asm_ip s)) =
  ((fn, size (asm_fd_body (rep_fd window_ok funcs fn fd))) ==
   (asm_f t, asm_ip t)).
Proof.
  move=> hfd [fd0 [hfd0 hf hc hct hrp hdr hle hm]].
  rewrite !xpair_eqE hf; case: eqP => // e; rewrite !andTb.
  have ? : fd0 = fd by move: hfd0; rewrite -e hfd => -[].
  subst fd0.
  have hle' := rep_pos_le hrp.
  rewrite hct hc in hdr hle; rewrite hc in hle'.
  rewrite rbody_E e.
  apply/idP/idP => /eqP h.
  + have h0 : drop (asm_ip s) (asm_fd_body fd) = [::].
    + by apply/drop_nil_iff; rewrite h.
    rewrite h0 in hdr.
    have hh := (drop_nil_iff _ _).1 hdr.
    by rewrite eqn_leq hh hle.
  have h0 : drop (asm_ip t)
              (rep_c window_ok (once_of funcs (asm_f s) fd) (asm_f s)
                 (asm_fd_body fd)) = [::].
  + by apply/drop_nil_iff; rewrite h.
  rewrite h0 in hdr.
  have h1 := rep_c_nil_inv (esym hdr).
  have hh := (drop_nil_iff _ _).1 h1.
  by rewrite eqn_leq hh hle'.
Qed.

Definition claim endpc1 endpc2 (s t : asm_state) n : Prop :=
  forall x,
    asmsem_body_n p endpc1 n s = ok x ->
    exists y, asmsem_body p' endpc2 t = ok y /\ Rres x y.

Lemma claim_win_z (hspec : rep_window_spec) endpc1 endpc2 fd s t m ii r lc o
  args l1 l2 c'' :
  Rout s t -> get_fundef funcs (asm_f s) = Some fd -> asm_ip s = m ->
  wfacts (asm_f s) fd m r lc o args l1 l2 ->
  rep_win (once_of funcs (asm_f s) fd) (asm_f s) (drop m (asm_c s)) =
    Some (MkAI ii (REP r o args), c'') ->
  asm_reg (asm_m s) r = 0%R ->
  (forall i, m <= i -> i <= m + 5 -> endpc1 != (asm_f s, i)) ->
  ((endpc1 == (asm_f s, asm_ip s)) = (endpc2 == (asm_f t, asm_ip t))) ->
  claim endpc1 endpc2 s t 2.
Proof.
  move=> hR hfd hip hwin hw hz hend hendo x H.
  have [ii0 [ia [ib [ic [id [ie [cc [_ _ _ _ _ hwok]]]]]]]] := hwin.
  have [hrep hcm hevc hpres hcomm] := hspec _ _ _ _ hwok.
  have [fd0 [hfd0 hft hc hct hrp hdr hle hmt]] := hR.
  have ? : fd0 = fd by move: hfd0; rewrite hfd => -[].
  subst fd0.
  have hne0 : endpc1 != (asm_f s, asm_ip s).
  + by rewrite hip; exact: hend m (leqnn _) (leq_addr _ _).
  have [s1 [hs1 H1]] := body_n_succ hne0 H.
  have hs1e := begin_src hwin hc hip hs1.
  have hne1 : endpc1 != (asm_f s1, asm_ip s1).
  + rewrite hs1e /= hip -addn1.
    by apply: hend; [exact: leq_addr|rewrite leq_add2l].
  have [u [hu H2]] := body_n_succ hne1 H1.
  have [hmu hfu hcu hipu] := enter_src hwin (erefl _) hc hip hs1 hu.
  have hne2 : endpc1 != (asm_f u, asm_ip u).
  + by rewrite hfu hipu; apply: hend; [exact: leq_addr|exact: leqnn].
  have [s3 [hs3 hx]] := body_n_zero hne2 H2.
  have [hm3 hf3 hc3 hip3] := endz_src hwin hcm hevc hfu hcu hipu hmu
    (erefl _) (erefl _) hz hs3.
  have hcc : drop (asm_ip t) (asm_c t) =
    MkAI ii (REP r o args) ::
    rep_c window_ok (once_of funcs (asm_f s) fd) (asm_f s) c''.
  + by rewrite hdr hip (rep_c_win hw).
  have hon_t := onth_of_drop hcc.
  have hnt : endpc2 != (asm_f t, asm_ip t) by rewrite hendo in hne0.
  exists (inl (st_update_next (asm_m t) t)); split.
  + rewrite /asmsem_body (negbTE hnt) (fe_onth' p' hon_t) /= /eval_REP.
    by rewrite hrep /= hmt hz eqxx /=.
  rewrite hx /=; left.
  have hc3' : asm_c s3 = asm_c s by rewrite hc3 hc.
  apply: (Rout_exit hR hfd hip hw hf3 hc3' hip3) => //=.
  by rewrite hm3 hmt.
Qed.

Lemma claim_win_nz (hspec : rep_window_spec) endpc1 endpc2 fd s t m ii r lc o
  args l1 l2 c'' :
  Rout s t -> get_fundef funcs (asm_f s) = Some fd -> asm_ip s = m ->
  wfacts (asm_f s) fd m r lc o args l1 l2 ->
  rep_win (once_of funcs (asm_f s) fd) (asm_f s) (drop m (asm_c s)) =
    Some (MkAI ii (REP r o args), c'') ->
  asm_reg (asm_m s) r != 0%R ->
  (forall i, m <= i -> i <= m + 5 -> endpc1 != (asm_f s, i)) ->
  ((endpc1 == (asm_f s, asm_ip s)) = (endpc2 == (asm_f t, asm_ip t))) ->
  claim endpc1 endpc2 s t 4.
Proof.
  move=> hR hfd hip hwin hw hz hend hendo x H.
  have [ii0 [ia [ib [ic [id [ie [cc [_ _ _ _ _ hwok]]]]]]]] := hwin.
  have [hrep hcm hevc hpres hcomm] := hspec _ _ _ _ hwok.
  have [fd0 [hfd0 hft hc hct hrp hdr hle hmt]] := hR.
  have ? : fd0 = fd by move: hfd0; rewrite hfd => -[].
  subst fd0.
  have hne0 : endpc1 != (asm_f s, asm_ip s).
  + by rewrite hip; exact: hend m (leqnn _) (leq_addr _ _).
  have [s1 [hs1 H1]] := body_n_succ hne0 H.
  have hs1e := begin_src hwin hc hip hs1.
  have hne1 : endpc1 != (asm_f s1, asm_ip s1).
  + rewrite hs1e /= hip -addn1.
    by apply: hend; [exact: leq_addr|rewrite leq_add2l].
  have [u [hu H2]] := body_n_succ hne1 H1.
  have [hmu hfu hcu hipu] := enter_src hwin (erefl _) hc hip hs1 hu.
  have [mA [s5 [hA hx hm5 hf5 hc5 hip5]]] := round_src hwin hcm hevc hcomm hfu
    hcu hipu hmu (erefl _) (erefl _) hz hend H2.
  have hcc : drop (asm_ip t) (asm_c t) =
    MkAI ii (REP r o args) ::
    rep_c window_ok (once_of funcs (asm_f s) fd) (asm_f s) c''.
  + by rewrite hdr hip (rep_c_win hw).
  have hon_t := onth_of_drop hcc.
  have hnt : endpc2 != (asm_f t, asm_ip t) by rewrite hendo in hne0.
  have hpr := hpres _ _ hA.
  exists (inl (st_write_ip (asm_ip t)
    (st_update_next
       (mem_write_reg MSB_CLEAR r (asm_reg (asm_m s) r - 1)%R mA) t))).
  split.
  + rewrite /asmsem_body (negbTE hnt) (fe_onth' p' hon_t) /= /eval_REP.
    by rewrite hrep /= hmt (negbTE hz) hA /= hpr.
  rewrite hx /=; right.
  rewrite -hip in hw.
  apply: (Rin_of (m := asm_ip s) hfd hft hc hct hrp hw hdr hle) => //=.
  + by rewrite hc5 hc.
  + by rewrite hip5 hip.
  by rewrite hm5 reg_write_get /= (eval_op_loops_eq hA).
Qed.

Lemma claim_in (hspec : rep_window_spec) endpc1 endpc2 fd s t :
  Rin s t -> get_fundef funcs (asm_f s) = Some fd ->
  (forall i, i < size (asm_c s) -> endpc1 != (asm_f s, i)) ->
  (forall i, i < size (asm_c t) -> endpc2 != (asm_f t, i)) ->
  exists n, claim endpc1 endpc2 s t n.
Proof.
  move=> [fd0 [m [ii [r [o [args [c'' [hfd0 hft hc hct hrp hw hip
    [hdr hle hms]]]]]]]]] hfd hend1 hend2.
  have ? : fd0 = fd by move: hfd0; rewrite hfd => -[].
  subst fd0.
  have hm : m <= size (asm_fd_body fd) by rewrite -hc; exact: rep_pos_le hrp.
  have hw' : rep_win (once_of funcs (asm_f s) fd) (asm_f s)
               (drop m (asm_fd_body fd)) =
             Some (MkAI ii (REP r o args), c'').
  + by move: hw; rewrite hc.
  have [ii' [r' [lc [o' [args' [l1 [l2 [hj hwin]]]]]]]] := wfacts_of hfd hm hw'.
  case: hj => ??? ?; subst ii' r' o' args'.
  have [ii0 [ia [ib [ic [id [ie [cc [_ _ _ _ _ hwok]]]]]]]] := hwin.
  have [hrep hcm hevc hpres hcomm] := hspec _ _ _ _ hwok.
  have hs6 := win_size hwin.
  have hend : forall i, m <= i -> i <= m + 5 -> endpc1 != (asm_f s, i).
  + move=> i _ hi; apply: hend1; rewrite hc.
    by apply: leq_trans hs6; rewrite -add_succ_6.
  have hne : endpc1 != (asm_f s, asm_ip s).
  + by rewrite hip; exact: hend (m + 5) (leq_addr _ _) (leqnn _).
  have hcc : drop (asm_ip t) (asm_c t) =
    MkAI ii (REP r o args) ::
    rep_c window_ok (once_of funcs (asm_f s) fd) (asm_f s) c''.
  + by rewrite hdr (rep_c_win hw).
  have hon_t := onth_of_drop hcc.
  have hnt : endpc2 != (asm_f t, asm_ip t) by exact: hend2 _ (onth_size hon_t).
  case hz: (asm_reg (asm_m t) r == 0%R).
  + exists 0 => x H.
    have [s3 [hs3 hx]] := body_n_zero hne H.
    have [hm3 hf3 hc3 hip3] := endz_src hwin hcm hevc (erefl _) hc hip hms
      (erefl _) (erefl _) (eqP hz) hs3.
    exists (inl (st_update_next (asm_m t) t)); split.
    + rewrite /asmsem_body (negbTE hnt) (fe_onth' p' hon_t) /= /eval_REP.
      by rewrite hrep /= hz /=.
    rewrite hx /=; left.
    have hc3' : asm_c s3 = asm_c s by rewrite hc3 hc.
    refine (Rout_exit2 (t' := st_update_next (asm_m t) t)
              hfd hft hc hct hrp hw hdr hf3 hc3' hip3 erefl erefl erefl _).
    by rewrite /= hm3.
  exists 2 => x H.
  have [mA [s5 [hA hx hm5 hf5 hc5 hip5]]] := round_src hwin hcm hevc hcomm
    (erefl _) hc hip hms (erefl _) (erefl _) (negbT hz) hend H.
  have hpr := hpres _ _ hA.
  exists (inl (st_write_ip (asm_ip t)
    (st_update_next (mem_write_reg MSB_CLEAR r (asm_reg (asm_m t) r - 1)%R mA)
       t))); split.
  + rewrite /asmsem_body (negbTE hnt) (fe_onth' p' hon_t) /= /eval_REP.
    by rewrite hrep /= hz hA /= hpr.
  rewrite hx /=; right.
  apply: (Rin_of (m := m) hfd hft hc hct hrp hw hdr hle) => //=.
  + by rewrite hc5 hc.
  by rewrite hm5 reg_write_get /= (eval_op_loops_eq hA).
Qed.

Definition step_plain_spec : Prop :=
  forall s t ii ir s' fd,
    Rout s t ->
    get_fundef funcs (asm_f s) = Some fd ->
    onth (asm_c s) (asm_ip s) = Some (MkAI ii ir) ->
    rep_win (once_of funcs (asm_f s) fd) (asm_f s)
      (drop (asm_ip s) (asm_c s)) = None ->
    eval_instr p ir s = ok s' ->
    exists2 t', eval_instr p' ir t = ok t' & Rout s' t'.

Lemma claim_out (hstep : step_plain_spec) (hspec : rep_window_spec) endpc1
  endpc2 fd s t :
  Rout s t -> get_fundef funcs (asm_f s) = Some fd ->
  (forall i, i < size (asm_c s) -> endpc1 != (asm_f s, i)) ->
  ((endpc1 == (asm_f s, asm_ip s)) = (endpc2 == (asm_f t, asm_ip t))) ->
  exists n, claim endpc1 endpc2 s t n.
Proof.
  move=> hR hfd hend1 hendo.
  have [fd0 [hfd0 hft hc hct hrp hdr hle hmt]] := hR.
  have ? : fd0 = fd by move: hfd0; rewrite hfd => -[].
  subst fd0.
  case hs: (endpc1 == (asm_f s, asm_ip s)).
  + exists 0 => x H.
    move: H; rewrite asmsem_body_nE /asmsem_body hs /= => -[<-].
    exists (inr t); split.
    + by rewrite /asmsem_body -hendo hs /=.
    by rewrite /=.
  have hne1 : endpc1 != (asm_f s, asm_ip s) by apply/negbT.
  have hne2 : endpc2 != (asm_f t, asm_ip t) by rewrite -hendo.
  case hon: (onth (asm_c s) (asm_ip s)) => [[ii ir]|].
  2: {
    exists 0 => x H.
    have [s1 [hs1 _]] := body_n_zero hne1 H.
    by move: hs1; rewrite /fetch_and_eval hon.
  }
  case hw: (rep_win (once_of funcs (asm_f s) fd) (asm_f s)
              (drop (asm_ip s) (asm_c s))) => [[j c'']|].
  + have hm : asm_ip s <= size (asm_fd_body fd).
    + by rewrite -hc; exact: rep_pos_le hrp.
    have hw' : rep_win (once_of funcs (asm_f s) fd) (asm_f s)
                 (drop (asm_ip s) (asm_fd_body fd)) = Some (j, c'').
    + by move: hw; rewrite hc.
    have [ii' [r [lc [o [args [l1 [l2 [hj hwin]]]]]]]] := wfacts_of hfd hm hw'.
    subst j.
    have hs6 := win_size hwin.
    have hend : forall i, asm_ip s <= i -> i <= asm_ip s + 5 ->
      endpc1 != (asm_f s, i).
    + move=> i _ hi; apply: hend1; rewrite hc.
      by apply: leq_trans hs6; rewrite -add_succ_6.
    case hz: (asm_reg (asm_m s) r == 0%R).
    + exists 2.
      exact: (claim_win_z hspec hR hfd (erefl _) hwin hw (eqP hz) hend hendo).
    exists 4.
    exact: (claim_win_nz hspec hR hfd (erefl _) hwin hw (negbT hz) hend hendo).
  exists 0 => x H.
  have [s1 [hs1 hx]] := body_n_zero hne1 H.
  have hev : eval_instr p ir s = ok s1 by rewrite -hs1 (fe_onth hon).
  have [t' ht' hR'] := hstep _ _ _ _ _ _ hR hfd hon hw hev.
  have hcc : drop (asm_ip t) (asm_c t) =
    MkAI ii ir :: rep_c window_ok (once_of funcs (asm_f s) fd) (asm_f s)
                    (drop (asm_ip s).+1 (asm_c s)).
  + by rewrite hdr (onth_drop_cons hon) rep_c_plain // -(onth_drop_cons hon).
  have hon_t := onth_of_drop hcc.
  exists (inl t'); split.
  + by rewrite /asmsem_body (negbTE hne2) (fe_onth' p' hon_t) ht' /=.
  by rewrite hx /=; left.
Qed.

Lemma step_plain s t ii ir s' fd :
  decode_ext ->
  Rout s t ->
  get_fundef funcs (asm_f s) = Some fd ->
  onth (asm_c s) (asm_ip s) = Some (MkAI ii ir) ->
  rep_win (once_of funcs (asm_f s) fd) (asm_f s)
    (drop (asm_ip s) (asm_c s)) = None ->
  eval_instr p ir s = ok s' ->
  exists2 t', eval_instr p' ir t = ok t' & Rout s' t'.
Proof.
  move=> hext hR hfd hon hw.
  have hlt : asm_ip s < size (asm_c s) := onth_size hon.
  have [fd0 [hfd0 hft hc hct hrp hdr hle hmt]] := hR.
  move: hfd0; rewrite hfd => -[?]; subst fd0.
  have hon' : onth (asm_fd_body fd) (asm_ip s) = Some (MkAI ii ir).
  + by rewrite -hc.
  have hrp' : rep_pos (once_of funcs (asm_f s) fd) (asm_f s)
                (asm_fd_body fd) (asm_ip s).
  + by rewrite -hc.
  have hn : forall ms mt, mt = ms ->
    Rout (st_update_next ms s) (st_update_next mt t).
  + by move=> ms mt h; exact: Rout_next hR h hfd hw hlt.
  case: ir hon hon' =>
    [|k l|dst l|d|d|l c|d l|l||o args|o|ty a|z a|c|c l|r o args]
    hon hon' /=.
  + by move=> [<-]; eexists; first reflexivity; exact: hn _ _ hmt.
  + by move=> [<-]; eexists; first reflexivity; exact: hn _ _ hmt.
  + case hl: encode_label => [w|] // [<-].
    rewrite labels_rep hft hl /=.
    eexists; first reflexivity.
    by apply: hn; rewrite hmt.
  + case: d hon hon' => fn' l' hon hon' hev.
    have href : ref_to fn' l' (asm_f s) (MkAI ii (JMP (fn', l'))).
    + by rewrite /ref_to /rep_jumps_to /= !eqxx.
    have [t0 h1 h2] := eval_JMP_rep_ref hfd hon' hrp' href hmt hev.
    by exists t0.
  + t_xrbindP => wd v hv hwd.
    case hd: decode_label => [[fn' l']|] // hev.
    rewrite hmt hv /= hwd /= labels_rep hd /=.
    have [fd' [e [ii' [hfd' he]]]] := hext _ _ _ hd.
    exact: eval_JMP_rep_ext hfd' he hmt hev.
  + rewrite /eval_Jcc; t_xrbindP => b hb.
    have hb' : eval_cond_mem t c = ok b by rewrite hmt.
    rewrite /eval_Jcc hb' /=.
    case: b {hb hb'}.
    + t_xrbindP => idx hidx <-.
      have href : ref_to (asm_f s) l (asm_f s) (MkAI ii (Jcc l c)).
      + by rewrite /ref_to /rep_refers_to /= !eqxx.
      have hpl := lbl_plain_ref hfd hfd hon' hrp' href.
      have [idxt [hidxt hj]] := Rout_jump hR hfd hpl hidx.
      rewrite hidxt /=.
      eexists; first reflexivity.
      exact: hj _ _ hmt.
    move=> [<-].
    eexists; first reflexivity.
    exact: hn _ _ hmt.
  + case: l hon hon' => fn' l' hon hon' hev.
    have href : ref_to fn' l' (asm_f s) (MkAI ii (JAL d (fn', l'))).
    + by rewrite /ref_to /rep_jumps_to /= !eqxx.
    move: hev; case hra: return_address_from => [ra|] // hev.
    rewrite (ret_addr_rep hR hfd hw hlt) hra /=.
    have hm0 : asm_m (st_update_next (veneer_kill
                (mem_write_reg MSB_CLEAR d ra t)) t) =
               asm_m (st_update_next (veneer_kill
                (mem_write_reg MSB_CLEAR d ra s)) s).
    + by rewrite /= hmt.
    exact: eval_JMP_rep_ref hfd hon' hrp' href hm0 hev.
  + case: l hon hon' => fn' l' hon hon' hev.
    have href : ref_to fn' l' (asm_f s) (MkAI ii (CALL (fn', l'))).
    + by rewrite /ref_to /rep_jumps_to /= !eqxx.
    move: hev; case hra: return_address_from => [ra|] //.
    t_xrbindP => s1 hs1 hev.
    have [t1 ht1 hm1] := eval_PUSH_rep hmt hs1.
    rewrite (ret_addr_rep hR hfd hw hlt) hra /= ht1 /=.
    have hm0 : asm_m (st_veneer t1) = asm_m (st_veneer s1).
    + by rewrite /st_veneer /= hm1.
    exact: eval_JMP_rep_ref hfd hon' hrp' href hm0 hev.
  + t_xrbindP => -[s1 dst] hs1.
    case hd: decode_label => [[fn' l']|] // hev.
    have [t1 ht1 hm1] := eval_POP_rep hmt hs1.
    rewrite ht1 /= labels_rep hd /=.
    have [fd' [e [ii' [hfd' he]]]] := hext _ _ _ hd.
    exact: eval_JMP_rep_ext hfd' he hm1 hev.
  + t_xrbindP => m hm <-.
    rewrite hmt hm /=.
    eexists; first reflexivity.
    exact: hn _ _ erefl.
  + t_xrbindP => m hm <-.
    rewrite hmt hm /=.
    eexists; first reflexivity.
    exact: hn _ _ erefl.
  + by move=> [<-]; eexists; first reflexivity; exact: hn _ _ hmt.
  + by move=> [<-]; eexists; first reflexivity; exact: hn _ _ hmt.
  + rewrite /eval_BEGINLOOP; t_xrbindP => depth hdepth hu <-.
    rewrite /eval_BEGINLOOP hmt hdepth /= hu /=.
    eexists; first reflexivity.
    exact: hn _ _ erefl.
  + rewrite /eval_ENDLOOP; t_xrbindP => z hz [k ks] hk.
    rewrite /= hmt hz hk /=.
    case: eval_loop_cond => [b|e] //=.
    case: b.
    + t_xrbindP => idx hidx <-.
      have href : ref_to (asm_f s) l (asm_f s) (MkAI ii (ENDLOOP c l)).
      + by rewrite /ref_to /rep_refers_to /= !eqxx.
      have hpl := lbl_plain_ref hfd hfd hon' hrp' href.
      have [idxt [hidxt hj]] := Rout_jump hR hfd hpl hidx.
      rewrite hidxt /=.
      eexists; first reflexivity.
      exact: hj _ _ erefl.
    move=> [<-].
    eexists; first reflexivity.
    exact: hn _ _ erefl.
  rewrite /eval_REP; t_xrbindP => hu.
  rewrite /eval_REP hmt hu /=.
  case: ifP => hz.
  + move=> [<-].
    eexists; first reflexivity.
    exact: hn _ _ erefl.
  t_xrbindP => m hm <-.
  rewrite hm /=.
  eexists; first reflexivity.
  exact: Rout_stay hR erefl.
Qed.

Lemma ends_ok fn fd s t :
  get_fundef funcs fn = Some fd -> (Rout s t \/ Rin s t) ->
  (forall i, i < size (asm_c s) ->
     (fn, size (asm_fd_body fd)) != (asm_f s, i)) /\
  (forall i, i < size (asm_c t) ->
     (fn, size (asm_fd_body (rep_fd window_ok funcs fn fd))) !=
     (asm_f t, i)).
Proof.
  move=> hfd hR.
  have [fd0 [hfd0 hft hc hct]] : exists fd0,
    [/\ get_fundef funcs (asm_f s) = Some fd0, asm_f t = asm_f s,
        asm_c s = asm_fd_body fd0 &
        asm_c t = rep_c window_ok (once_of funcs (asm_f s) fd0) (asm_f s)
                    (asm_c s)].
  + case: hR => [[fd0 [h1 h2 h3 h4 _]]|[fd0 [m [ii [r [o [args [c''
      [h1 h2 h3 h4 _]]]]]]]]]; by exists fd0.
  split.
  + move=> i hi; rewrite xpair_eqE; case: eqP => //= e.
    have ? : fd0 = fd by move: hfd0; rewrite -e hfd => -[].
    subst fd0.
    by rewrite hc in hi; rewrite (gtn_eqF hi).
  move=> i hi; rewrite xpair_eqE hft; case: eqP => //= e.
  have ? : fd0 = fd by move: hfd0; rewrite -e hfd => -[].
  subst fd0.
  have hi' : i < size (asm_fd_body (rep_fd window_ok funcs fn fd)).
  + by rewrite hct hc -e in hi; exact: hi.
  by rewrite (gtn_eqF hi').
Qed.

Lemma sim_pure (hstep : step_plain_spec) (hspec : rep_window_spec) fn fd s t :
  get_fundef funcs fn = Some fd -> (Rout s t \/ Rin s t) ->
  exists n,
    claim (fn, size (asm_fd_body fd))
      (fn, size (asm_fd_body (rep_fd window_ok funcs fn fd))) s t n.
Proof.
  move=> hfd hR.
  have [h1 h2] := ends_ok hfd hR.
  case: hR => hR.
  + have [fd0 [h _ _ _ _ _ _ _]] := hR.
    exact (claim_out hstep hspec hR h h1 (end_out hfd hR)).
  have [fd0 [m [ii [r [o [args [c'' [h _ _ _ _ _ _ _]]]]]]]] := hR.
  exact (claim_in hspec hR h h1 h2).
Qed.

Lemma label_in_asm_cons i c :
  label_in_asm (i :: c) =
  if asmi_i i is LABEL ExternalLabel l then l :: label_in_asm c
  else label_in_asm c.
Proof.
  rewrite /label_in_asm /=; case: i => ii ir.
  by case: ir => //= k l; case: k.
Qed.

Lemma label_in_asm_onth body lbl :
  lbl \in label_in_asm body ->
  exists e ii, onth body e = Some (MkAI ii (LABEL ExternalLabel lbl)).
Proof.
  elim: body => [|[ii ir] body ih].
  + by rewrite /label_in_asm /= in_nil.
  rewrite label_in_asm_cons /=.
  case: ir => [|k l|dst l|d|d|l c|d l|l||o a|o|t a|z a|c|c l|r o a] /=;
    try by move=> h; have [e [ii' h']] := ih h; exists e.+1, ii'.
  case: k => /=.
  + by move=> h; have [e [ii' h']] := ih h; exists e.+1, ii'.
  rewrite inE => /orP [/eqP ->|h].
  + by exists 0, ii.
  by have [e [ii' h']] := ih h; exists e.+1, ii'.
Qed.

Lemma label_prog_in (l : seq (funname * asm_fundef)) fn' lbl :
  (fn', lbl) \in
    [seq (f.1, lb) | f <- l, lb <- label_in_asm (asm_fd_body f.2)] ->
  exists f,
    List.In f l /\ f.1 = fn' /\ lbl \in label_in_asm (asm_fd_body f.2).
Proof.
  elim: l => [|f l ih] //=.
  rewrite mem_cat => /orP [h|h].
  + case/mapP: h => lb hlb [e1 e2].
    by exists f; split; [left|split; [rewrite e1|rewrite e2]].
  have [f' [h1 h2]] := ih h.
  by exists f'; split; [right|].
Qed.

Lemma decode_ext_of :
  uniq [seq f.1 | f <- funcs] ->
  (forall w r,
     decode_label (label_in_asm_prog p) w = Some r ->
     r \in label_in_asm_prog p) ->
  decode_ext.
Proof.
  move=> huniq hdec w fn' lbl hd.
  have hin := hdec _ _ hd.
  have [[fn1 fd1] [hIn [/= hf1 hl]]] := label_prog_in hin.
  have [e [ii he]] := label_in_asm_onth hl.
  have hg : get_fundef funcs fn' = Some fd1.
  + by rewrite -hf1; exact: mem_uniq_assoc hIn huniq.
  by exists fd1, e, ii.
Qed.

End SIM.

End SCAN.

Lemma xrutt_iter_nl {E1 E2 : Type -> Type} {I1 I2 R1 R2 : Type}
  (EE1 : forall X, E1 X -> bool) (EE2 : forall X, E2 X -> bool)
  (REv : forall A B, E1 A -> E2 B -> Prop)
  (RAns : forall A B, E1 A -> A -> E2 B -> B -> Prop)
  (RI : I1 -> I2 -> Prop) (RR : R1 -> R2 -> Prop)
  (body1 : I1 -> itree E1 (I1 + R1)) (body2 : I2 -> itree E2 (I2 + R2)) :
  (forall j1 j2, RI j1 j2 ->
     exists n,
       xrutt EE1 EE2 REv RAns (sum_rel RI RR) (iter_n body1 n j1) (body2 j2)) ->
  forall i1 i2, RI i1 i2 ->
    xrutt EE1 EE2 REv RAns RR (ITree.iter body1 i1) (ITree.iter body2 i2).
Proof.
  move=> hbody; ginit; gcofix CIH; move=> i1 i2 hI.
  case: (hbody _ _ hI) => n hn.
  rewrite (unfold_iter body2 i2) (unfold_iter_n body1 n).
  eapply gpaco2_uclo; [|eapply xrutt_clo_bind|]; eauto with paco.
  econstructor; eauto. intros u1 u2 hu. gfinal. right.
  inversion hu; subst.
  + pstep; red; econstructor; right; apply: CIH; auto.
  pstep; red; econstructor; assumption.
Qed.

Section FINAL.

Context
  {E E0 : Type -> Type}
  {wE : with_Error E E0}
  (REv : forall A B : Type, E A -> E B -> Prop)
  (RAns : forall A B : Type, E A -> A -> E B -> B -> Prop).

Lemma rep_iasmsem window_ok (hspec : rep_window_spec window_ok)
  (p : asm_prog) fn fd (s t : asm_state) :
  step_plain_spec window_ok p ->
  get_fundef (asm_funcs p) fn = Some fd ->
  (Rout window_ok p s t \/ Rin window_ok p s t) ->
  xrutt (errcutoff (is_error wE)) nocutoff REv RAns
    (fun s1 t1 : asm_state => asm_m t1 = asm_m s1)
    (iasmsem p (fn, size (asm_fd_body fd)) s)
    (iasmsem (rep_prog window_ok p)
       (fn, size (asm_fd_body (rep_fd window_ok (asm_funcs p) fn fd))) t).
Proof.
  move=> hstep hfd hR; rewrite /iasmsem.
  apply: (xrutt_iter_nl
    (RI := fun s1 t1 => Rout window_ok p s1 t1 \/ Rin window_ok p s1 t1))
    => // s1 t1 hR1.
  have [n hn] := sim_pure hstep hspec hfd hR1.
  exists n.
  have hl := i_asmsem_body_n (E := E) (E0 := E0) (wE := wE) p
               (fn, size (asm_fd_body fd)) n s1.
  have hr := i_asmsem_body (E := E) (E0 := E0) (wE := wE)
               (rep_prog window_ok p)
               (fn, size (asm_fd_body (rep_fd window_ok (asm_funcs p) fn fd)))
               t1.
  rewrite hl hr.
  case hrun: (asmsem_body_n p (fn, size (asm_fd_body fd)) n s1) => [x|e] /=.
  + have [y [hy hres]] := hn x hrun.
    rewrite hy /=.
    apply: xrutt_Ret.
    case: x hrun hres => a hrun1 hres1; case: y hy hres1 => b hy1 hres2 //=.
    + by constructor.
    by constructor.
  apply: xrutt_CutL.
  by rewrite /errcutoff /is_error /subevent /resum /fromErr mid12.
Qed.

Theorem rep_prog_exportcall window_ok (hspec : rep_window_spec window_ok)
  (p : asm_prog)
  (huniq : uniq [seq f.1 | f <- asm_funcs p])
  (hdec : forall w r,
     decode_label (label_in_asm_prog p) w = Some r ->
     r \in label_in_asm_prog p)
  fn (m : asmmem) :
  xrutt (errcutoff (is_error wE)) nocutoff REv RAns (@eq asmmem)
    (iasmsem_exportcall p fn m)
    (iasmsem_exportcall (rep_prog window_ok p) fn m).
Proof.
  have hext : decode_ext p := decode_ext_of huniq hdec.
  have hstep : step_plain_spec window_ok p :=
    fun s t ii ir s' fd hR hfd hon hw hev =>
      step_plain hext hR hfd hon hw hev.
  rewrite /iasmsem_exportcall.
  case hfd: (get_fundef (asm_funcs p) fn) => [fd|] /=; last first.
  + rewrite bind_throw; apply: xrutt_CutL.
    by rewrite /errcutoff /is_error /subevent /resum /fromErr mid12.
  rewrite bind_ret_l (get_fundef_rep window_ok p fn) hfd /= bind_ret_l.
  have e1 : asm_fd_export (rep_fd window_ok (asm_funcs p) fn fd) =
            asm_fd_export fd := erefl.
  have e2 : check_call_conv (rep_fd window_ok (asm_funcs p) fn fd) =
            check_call_conv fd := erefl.
  rewrite e1 e2.
  apply: (xrutt_bind (RR := fun _ _ => True)).
  + case: (asm_fd_export fd) => /=.
    + exact: xrutt_Ret.
    apply: xrutt_CutL.
    by rewrite /errcutoff /is_error /subevent /resum /fromErr mid12.
  move=> _ _ _.
  apply: (xrutt_bind (RR := fun _ _ => True)).
  + case: (check_call_conv fd) => /=.
    + exact: xrutt_Ret.
    apply: xrutt_CutL.
    by rewrite /errcutoff /is_error /subevent /resum /fromErr mid12.
  move=> _ _ _.
  apply: (xrutt_bind (RR := fun s1 t1 : asm_state => asm_m t1 = asm_m s1)).
  + refine (rep_iasmsem hspec hstep hfd _).
    left.
    exists fd; split => //=.
    + exact: RP0.
    by rewrite !drop0.
  move=> s1 t1 hm.
  rewrite hm.
  apply: (xrutt_bind (RR := fun _ _ => True)).
  + case: (all _ callee_saved) => /=.
    + exact: xrutt_Ret.
    apply: xrutt_CutL.
    by rewrite /errcutoff /is_error /subevent /resum /fromErr mid12.
  move=> _ _ _.
  apply: (xrutt_bind (RR := fun _ _ => True)).
  + case: (_ == _) => /=.
    + exact: xrutt_Ret.
    apply: xrutt_CutL.
    by rewrite /errcutoff /is_error /subevent /resum /fromErr mid12.
  move=> _ _ _.
  by apply: xrutt_Ret.
Qed.

End FINAL.

End PROOF.
