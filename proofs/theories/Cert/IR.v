(** * A block IR and its checker (M3)

    A function of the export is, by conversion, a tree of the blocks of [Arith/Blocks.v] inside
    [let]s ([Fp.let], [Sym.scope]: [comp (pair X iden) body]).  [blk] is that tree, [compile] writes
    its Simplicity term, and [acheck] runs it on an abstract input: each word is a bound and its
    field element as a ring expression over the input's field elements.  [acheck] checks every
    block's precondition (products below [CRT_MAX], sums below [p_s], ...) on the bounds.

    [acheck_sound] is proven once, for every input, one case per block from its lemma.  A
    function's lemma is then [compile ir = F] (by conversion) and [acheck ir A = Some R] (by
    [vm_compute]): the kernel never runs the program itself. *)

From Stdlib Require Import ZArith Bool List Lia.
From Groth16 Require Import Simplicity.Value Simplicity.Jets Simplicity.Term Simplicity.Layout.
From Groth16 Require Import Arith.Constants Arith.Montgomery Arith.Blocks Cert.Zp.
Import ListNotations.
Open Scope Z_scope.

(** ** Field elements as expressions *)

Inductive pexpr : Type :=
| PVar (n : nat)
| PConst (c : Z)
| PAdd (a b : pexpr)
| PMul (a b : pexpr)
| PNeg (a : pexpr).

Fixpoint pden (rho : nat -> Z) (e : pexpr) : Z :=
  match e with
  | PVar n => rho n
  | PConst c => c
  | PAdd a b => pden rho a + pden rho b
  | PMul a b => pden rho a * pden rho b
  | PNeg a => - pden rho a
  end.

(** ** Abstract values

    A word: its bound and its field element.  [matches] says a value is one of those an abstract
    value stands for, under the valuation [rho] of the input's variables. *)

Inductive aval : Type :=
| AWord (hi : Z) (f : pexpr)
| APair (a b : aval)
| AUnit.

Definition mword (rho : nat -> Z) (x : value) (hi : Z) (f : pexpr) (X : Z) : Prop :=
  x = encode 8 X /\ 0 <= X <= hi /\ X < 2 ^ 256 /\ fe X = pden rho f mod p.

Fixpoint matches (rho : nat -> Z) (x : value) (A : aval) {struct A} : Prop :=
  match A with
  | AWord hi f => exists X, mword rho x hi f X
  | APair a b => match x with VPair x1 x2 => matches rho x1 a /\ matches rho x2 b | _ => False end
  | AUnit => x = VUnit
  end.

Fixpoint aget_path (p : list bool) (A : aval) : option aval :=
  match p with
  | [] => Some A
  | b :: p' => match A with APair a1 a2 => aget_path p' (if b then a2 else a1) | _ => None end
  end.

Lemma matches_path rho p : forall x A A',
  matches rho x A -> aget_path p A = Some A' -> exists x', get_path p x = Some x' /\ matches rho x' A'.
Proof.
  induction p as [|b p IH]; intros x A A' Hm Hp; cbn in Hp.
  - injection Hp as <-. exists x. split; [reflexivity | exact Hm].
  - destruct A as [| a1 a2 |]; try discriminate.
    destruct x; try contradiction. destruct Hm as [H1 H2].
    cbn. destruct b; eapply IH; eassumption.
Qed.

(** ** Blocks *)

(** An operand of a [lin_const]: the input's component at a path, or a word constant. *)
Inductive lop : Type :=
| LPath (q : list bool)
| LConst (k : Z).

Definition lop_term (o : lop) : term := match o with LPath q => at_path q Iden | LConst k => kw k end.

Inductive blk : Type :=
| BPath (p : list bool)            (** the input's component at p *)
| BPair (a b : blk)
| BUnit
| BComp (a b : blk)                (** b on a's result; a [let] is [BComp (BPair a (BPath [])) body] *)
| BConst (c : Z)                   (** a word constant *)
| BAdd (a b : blk)                 (** [Fp.add] *)
| BNeg (a : blk) (c : Z)           (** [Fp.neg]: c - a, c a multiple of p *)
| BMulConst (a : blk) (c : Z)      (** [Fp.mul_const]: a c R^-1 *)
| BRd (tree : blk) (sqs : list bool)  (** [Fp.reduce_dot]: tree packs the products' operands *)
| BTop2 (q : list bool)             (** [top2_zero]: the word at q is below 2^254, or the program fails *)
| BLin (ops : list (lop * Z))      (** [Fp.lin_const]: the sum of the operands by the constants, reduced once *)
| BEq (a b : blk) (c : Z) (n : nat)  (** [curve.eq_check]: a = b in F_p, or the program fails; see [cfacts] *)
| BUnder (q : list bool) (b : blk)  (** b on the input's component at q *)
| BZero (d : blk) (n : nat).  (** [curve.zero_check]: d = 0 in F_p, or the program fails; see [cfacts] *)

Fixpoint compile (b : blk) : term :=
  match b with
  | BPath p => at_path p Iden
  | BPair a b => Pair (compile a) (compile b)
  | BUnit => Unit
  | BComp a b => Comp (compile a) (compile b)
  | BConst c => kw c
  | BAdd a b => add_t (compile a) (compile b)
  | BNeg a c => neg_t (compile a) c
  | BMulConst a c => mul_const_t (compile a) c
  | BRd t sqs => reduce_dot_t (compile t) sqs
  | BTop2 q => top2_check q
  | BLin ops => lin_const_t (map (fun oc => (lop_term (fst oc), snd oc)) ops)
  | BEq a b c n => Comp (is_zero_t (sub_t (compile a) (compile b) c) n) (Jet Verify)
  | BUnder q b => at_path q (compile b)
  | BZero d n => zero_check_t (compile d) n
  end.

(** *** The leaves of a [reduce_dot]: a word squared, or a pair of words *)

Definition aleaf_t : Type := (Z * pexpr * option (Z * pexpr))%type.

Definition aleaf (T : aval) (q : list bool) (sq : bool) : option aleaf_t :=
  match aget_path q T, sq with
  | Some (AWord h f), true => Some (h, f, None)
  | Some (APair (AWord h1 f1) (AWord h2 f2)), false => Some (h1, f1, Some (h2, f2))
  | _, _ => None
  end.

Fixpoint aleaves (T : aval) (qs : list (list bool)) (sqs : list bool) : option (list aleaf_t) :=
  match qs, sqs with
  | [], [] => Some []
  | q :: qs', sq :: sqs' =>
      match aleaf T q sq, aleaves T qs' sqs' with
      | Some l, Some ls => Some (l :: ls)
      | _, _ => None
      end
  | _, _ => None
  end.

Definition lhi (l : aleaf_t) : Z :=
  match l with (h, _, None) => h * h | (h, _, Some (h2, _)) => h * h2 end.
Definition lfe (l : aleaf_t) : pexpr :=
  match l with (_, f, None) => PMul f f | (_, f, Some (_, f2)) => PMul f f2 end.
Definition psum (fs : list pexpr) : pexpr := fold_right PAdd (PConst 0) fs.

(** *** The operands of a [lin_const]: (bound, field element, constant) each *)

Definition alop (A : aval) (o : lop) : option (Z * pexpr) :=
  match o with
  | LPath q => match aget_path q A with Some (AWord h f) => Some (h, f) | _ => None end
  | LConst k => if (0 <=? k) && (k <? 2 ^ 256) then Some (k, PConst (fe k)) else None
  end.

Fixpoint alin (A : aval) (ops : list (lop * Z)) : option (list (Z * pexpr * Z)) :=
  match ops with
  | [] => Some []
  | (o, c) :: ops' =>
      match alop A o, alin A ops' with
      | Some (h, f), Some l => if 0 <=? c then Some ((h, f, c) :: l) else None
      | _, _ => None
      end
  end.

Definition lin_hi (ls : list (Z * pexpr * Z)) : Z := zsum (map (fun l => fst (fst l) * snd l) ls).
Definition lin_pe (ls : list (Z * pexpr * Z)) : pexpr := psum (map (fun l => PMul (snd (fst l)) (PConst (fe (snd l)))) ls).

(** ** The checker *)

Fixpoint acheck (b : blk) (A : aval) : option aval :=
  match b with
  | BPath q => aget_path q A
  | BPair a b =>
      match acheck a A, acheck b A with Some x, Some y => Some (APair x y) | _, _ => None end
  | BUnit => Some AUnit
  | BComp a b => match acheck a A with Some x => acheck b x | None => None end
  | BConst c => if (0 <=? c) && (c <? 2 ^ 256) then Some (AWord c (PConst (fe c))) else None
  | BAdd a b =>
      match acheck a A, acheck b A with
      | Some (AWord ha fa), Some (AWord hb fb) =>
          if ha + hb <? p_s then Some (AWord (ha + hb) (PAdd fa fb)) else None
      | _, _ => None
      end
  | BNeg a c =>
      match acheck a A with
      | Some (AWord ha fa) =>
          if (ha <=? c) && (c <? p_s) && (c mod p =? 0) then Some (AWord c (PNeg fa)) else None
      | _ => None
      end
  | BMulConst a c =>
      match acheck a A with
      | Some (AWord ha fa) =>
          if (0 <=? c) && (ha * c <? CRT_MAX)
          then Some (AWord (red_hi (ha * c)) (PMul fa (PConst (fe c)))) else None
      | _ => None
      end
  | BRd t sqs =>
      match acheck t A with
      | Some T =>
          match aleaves T (balanced_paths (length sqs)) sqs with
          | Some (l :: ls) =>
              let hi := zsum (map lhi (l :: ls)) in
              if hi <? CRT_MAX then Some (AWord (red_hi hi) (psum (map lfe (l :: ls)))) else None
          | _ => None
          end
      | None => None
      end
  | BTop2 q => match aget_path q A with Some (AWord h _) => if h <? 2 ^ 254 then Some AUnit else None | _ => None end
  | BLin ops =>
      match alin A ops with
      | Some (l :: ls) => if lin_hi (l :: ls) <? CRT_MAX then Some (AWord (red_hi (lin_hi (l :: ls))) (lin_pe (l :: ls))) else None
      | _ => None
      end
  | BEq _ _ _ _ => None  (* it may fail: its meaning is a fact ([cfacts]), not a value *)
  | BUnder q b => match aget_path q A with Some X => acheck b X | None => None end
  | BZero _ _ => None
  end.

(** ** Soundness *)

Lemma mword_ew rho w t v x hi f X :
  eval w t v = Some x -> mword rho x hi f X -> ew w t v X.
Proof. intros He [-> [Hb [Hw _]]]. split; [lia | exact He]. Qed.

Lemma fe_range X : 0 <= fe X < p.
Proof. unfold fe. apply Z.mod_pos_bound. pose proof p_bounds. lia. Qed.

(** [crt_dot] with the leaves given by their paths in the operand tree (only those are read). *)
Lemma reduce_dot_paths w v tree tv ls hi :
  ls <> [] -> Forall leaf_word ls ->
  eval w tree v = Some tv ->
  Forall2 (fun q x => get_path q tv = Some x) (balanced_paths (length ls)) (map leaf_val ls) ->
  zsum (map leaf_prod ls) <= hi -> hi < CRT_MAX ->
  ew w (reduce_dot_t tree (map is_sq ls)) v (reduce (zsum (map leaf_prod ls))) /\
  reduce (zsum (map leaf_prod ls)) <= red_hi hi /\
  fe (reduce (zsum (map leaf_prod ls))) = zsum (map leaf_fe ls) mod p.
Proof.
  intros Hne Hw Ht Hp Hle Hhi. set (S := zsum (map leaf_prod ls)).
  assert (HS : 0 <= S).
  { apply zsum_nonneg. clear -Hw. induction Hw as [|[A [B|]] ls [HA HB] Hw IH]; constructor;
      cbn [leaf_prod fst snd] in *; auto; nia. }
  assert (Hpn : map leaf_prod ls <> []) by (destruct ls; [congruence | discriminate]).
  pose proof (leaf_jets_ewm w tv true _ ls Hw Hp) as Hf.
  pose proof (leaf_jets_ewm w tv false _ ls Hw Hp) as Hs.
  destruct (ewm_psum p_s fe_add_t w tv _ _ (ewm_fe_add w tv) Hf (Forall2_nonempty _ _ _ Hf Hpn))
    as [_ Ef].
  destruct (ewm_psum n_s sc_add_t w tv _ _ (ewm_sc_add w tv) Hs (Forall2_nonempty _ _ _ Hs Hpn))
    as [_ Es].
  assert (Hr : ew w (reduce_t (Take Iden) (Drop Iden))
                (VPair (encode 8 (S mod p_s)) (encode 8 (S mod n_s))) (reduce S)).
  { apply ew_reduce; (split; [first [apply mod_p_s_word | apply mod_n_s_word] | reflexivity]). }
  split; [|split].
  - destruct Hr as [Hr0 Hr]. split; [exact Hr0|].
    unfold reduce_dot_t, crt_dot_t. rewrite length_map. cbn [eval]. rewrite Ht. cbn [eval].
    rewrite Ef, Es. exact Hr.
  - apply reduce_le; lia.
  - rewrite fe_reduce by lia. apply zsum_fe.
Qed.

(** A concrete leaf is one an abstract leaf stands for. *)
Definition lmatch (rho : nat -> Z) (l : leaf) (al : aleaf_t) : Prop :=
  match l, al with
  | (A, None), (h, f, None) =>
      0 <= A <= h /\ A < 2 ^ 256 /\ fe A = pden rho f mod p
  | (A, Some B), (h1, f1, Some (h2, f2)) =>
      0 <= A <= h1 /\ A < 2 ^ 256 /\ fe A = pden rho f1 mod p /\
      0 <= B <= h2 /\ B < 2 ^ 256 /\ fe B = pden rho f2 mod p
  | _, _ => False
  end.

Lemma aleaves_sound rho tv T : forall qs sqs als,
  matches rho tv T -> aleaves T qs sqs = Some als ->
  exists ls, Forall2 (fun q x => get_path q tv = Some x) qs (map leaf_val ls) /\
    map is_sq ls = sqs /\ Forall2 (lmatch rho) ls als.
Proof.
  induction qs as [|q qs IH]; intros sqs als Hm Ha; destruct sqs as [|sq sqs]; cbn in Ha;
    try discriminate.
  - injection Ha as <-. exists []. repeat constructor.
  - destruct (aleaf T q sq) as [l|] eqn:El; [|discriminate].
    destruct (aleaves T qs sqs) as [ls'|] eqn:Els; [|discriminate]. injection Ha as <-.
    destruct (IH sqs ls' Hm Els) as [ls [Hp [Hs Hl]]].
    unfold aleaf in El. destruct (aget_path q T) as [Q|] eqn:Eq; [|discriminate].
    destruct (matches_path rho q tv T Q Hm Eq) as [x [Hx HmQ]].
    destruct Q as [h f | [h1 f1 | | ] [h2 f2 | | ] |], sq; cbn in El; try discriminate; injection El as <-.
    + simpl in HmQ. destruct HmQ as [X HX]. unfold mword in HX.
      destruct HX as [-> [HX [HXw HXf]]].
      exists ((X, None) :: ls). split; [|split].
      * constructor; [exact Hx | exact Hp].
      * cbn. rewrite Hs. reflexivity.
      * constructor; [cbn; repeat split; lia || assumption | exact Hl].
    + destruct x; simpl in HmQ; try contradiction. destruct HmQ as [[X HX] [Y HY]].
      unfold mword in HX, HY. destruct HX as [-> [HX [HXw HXf]]], HY as [-> [HY [HYw HYf]]].
      exists ((X, Some Y) :: ls). split; [|split].
      * constructor; [exact Hx | exact Hp].
      * cbn. rewrite Hs. reflexivity.
      * constructor; [cbn; repeat split; lia || assumption | exact Hl].
Qed.

Lemma fe_congr X e : fe X = e mod p -> fe X mod p = e mod p.
Proof. intros H. rewrite Z.mod_small by apply fe_range. exact H. Qed.

Lemma mod_mul_add a b c a' b' c' :
  a mod p = a' mod p -> b mod p = b' mod p -> c mod p = c' mod p ->
  (a * b + c) mod p = (a' * b' + c') mod p.
Proof.
  intros Ha Hb Hc. pose proof p_bounds.
  rewrite (Z.add_mod (a * b)), (Z.mul_mod a), Ha, Hb, Hc, <- Z.mul_mod, <- Z.add_mod by lia.
  reflexivity.
Qed.

Lemma lmatch_facts rho ls als :
  Forall2 (lmatch rho) ls als ->
  Forall leaf_word ls /\ zsum (map leaf_prod ls) <= zsum (map lhi als) /\
  zsum (map leaf_fe ls) mod p = pden rho (psum (map lfe als)) mod p.
Proof.
  induction 1 as [|l al ls als Hl _ IH].
  - split; [constructor|]. split; [cbn; lia | reflexivity].
  - destruct IH as [IHw [IHb IHf]]. unfold zsum, psum in *.
    cbn [map fold_right pden] in *.
    destruct l as [A [B|]], al as [[h f] [[h2 f2]|]]; cbn in Hl; try contradiction;
      cbn [leaf_prod leaf_fe lhi lfe fst snd pden].
    + destruct Hl as [HA [HAw [HAf [HB [HBw HBf]]]]].
      split; [constructor; [unfold leaf_word; cbn [fst snd]; lia | exact IHw]|]. split; [nia|].
      apply mod_mul_add; [apply fe_congr; exact HAf | apply fe_congr; exact HBf | exact IHf].
    + destruct Hl as [HA [HAw HAf]].
      split; [constructor; [unfold leaf_word; cbn [fst snd]; lia | exact IHw]|]. split; [nia|].
      apply mod_mul_add; [apply fe_congr; exact HAf | apply fe_congr; exact HAf | exact IHf].
Qed.

Lemma top2_check_unit w q v r : eval w (top2_check q) v = Some r -> r = VUnit.
Proof.
  unfold top2_check. cbn [eval].
  destruct (eval w (at_path (q ++ repeat false 7) Iden) v) as [x|]; [|discriminate].
  destruct (jet_sem Or1 x) as [y|]; [|discriminate].
  destruct (jet_sem Complement1 y) as [z|]; [|discriminate].
  cbn [jet_sem]. destruct z; try discriminate; destruct z; try discriminate; congruence.
Qed.

Lemma mod_lin a b c d e : eqp a b -> eqp d e -> eqp (a * c + d) (b * c + e).
Proof. intros Ha Hd. rewrite Ha, Hd. reflexivity. Qed.

(** The operands of a [lin_const]: their words, as [lin_const_spec] takes them. *)
Definition lrel (rho : nat -> Z) (w : env) (v : value) (l : Z * pexpr * Z) (t : term * Z * Z) : Prop :=
  snd (fst t) = snd l /\ 0 <= snd l /\ 0 <= snd t <= fst (fst l) /\
  fe (snd t) = pden rho (snd (fst l)) mod p /\ ew w (fst (fst t)) v (snd t).

Lemma alin_sound rho w v A : forall ops ls,
  alin A ops = Some ls -> matches rho v A ->
  exists ts, Forall2 (lrel rho w v) ls ts /\ lin_ops ts = map (fun oc => (lop_term (fst oc), snd oc)) ops.
Proof.
  induction ops as [|[o c] ops IH]; intros ls Ha Hm; cbn [alin] in Ha.
  - injection Ha as <-. exists []. split; constructor.
  - destruct (alop A o) as [[h f]|] eqn:Eo; [|discriminate].
    destruct (alin A ops) as [l|] eqn:El; [|discriminate].
    destruct (0 <=? c) eqn:Ec; [|discriminate]. apply Z.leb_le in Ec. injection Ha as <-.
    destruct (IH l eq_refl Hm) as [ts [Hts Hops]].
    assert (Hx : exists X, 0 <= X <= h /\ fe X = pden rho f mod p /\ ew w (lop_term o) v X).
    { destruct o as [q|k]; cbn [alop lop_term] in Eo |- *.
      - destruct (aget_path q A) as [[h' f'| |]|] eqn:Eq; try discriminate. injection Eo as <- <-.
        destruct (matches_path rho q v A _ Hm Eq) as [x [Hx [X [-> [HXb [HXw HXf]]]]]].
        exists X. split; [lia | split; [exact HXf|]]. split; [lia|]. rewrite eval_at_path, Hx. reflexivity.
      - destruct ((0 <=? k) && (k <? 2 ^ 256)) eqn:E; [|discriminate]. injection Eo as <- <-.
        apply andb_true_iff in E. destruct E as [E1 E2]. apply Z.leb_le in E1. apply Z.ltb_lt in E2.
        exists k. cbn [pden]. rewrite (Z.mod_small (fe k)) by apply fe_range.
        split; [lia | split; [reflexivity | apply ew_kw; lia]]. }
    destruct Hx as [X [HXb [HXf HXe]]].
    exists ((lop_term o, c, X) :: ts). split.
    + constructor; [|exact Hts]. unfold lrel. cbn [fst snd].
      split; [reflexivity|]. split; [exact Ec|]. split; [lia|]. split; [exact HXf | exact HXe].
    + cbn [lin_ops map fst snd] in *. f_equal. exact Hops.
Qed.

Lemma lrel_facts rho w v ls ts :
  Forall2 (lrel rho w v) ls ts ->
  Forall (fun t => ew w (fst (fst t)) v (snd t) /\ 0 <= snd (fst t)) ts /\
  lin_sum ts <= lin_hi ls /\ lin_fe ts mod p = pden rho (lin_pe ls) mod p.
Proof.
  pose proof p_bounds.
  induction 1 as [|[[h f] c] [[t c'] X] ls ts Hl _ [IHf [IHb IHe]]]; [split; [constructor | split; reflexivity]|].
  unfold lrel in Hl. cbn [fst snd] in Hl. destruct Hl as [-> [Hc [HX [HXf HXe]]]].
  unfold lin_sum, lin_hi, lin_fe, lin_pe, psum in *. cbn [map fold_right zsum fst snd pden] in *.
  split; [constructor; [split; [exact HXe | exact Hc] | exact IHf]|]. split; [unfold zsum in *; cbn [fold_right]; nia|].
  unfold zsum in *. cbn [fold_right].
  apply mod_lin; [unfold eqp; rewrite HXf; apply Z.mod_mod; lia | exact IHe].
Qed.

Theorem acheck_sound rho w b : forall A R v,
  acheck b A = Some R -> matches rho v A ->
  exists r, eval w (compile b) v = Some r /\ matches rho r R.
Proof.
  pose proof p_bounds. pose proof p_s_bounds. pose proof p_lt_ps.
  induction b as [q | a IHa b IHb | | a IHa b IHb | c | a IHa b IHb | a IHa c | a IHa c | t IHt sqs | q | ops
                  | a IHa b IHb c n | q b IHb | d IHd n];
    intros A R v Hc Hm; cbn [acheck compile] in *.
  - destruct (matches_path rho q v A R Hm Hc) as [x [Hx HR]].
    exists x. rewrite eval_at_path, Hx. split; [reflexivity | exact HR].
  - destruct (acheck a A) as [X|] eqn:Ea; [|discriminate].
    destruct (acheck b A) as [Y|] eqn:Eb; [|discriminate]. injection Hc as <-.
    destruct (IHa A X v Ea Hm) as [x [Hx HX]], (IHb A Y v Eb Hm) as [y [Hy HY]].
    exists (VPair x y). cbn [eval]. rewrite Hx, Hy. split; [reflexivity | split; assumption].
  - injection Hc as <-. exists VUnit. split; reflexivity.
  - destruct (acheck a A) as [X|] eqn:Ea; [|discriminate].
    destruct (IHa A X v Ea Hm) as [x [Hx HX]].
    destruct (IHb X R x Hc HX) as [r [Hr HR]].
    exists r. cbn [eval]. rewrite Hx. split; [exact Hr | exact HR].
  - destruct ((0 <=? c) && (c <? 2 ^ 256)) eqn:E; [|discriminate]. injection Hc as <-.
    apply andb_true_iff in E. destruct E as [E1 E2]. apply Z.leb_le in E1. apply Z.ltb_lt in E2.
    exists (encode 8 c). split; [reflexivity|]. exists c. unfold mword. cbn [pden].
    rewrite Z.mod_small by apply fe_range. repeat split; lia.
  - destruct (acheck a A) as [[ha fa| |]|] eqn:Ea; try discriminate.
    destruct (acheck b A) as [[hb fb| |]|] eqn:Eb; try discriminate.
    destruct (ha + hb <? p_s) eqn:E; [|discriminate]. apply Z.ltb_lt in E. injection Hc as <-.
    destruct (IHa A _ v Ea Hm) as [x [Hx [X HX]]], (IHb A _ v Eb Hm) as [y [Hy [Y HY]]].
    pose proof (mword_ew _ _ _ _ _ _ _ _ Hx HX) as EX. pose proof (mword_ew _ _ _ _ _ _ _ _ Hy HY) as EY.
    destruct HX as [_ [HXb [_ HXf]]], HY as [_ [HYb [_ HYf]]].
    destruct (add_spec w v _ _ X Y EX EY ltac:(lia)) as [[_ Ha] Hf].
    exists (encode 8 (X + Y)). split; [exact Ha|]. exists (X + Y). unfold mword.
    repeat split; try lia. rewrite Hf, HXf, HYf, <- Z.add_mod by lia. reflexivity.
  - destruct (acheck a A) as [[ha fa| |]|] eqn:Ea; try discriminate.
    destruct ((ha <=? c) && (c <? p_s) && (c mod p =? 0)) eqn:E; [|discriminate].
    rewrite !andb_true_iff, Z.leb_le, Z.ltb_lt, Z.eqb_eq in E. destruct E as [[E1 E2] E3].
    injection Hc as <-.
    destruct (IHa A _ v Ea Hm) as [x [Hx [X HX]]].
    pose proof (mword_ew _ _ _ _ _ _ _ _ Hx HX) as EX. destruct HX as [_ [HXb [_ HXf]]].
    destruct (neg_spec w v _ X c EX ltac:(lia) E2 E3) as [[_ Hn] Hf].
    exists (encode 8 (c - X)). split; [exact Hn|]. exists (c - X). unfold mword. cbn [pden].
    repeat split; try lia. rewrite Hf, HXf.
    replace (- (pden rho fa mod p)) with (0 - pden rho fa mod p) by ring.
    rewrite Zminus_mod_idemp_r. reflexivity.
  - destruct (acheck a A) as [[ha fa| |]|] eqn:Ea; try discriminate.
    destruct ((0 <=? c) && (ha * c <? CRT_MAX)) eqn:E; [|discriminate].
    rewrite andb_true_iff, Z.leb_le, Z.ltb_lt in E. destruct E as [E1 E2].
    injection Hc as <-.
    destruct (IHa A _ v Ea Hm) as [x [Hx [X HX]]].
    pose proof (mword_ew _ _ _ _ _ _ _ _ Hx HX) as EX. destruct HX as [_ [HXb [_ HXf]]].
    destruct (mul_const_spec w v _ X ha c EX ltac:(lia) E1 E2) as [[HRw HR] [HRb HRf]].
    exists (encode 8 (reduce (X * c))). split; [exact HR|]. exists (reduce (X * c)). unfold mword.
    cbn [pden]. repeat split; try lia. rewrite HRf, HXf, Z.mul_mod_idemp_l by lia. reflexivity.
  - destruct (acheck t A) as [T|] eqn:Et; [|discriminate].
    destruct (aleaves T (balanced_paths (length sqs)) sqs) as [[|l als]|] eqn:El; try discriminate.
    destruct (zsum (map lhi (l :: als)) <? CRT_MAX) eqn:E; [|discriminate]. apply Z.ltb_lt in E.
    injection Hc as <-.
    destruct (IHt A T v Et Hm) as [tv [Ht HT]].
    destruct (aleaves_sound rho tv T _ _ _ HT El) as [ls [Hp [Hs Hl]]].
    destruct (lmatch_facts rho _ _ Hl) as [Hw [Hb Hf]].
    assert (Hlen : length sqs = length ls) by (rewrite <- Hs, length_map; reflexivity).
    rewrite Hlen in Hp. subst sqs.
    assert (Hne : ls <> []) by (intros ->; inversion Hl).
    destruct (reduce_dot_paths w v (compile t) tv ls _ Hne Hw Ht Hp Hb E) as [[HRw HR] [HRb HRf]].
    set (S := reduce (zsum (map leaf_prod ls))) in *.
    change (zsum (map lhi (l :: als))) with (lhi l + zsum (map lhi als)) in HRb.
    exists (encode 8 S). split; [exact HR|]. exists S. unfold mword.
    split; [reflexivity | split; [lia | split; [lia | rewrite HRf; exact Hf]]].
  - destruct (aget_path q A) as [[h f| |]|] eqn:Eq; try discriminate.
    destruct (h <? 2 ^ 254) eqn:E; [|discriminate]. apply Z.ltb_lt in E. injection Hc as <-.
    destruct (matches_path rho q v A _ Hm Eq) as [x [Hx [X [-> [HX [HXw _]]]]]].
    assert (Hs : succeeds w (top2_check q) v) by (apply (top2_check_succeeds w q v X); [exact Hx | lia | lia]).
    unfold succeeds in Hs. destruct (eval w (top2_check q) v) as [r|] eqn:Er; [|contradiction].
    exists r. split; [reflexivity|]. exact (top2_check_unit w q v r Er).
  - destruct (alin A ops) as [[|l ls]|] eqn:El; try discriminate.
    destruct (lin_hi (l :: ls) <? CRT_MAX) eqn:E; [|discriminate]. apply Z.ltb_lt in E. injection Hc as <-.
    destruct (alin_sound rho w v A ops _ El Hm) as [ts [Hts Hops]].
    destruct (lrel_facts rho w v _ _ Hts) as [Hf [Hb He]].
    assert (Hne : ts <> []) by (intros ->; inversion Hts).
    destruct (lin_const_spec w v ts (lin_hi (l :: ls)) Hne Hf Hb E) as [[HRw HR] [HRb HRf]].
    rewrite Hops in HR.
    exists (encode 8 (reduce (lin_sum ts))). split; [exact HR|]. exists (reduce (lin_sum ts)). unfold mword.
    split; [reflexivity | split; [split; [lia | exact HRb] | split; [lia | rewrite HRf; exact He]]].
  - discriminate.
  - destruct (aget_path q A) as [X|] eqn:Eq; [|discriminate].
    destruct (matches_path rho q v A X Hm Eq) as [x [Hx HX]].
    destruct (IHb X R x Hc HX) as [r [Hr HR]].
    exists r. rewrite eval_at_path, Hx. split; [exact Hr | exact HR].
  - discriminate.
Qed.

(** A function's lemma: its IR, checked on an abstract input. *)
Corollary cert_sound rho w ir F A R v :
  compile ir = F -> acheck ir A = Some R -> matches rho v A ->
  exists r, eval w F v = Some r /\ matches rho r R.
Proof. intros <-. apply acheck_sound. Qed.

(** The bounds of an abstract value's words, in order. *)
Fixpoint his (A : aval) : list Z :=
  match A with AWord h _ => [h] | APair a b => his a ++ his b | AUnit => [] end.

(** n words with the given bounds, the variables v0, v0 + 1, ..., packed as [dsl.words] packs them. *)
Definition ws (hs : list Z) (v0 : nat) : aval :=
  balanced APair AUnit (map (fun ih => AWord (snd ih) (PVar (v0 + fst ih)%nat)) (combine (seq 0 (length hs)) hs)).

(** ** Weakening: a result read under another valuation

    [weaken_ok rho rho' A B]: B has A's shape, each bound at least A's, and each field element of
    B under [rho'] equal in F_p to A's under [rho].  A step's result, checked under the input's
    valuation, is then the next state, with the state variables valued by the step's spec. *)

Fixpoint weaken_ok (rho rho' : nat -> Z) (A B : aval) : Prop :=
  match A, B with
  | AWord h f, AWord h' f' => h <= h' /\ eqp (pden rho f) (pden rho' f')
  | APair a1 a2, APair b1 b2 => weaken_ok rho rho' a1 b1 /\ weaken_ok rho rho' a2 b2
  | AUnit, AUnit => True
  | _, _ => False
  end.

Lemma matches_weaken rho rho' : forall A B r,
  matches rho r A -> weaken_ok rho rho' A B -> matches rho' r B.
Proof.
  induction A as [h f | a1 IH1 a2 IH2 |]; intros B r Hm Hw; destruct B as [h' f' | b1 b2 |];
    cbn [weaken_ok] in Hw; try contradiction.
  - destruct Hw as [Hh Hf]. destruct Hm as [X [-> [HX [HXw HXf]]]].
    exists X. unfold mword. split; [reflexivity | split; [lia | split; [exact HXw|]]].
    rewrite HXf. exact Hf.
  - destruct r; cbn [matches] in Hm |- *; try contradiction. destruct Hm, Hw.
    split; [eapply IH1 | eapply IH2]; eassumption.
  - exact Hm.
Qed.

(** ** Guards: what a successful run says about its input

    [acheck] needs a checked word within 2^254 ([BTop2]); the other way, a run that succeeds has
    passed its checks.  [guards b] are the paths of the checks that run on b's input itself:
    those of [BTop2], of [BPair]'s two halves, of the first part of a [BComp] (a [let], or
    [Sym.seq]'s checks), and of its second part after a projection (a call on a sub-tree, as
    the steps call [TOP2]). *)

Fixpoint guards (b : blk) : list (list bool) :=
  match b with
  | BTop2 q => [q]
  | BPair a c => guards a ++ guards c
  | BComp a c => guards a ++ match a with BPath p => map (app p) (guards c) | _ => [] end
  | _ => []
  end.

Definition below_254 (v : value) (q : list bool) : Prop :=
  forall X, get_path q v = Some (encode 8 X) -> 0 <= X < 2 ^ 256 -> X < 2 ^ 254.

Lemma guards_sound w b : forall v r,
  eval w (compile b) v = Some r -> Forall (below_254 v) (guards b).
Proof.
  induction b; intros v r He; cbn [guards compile] in *; try apply Forall_nil.
  - cbn [eval] in He. destruct (eval w (compile b1) v) as [x|] eqn:E1; [|discriminate].
    destruct (eval w (compile b2) v) as [y|] eqn:E2; [|discriminate].
    apply Forall_app. split; [eapply IHb1 | eapply IHb2]; eassumption.
  - cbn [eval] in He. destruct (eval w (compile b1) v) as [x|] eqn:E1; [|discriminate].
    apply Forall_app. split; [eapply IHb1; exact E1|].
    destruct b1 as [pa| | | | | | | | | | | | |]; try apply Forall_nil.
    cbn [compile] in E1. rewrite eval_at_path in E1.
    destruct (get_path pa v) as [u|] eqn:Ep; [|discriminate]. cbn [eval] in E1. injection E1 as <-.
    apply Forall_map. eapply Forall_impl; [|eapply IHb2; exact He].
    intros q Hq X HX. apply Hq. rewrite get_path_app, Ep in HX. exact HX.
  - constructor; [|constructor]. intros X Hq HX.
    apply (top2_check_succeeds w q v X Hq HX). unfold succeeds. congruence.
Qed.

(** The input, with the words at the checked paths bounded below 2^254. *)
Fixpoint tighten (q : list bool) (A : aval) : aval :=
  match q, A with
  | [], AWord h f => AWord (Z.min h (2 ^ 254 - 1)) f
  | b :: q', APair a1 a2 => if b then APair a1 (tighten q' a2) else APair (tighten q' a1) a2
  | _, _ => A
  end.

Lemma matches_tighten rho q : forall v A, matches rho v A -> below_254 v q -> matches rho v (tighten q A).
Proof.
  induction q as [|b q IH]; intros v A Hm Hb; destruct A as [h f | a1 a2 |]; cbn [tighten]; try exact Hm.
  - destruct Hm as [X [-> [HX [HXw HXf]]]]. pose proof (Hb X eq_refl ltac:(lia)).
    exists X. split; [reflexivity|]. split; [lia|]. split; [lia | exact HXf].
  - destruct v; cbn [matches] in Hm |- *; try contradiction. destruct Hm as [H1 H2].
    unfold below_254 in Hb; cbn [get_path] in Hb.
    destruct b; split; try assumption; apply IH; assumption.
Qed.

Lemma matches_tighten_all rho qs v A :
  matches rho v A -> Forall (below_254 v) qs -> matches rho v (fold_right tighten A qs).
Proof. intros Hm Hq. induction Hq; cbn [fold_right]; [exact Hm | apply matches_tighten; assumption]. Qed.

(** A function with checks on its input: if it succeeds, its input matches the input with the
    checked words below 2^254, and its result is the one [acheck] gives on that input. *)
Corollary cert_guarded rho w ir F A R v r :
  compile ir = F -> acheck ir (fold_right tighten A (guards ir)) = Some R -> matches rho v A ->
  eval w F v = Some r -> matches rho v (fold_right tighten A (guards ir)) /\ matches rho r R.
Proof.
  intros <- Hc Hm He. pose proof (matches_tighten_all rho _ v A Hm (guards_sound w ir v r He)) as Ht.
  split; [exact Ht|]. destruct (acheck_sound rho w ir _ R v Hc Ht) as [r' [Hr' HR]]. congruence.
Qed.

(** ** Checks: the facts a run that succeeds has checked

    [cfacts b A]: the equations in F_p (as pairs of field expressions over A's variables) that the [BEq]s of b
    check, reading the values before them by [acheck]: a [BComp]'s first part is a value (a [let]) if [acheck]
    reads it, else checks ([Sym.checks], then [Unit]).  [None] if a [BEq]'s operands are outside its bounds. *)
Definition eq_ok (ha hb c : Z) (n : nat) : bool :=
  (hb <=? c) && (c mod p =? 0) && (ha + c <? p_s) && (ha + c <? (Z.of_nat n + 1) * p) && (Z.of_nat n * p <? 2 ^ 256).

Fixpoint cfacts (b : blk) (A : aval) : option (list (pexpr * pexpr)) :=
  match b with
  | BEq a c k n =>
      match acheck a A, acheck c A with
      | Some (AWord ha fa), Some (AWord hc fc) => if eq_ok ha hc k n then Some [(fa, fc)] else None
      | _, _ => None
      end
  | BPair a c => match cfacts a A, cfacts c A with Some F1, Some F2 => Some (F1 ++ F2) | _, _ => None end
  | BComp a c => match acheck a A with Some X => cfacts c X | None => cfacts a A end
  | BUnder q c => match aget_path q A with Some X => cfacts c X | None => None end
  | BZero d n =>
      match acheck d A with
      | Some (AWord h f) => if (h <? (Z.of_nat n + 1) * p) && (Z.of_nat n * p <? 2 ^ 256) then Some [(f, PConst 0)] else None
      | _ => None
      end
  | _ => Some []
  end.

(** [curve.eq_check] verifies [is_eq_flag]: [eq_check_t] up to where [Verify] sits. *)
Lemma eq_check_verify w v a b c n :
  eval w (Comp (is_zero_t (sub_t a b c) n) (Jet Verify)) v = eval w (eq_check_t a b c n) v.
Proof. unfold eq_check_t, zero_check_t, is_zero_t. cbn [eval]. destruct (eval w (sub_t a b c) v); reflexivity. Qed.

Definition fact_ok (rho : nat -> Z) (e : pexpr * pexpr) : Prop := pden rho (fst e) mod p = pden rho (snd e) mod p.

Theorem cfacts_sound rho w b : forall A F v r,
  cfacts b A = Some F -> matches rho v A -> eval w (compile b) v = Some r -> Forall (fact_ok rho) F.
Proof.
  pose proof p_bounds. pose proof p_s_bounds.
  induction b as [q | a IHa b IHb | | a IHa b IHb | c | a IHa b IHb | a IHa c | a IHa c | t IHt sqs | q | ops
                 | a IHa b IHb c n | q b IHb | d IHd n];
    intros A F v r Hc Hm He; cbn [cfacts compile] in *;
    try (injection Hc as <-; apply Forall_nil).
  - destruct (cfacts a A) as [F1|] eqn:E1; [|discriminate]. destruct (cfacts b A) as [F2|] eqn:E2; [|discriminate].
    injection Hc as <-. cbn [eval] in He.
    destruct (eval w (compile a) v) as [x|] eqn:Ex; [|discriminate].
    destruct (eval w (compile b) v) as [y|] eqn:Ey; [|discriminate].
    apply Forall_app. split; [eapply IHa | eapply IHb]; eassumption.
  - cbn [eval] in He. destruct (eval w (compile a) v) as [x|] eqn:Ex; [|discriminate].
    destruct (acheck a A) as [X|] eqn:Ea.
    + destruct (acheck_sound rho w a A X v Ea Hm) as [x' [Hx' HX]]. rewrite Ex in Hx'. injection Hx' as <-.
      eapply IHb; eassumption.
    + eapply IHa; eassumption.
  - destruct (acheck a A) as [[ha fa| |]|] eqn:Ea; try discriminate.
    destruct (acheck b A) as [[hb fb| |]|] eqn:Eb; try discriminate.
    destruct (eq_ok ha hb c n) eqn:E; [|discriminate]. injection Hc as <-.
    unfold eq_ok in E. rewrite !andb_true_iff, Z.leb_le, !Z.ltb_lt, Z.eqb_eq in E.
    destruct E as [[[[E1 E2] E3] E4] E5].
    destruct (acheck_sound rho w a A _ v Ea Hm) as [x [Hx [X HX]]].
    destruct (acheck_sound rho w b A _ v Eb Hm) as [y [Hy [Y HY]]].
    pose proof (mword_ew _ _ _ _ _ _ _ _ Hx HX) as EX. pose proof (mword_ew _ _ _ _ _ _ _ _ Hy HY) as EY.
    destruct HX as [_ [HXb [_ HXf]]], HY as [_ [HYb [_ HYf]]].
    rewrite eq_check_verify in He.
    assert (Hs : succeeds w (eq_check_t (compile a) (compile b) c n) v) by (unfold succeeds; congruence).
    apply (eq_check_spec w v _ _ X Y c n EX EY ltac:(lia) E2 ltac:(lia) ltac:(lia) E5) in Hs.
    constructor; [|constructor]. unfold fact_ok. cbn [fst snd]. rewrite <- HXf, <- HYf. exact Hs.
  - destruct (aget_path q A) as [X|] eqn:Eq; [|discriminate].
    destruct (matches_path rho q v A X Hm Eq) as [x [Hx HX]].
    rewrite eval_at_path, Hx in He. eapply IHb; eassumption.
  - destruct (acheck d A) as [[hd fd| |]|] eqn:Ed; try discriminate.
    destruct ((hd <? (Z.of_nat n + 1) * p) && (Z.of_nat n * p <? 2 ^ 256)) eqn:E; [|discriminate]. injection Hc as <-.
    rewrite andb_true_iff, !Z.ltb_lt in E. destruct E as [E1 E2].
    destruct (acheck_sound rho w d A _ v Ed Hm) as [x [Hx [X HX]]].
    pose proof (mword_ew _ _ _ _ _ _ _ _ Hx HX) as EX. destruct HX as [_ [HXb [_ HXf]]].
    assert (Hs : succeeds w (zero_check_t (compile d) n) v) by (unfold succeeds; congruence).
    apply (zero_check_spec w v _ X n EX ltac:(lia) E2) in Hs.
    constructor; [|constructor]. unfold fact_ok. cbn [fst snd pden]. rewrite <- HXf. unfold fe.
    rewrite Zmult_mod, Hs. reflexivity.
Qed.

