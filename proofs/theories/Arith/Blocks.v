(** * Level 1: the F_p blocks of the generator

    simple-groth16's [groth/core/fp.py] builds every field operation from a few blocks of jets.
    Each block here is a function on terms that writes the text [Sym] writes for it, and its
    lemma holds for any operand terms: given the words the operands compute, it says which word
    the block computes, the bound [fp.py] assumes for it, and what it is in F_p.  A proof about a
    generated function then follows the function's blocks, using only these statements.

    A field element x is a word X with X R^-1 = x (mod p), R = p_s ([fe X], Montgomery form).
    Words are not reduced: each carries a bound, the [hi] of [fp.py]'s [Val]. *)

From Stdlib Require Import ZArith Bool List Lia.
From Groth16 Require Import Simplicity.Value Simplicity.Jets Simplicity.Term Simplicity.Layout.
From Groth16 Require Import Arith.Constants Arith.Montgomery.
Open Scope Z_scope.

(** ** Words that terms compute *)

(** [t] computes the word X on input [v]. *)
Definition ew (w : env) (t : term) (v : value) (X : Z) : Prop :=
  0 <= X < 2 ^ 256 /\ eval w t v = Some (encode 8 X).

(** The field element of a Montgomery word. *)
Definition fe (X : Z) : Z := (X * R_inv) mod p.

(** [fp.py]: the bound after a reduction, and the smallest multiple of p at least hi. *)
Definition red_hi (hi : Z) : Z := (hi + (p_s - 1) * p) / p_s.
Definition mult_at_least (hi : Z) : Z := ((hi + p - 1) / p) * p.

(** [fp.py]'s [C23]: p p_s^-1 mod n_s, used by [mul_const]. *)
Definition C23 : Z := (p * C3) mod n_s.

(** ** The jets as [Sym] writes them *)

Definition kw (X : Z) : term := Comp Unit (Const 8 X).
Definition fe_mul_t (a b : term) : term := Comp (Pair a b) (Jet FeMultiply).
Definition fe_add_t (a b : term) : term := Comp (Pair a b) (Jet FeAdd).
Definition fe_sqr_t (a : term) : term := Comp a (Jet FeSquare).
Definition fe_neg_t (a : term) : term := Comp a (Jet FeNegate).
Definition sc_mul_t (a b : term) : term := Comp (Pair a b) (Jet ScalarMultiply).
Definition sc_add_t (a b : term) : term := Comp (Pair a b) (Jet ScalarAdd).
Definition sc_sqr_t (a : term) : term := Comp a (Jet ScalarSquare).
Definition eq256_t (a b : term) : term := Comp (Pair a b) (Jet Eq256).

Section Jets.
  Variable w : env.
  Variable v : value.

  Lemma ew_kw X : 0 <= X < 2 ^ 256 -> ew w (kw X) v X.
  Proof. intros H. split; [exact H | reflexivity]. Qed.

  Variables a b : term.
  Variables A B : Z.
  Hypothesis HA : ew w a v A.
  Hypothesis HB : ew w b v B.

  Lemma ew_fe_mul : ew w (fe_mul_t a b) v ((A * B) mod p_s).
  Proof.
    destruct HA as [HA1 HA2], HB as [HB1 HB2]. split; [apply mod_p_s_word|].
    unfold fe_mul_t. cbn [eval]. rewrite HA2, HB2. apply fe_multiply_words; assumption.
  Qed.

  Lemma ew_fe_add : ew w (fe_add_t a b) v ((A + B) mod p_s).
  Proof.
    destruct HA as [HA1 HA2], HB as [HB1 HB2]. split; [apply mod_p_s_word|].
    unfold fe_add_t. cbn [eval]. rewrite HA2, HB2. apply fe_add_words; assumption.
  Qed.

  Lemma ew_sc_mul : ew w (sc_mul_t a b) v ((A * B) mod n_s).
  Proof.
    destruct HA as [HA1 HA2], HB as [HB1 HB2]. split; [apply mod_n_s_word|].
    unfold sc_mul_t. cbn [eval]. rewrite HA2, HB2. apply scalar_multiply_words; assumption.
  Qed.

  Lemma ew_sc_add : ew w (sc_add_t a b) v ((A + B) mod n_s).
  Proof.
    destruct HA as [HA1 HA2], HB as [HB1 HB2]. split; [apply mod_n_s_word|].
    unfold sc_add_t. cbn [eval]. rewrite HA2, HB2. apply scalar_add_words; assumption.
  Qed.

  Lemma ew_fe_sqr : ew w (fe_sqr_t a) v ((A * A) mod p_s).
  Proof.
    destruct HA as [HA1 HA2]. split; [apply mod_p_s_word|].
    unfold fe_sqr_t. cbn [eval]. rewrite HA2. apply fe_square_word; assumption.
  Qed.

  Lemma ew_fe_neg : ew w (fe_neg_t a) v ((- A) mod p_s).
  Proof.
    destruct HA as [HA1 HA2]. split; [apply mod_p_s_word|].
    unfold fe_neg_t. cbn [eval]. rewrite HA2. apply fe_negate_word; assumption.
  Qed.

  Lemma ew_sc_sqr : ew w (sc_sqr_t a) v ((A * A) mod n_s).
  Proof.
    destruct HA as [HA1 HA2]. split; [apply mod_n_s_word|].
    unfold sc_sqr_t. cbn [eval]. rewrite HA2. apply scalar_square_word; assumption.
  Qed.

  Lemma eval_eq256 : eval w (eq256_t a b) v = Some (bit (A =? B)).
  Proof.
    destruct HA as [HA1 HA2], HB as [HB1 HB2].
    unfold eq256_t. cbn [eval]. rewrite HA2, HB2. apply eq_256_words; assumption.
  Qed.
End Jets.

(** If a jet on two words ran, its operands computed words: the jets read nothing else.  This
    is how a proof learns the shape of an input it is only told was accepted. *)
Definition word2_jet (j : jet) : Prop :=
  match j with FeMultiply | FeAdd | ScalarMultiply | ScalarAdd | Eq256 => True | _ => False end.

Lemma jet2_inv w j a b v r :
  word2_jet j -> eval w (Comp (Pair a b) (Jet j)) v = Some r ->
  exists A B, ew w a v A /\ ew w b v B.
Proof.
  intros Hj H. cbn [eval] in H.
  destruct (eval w a v) as [x|] eqn:Ex, (eval w b v) as [y|] eqn:Ey; try discriminate H.
  assert (Hw : word_op2 8 (fun _ _ => VUnit) (VPair x y) <> None).
  { destruct j; try contradiction; cbn [jet_sem] in H; unfold word_op2 in *;
      destruct (decode 8 x), (decode 8 y); discriminate. }
  unfold word_op2 in Hw.
  destruct (decode 8 x) as [A|] eqn:EA, (decode 8 y) as [B|] eqn:EB; try (exfalso; apply Hw; reflexivity).
  pose proof (decode_range _ _ _ EA). pose proof (decode_range _ _ _ EB). rewrite modulus_8 in *.
  exists A, B. split; split; try lia.
  - rewrite Ex, (encode_decode _ _ _ EA). reflexivity.
  - rewrite Ey, (encode_decode _ _ _ EB). reflexivity.
Qed.

(** ** Reduction and products *)

(** [Fp.reduce] of an integer S given by its residues mod p_s and mod n_s. *)
Definition reduce_t (sp sn : term) : term :=
  sc_mul_t (sc_add_t sn (sc_mul_t (fe_mul_t sp (kw C1)) (kw p))) (kw C3).

(** [Fp.mul] and [Fp.sqr] of projected operands. *)
Definition mul_t (a b : term) : term := reduce_t (fe_mul_t a b) (sc_mul_t a b).
Definition sqr_t (a : term) : term := reduce_t (fe_sqr_t a) (sc_sqr_t a).

Lemma C23_word : 0 <= C23 < 2 ^ 256.
Proof. apply mod_n_s_word. Qed.

(** The reduction's meaning and bound, from level 1 ([Montgomery.v]). *)
Lemma fe_reduce S : 0 <= S < CRT_MAX -> fe (reduce S) = (S * R_inv * R_inv) mod p.
Proof.
  intros HS. pose proof p_bounds. unfold fe.
  rewrite <- Z.mul_mod_idemp_l, reduce_mod_p, Z.mul_mod_idemp_l by lia. reflexivity.
Qed.

Lemma fe_reduce_mul A B : 0 <= A * B < CRT_MAX -> fe (reduce (A * B)) = (fe A * fe B) mod p.
Proof.
  intros HS. pose proof p_bounds. rewrite fe_reduce by exact HS. unfold fe.
  rewrite <- Z.mul_mod by lia. f_equal. ring.
Qed.

(** Two words are the same field element exactly when they are equal mod p. *)
Lemma fe_ps X : (fe X * p_s) mod p = X mod p.
Proof.
  pose proof p_bounds. unfold fe. rewrite Z.mul_mod_idemp_l by lia.
  replace (X * R_inv * p_s) with (X * (p_s * R_inv)) by ring.
  rewrite <- Z.mul_mod_idemp_r, R_inv_spec, Z.mul_1_r by lia. reflexivity.
Qed.

Lemma fe_eq X Y : fe X = fe Y <-> X mod p = Y mod p.
Proof.
  pose proof p_bounds. split.
  - intros E. rewrite <- fe_ps, E, fe_ps. reflexivity.
  - intros E. unfold fe. rewrite <- Z.mul_mod_idemp_l, E, Z.mul_mod_idemp_l by lia. reflexivity.
Qed.

Lemma reduce_le S hi : 0 <= S <= hi -> hi < CRT_MAX -> 0 <= reduce S <= red_hi hi.
Proof.
  intros HS Hhi. pose proof p_s_bounds. destruct (reduce_bound S ltac:(lia)) as [H0 H1].
  split; [exact H0|]. unfold red_hi. apply Z.div_le_lower_bound; [lia|].
  pose proof p_bounds. nia.
Qed.

Section Products.
  Variable w : env.
  Variable v : value.

  Lemma ew_reduce sp sn S :
    ew w sp v (S mod p_s) -> ew w sn v (S mod n_s) -> ew w (reduce_t sp sn) v (reduce S).
  Proof.
    intros Hp Hn. unfold reduce_t, reduce. cbv zeta.
    apply ew_sc_mul; [apply ew_sc_add; [exact Hn|] | apply ew_kw, C3_word].
    apply ew_sc_mul; [apply ew_fe_mul; [exact Hp | apply ew_kw, C1_word] | apply ew_kw, p_word].
  Qed.

  Variables a b : term.
  Variables A B : Z.
  Hypothesis HA : ew w a v A.
  Hypothesis HB : ew w b v B.

  Lemma ew_mul : ew w (mul_t a b) v (reduce (A * B)).
  Proof. apply ew_reduce; [apply ew_fe_mul | apply ew_sc_mul]; assumption. Qed.

  Lemma ew_sqr : ew w (sqr_t a) v (reduce (A * A)).
  Proof. apply ew_reduce; [apply ew_fe_sqr | apply ew_sc_sqr]; assumption. Qed.
End Products.

(** [Fp.mul]: the word, its bound [red_hi (ha hb)], and the product in F_p. *)
Theorem mul_spec w v a b A B ha hb :
  ew w a v A -> ew w b v B -> A <= ha -> B <= hb -> ha * hb < CRT_MAX ->
  ew w (mul_t a b) v (reduce (A * B)) /\
  reduce (A * B) <= red_hi (ha * hb) /\
  fe (reduce (A * B)) = (fe A * fe B) mod p.
Proof.
  intros HA HB Ha Hb Hm. pose proof (proj1 HA). pose proof (proj1 HB).
  assert (0 <= A * B <= ha * hb) by nia.
  split; [apply ew_mul; assumption|].
  split; [apply reduce_le; lia | apply fe_reduce_mul; lia].
Qed.

Theorem sqr_spec w v a A ha :
  ew w a v A -> A <= ha -> ha * ha < CRT_MAX ->
  ew w (sqr_t a) v (reduce (A * A)) /\
  reduce (A * A) <= red_hi (ha * ha) /\
  fe (reduce (A * A)) = (fe A * fe A) mod p.
Proof.
  intros HA Ha Hm. pose proof (proj1 HA).
  assert (0 <= A * A <= ha * ha) by nia.
  split; [apply ew_sqr; assumption|].
  split; [apply reduce_le; lia | apply fe_reduce_mul; lia].
Qed.

(** ** Multiplication by a constant

    [Fp.mul_const a c]: the Montgomery constant c (= x R mod p for the field constant x) folded
    into the reduction, four jets.  It computes the same word as reducing A c. *)
Definition mul_const_t (a : term) (c : Z) : term :=
  sc_add_t (sc_mul_t a (kw ((c * C3) mod n_s)))
           (sc_mul_t (fe_mul_t a (kw ((c * C1) mod p_s))) (kw C23)).

Lemma mul_const_reduce A c :
  ((A * ((c * C3) mod n_s)) mod n_s + (((A * ((c * C1) mod p_s)) mod p_s) * C23) mod n_s) mod n_s =
  reduce (A * c).
Proof.
  pose proof p_s_bounds. pose proof n_s_bounds.
  unfold reduce, C23. cbv zeta.
  set (m := ((A * c) mod p_s * C1) mod p_s).
  replace ((A * ((c * C1) mod p_s)) mod p_s) with m.
  2:{ unfold m. rewrite Z.mul_mod_idemp_l, Z.mul_mod_idemp_r by lia. f_equal. ring. }
  rewrite <- (Z.add_mod (A * c)), Z.mul_mod_idemp_l by lia.
  rewrite Z.mul_mod_idemp_r, (Z.mul_mod_idemp_r m) by lia.
  rewrite <- Z.add_mod by lia. f_equal. ring.
Qed.

Theorem mul_const_spec w v a A ha c :
  ew w a v A -> A <= ha -> 0 <= c -> ha * c < CRT_MAX ->
  ew w (mul_const_t a c) v (reduce (A * c)) /\
  reduce (A * c) <= red_hi (ha * c) /\
  fe (reduce (A * c)) = (fe A * fe c) mod p.
Proof.
  intros HA Ha Hc Hm. pose proof (proj1 HA).
  assert (0 <= A * c <= ha * c) by nia.
  split.
  - split; [apply mod_n_s_word|]. rewrite <- mul_const_reduce.
    apply ew_sc_add; [apply ew_sc_mul; [exact HA | apply ew_kw, mod_n_s_word]|].
    apply ew_sc_mul; [apply ew_fe_mul; [exact HA | apply ew_kw, mod_p_s_word] | apply ew_kw, C23_word].
  - split; [apply reduce_le; lia | apply fe_reduce_mul; lia].
Qed.

(** ** Sums and negation *)

Definition add_t (a b : term) : term := fe_add_t a b.
(** [Fp.neg a]: c - A for a multiple c of p at least the bound of A. *)
Definition neg_t (a : term) (c : Z) : term := fe_add_t (fe_neg_t a) (kw c).
Definition sub_t (a b : term) (c : Z) : term := add_t a (neg_t b c).

Theorem add_spec w v a b A B :
  ew w a v A -> ew w b v B -> A + B < p_s ->
  ew w (add_t a b) v (A + B) /\ fe (A + B) = (fe A + fe B) mod p.
Proof.
  intros HA HB Hs. pose proof (proj1 HA). pose proof (proj1 HB). pose proof p_bounds.
  split.
  - rewrite <- (Z.mod_small (A + B) p_s) by lia. apply ew_fe_add; assumption.
  - unfold fe. rewrite <- Z.add_mod by lia. f_equal. ring.
Qed.

Theorem neg_spec w v a A c :
  ew w a v A -> A <= c -> c < p_s -> c mod p = 0 ->
  ew w (neg_t a c) v (c - A) /\ fe (c - A) = (- fe A) mod p.
Proof.
  intros HA Hc Hcs Hp. pose proof (proj1 HA). pose proof p_bounds. pose proof p_s_bounds.
  split.
  - replace (c - A) with ((- A mod p_s + c) mod p_s).
    + apply ew_fe_add; [apply ew_fe_neg; exact HA | apply ew_kw; lia].
    + rewrite Z.add_mod_idemp_l by lia. rewrite Z.mod_small by lia. ring.
  - unfold fe. replace (- ((A * R_inv) mod p)) with (0 - (A * R_inv) mod p) by ring.
    rewrite Zminus_mod_idemp_r, Z.mul_sub_distr_r, <- Zminus_mod_idemp_l.
    rewrite <- Z.mul_mod_idemp_l, Hp by lia. rewrite Z.mul_0_l, Z.mod_0_l by lia. reflexivity.
Qed.

Lemma mult_at_least_spec hi : 0 <= hi -> hi <= mult_at_least hi /\ mult_at_least hi mod p = 0.
Proof.
  intros H. pose proof p_bounds. unfold mult_at_least. split.
  - pose proof (Z.mod_pos_bound (hi + p - 1) p ltac:(lia)).
    pose proof (Z.div_mod (hi + p - 1) p ltac:(lia)). lia.
  - apply Z.mod_mul. lia.
Qed.

(** [Fp.sub a b]: a + (c - b), for c the multiple of p that [neg] picks. *)
Theorem sub_spec w v a b A B c :
  ew w a v A -> ew w b v B -> B <= c -> c mod p = 0 -> A + c < p_s ->
  ew w (sub_t a b c) v (A + (c - B)) /\ fe (A + (c - B)) = (fe A - fe B) mod p.
Proof.
  intros HA HB Hc Hp Hs. pose proof (proj1 HA). pose proof (proj1 HB). pose proof p_bounds.
  destruct (neg_spec w v b B c HB Hc ltac:(lia) Hp) as [Hn Hfn].
  destruct (add_spec w v a (neg_t b c) A (c - B) HA Hn ltac:(lia)) as [Ha Hfa].
  split; [exact Ha|]. rewrite Hfa, Hfn, Z.add_mod_idemp_r by lia. f_equal; ring.
Qed.

(** ** Comparison with a constant

    [Fp.assert_eq_const a x] on a word below 2p: the word is X or X + p, for X = x R mod p.  Its
    operand is read twice, so a computed one is first put in a scope; [a] is the projection. *)
Definition assert_eq_const_t (a : term) (X : Z) : term :=
  Comp (Comp (Pair (eq256_t a (kw X)) (eq256_t a (kw (X + p)))) (Jet Or1)) (Jet Verify).

Theorem assert_eq_const_spec w v a A X :
  ew w a v A -> A < 2 * p -> 0 <= X < p ->
  (succeeds w (assert_eq_const_t a X) v <-> A mod p = X).
Proof.
  intros HA HA2 HX. pose proof (proj1 HA). pose proof p_bounds. pose proof p_word.
  assert (2 * p < 2 ^ 256) by (vm_compute; reflexivity).
  unfold succeeds, assert_eq_const_t. cbn [eval].
  rewrite (eval_eq256 w v a (kw X) A X HA (ew_kw w v X ltac:(lia))).
  rewrite (eval_eq256 w v a (kw (X + p)) A (X + p) HA (ew_kw w v (X + p) ltac:(lia))).
  cbn [eval]. rewrite or_1_bits. cbn [eval]. rewrite verify_bit.
  destruct (Z.eqb_spec A X) as [->|Hne1].
  { rewrite Z.mod_small by lia. split; [reflexivity | discriminate]. }
  destruct (Z.eqb_spec A (X + p)) as [->|Hne2].
  - replace (X + p) with (X + 1 * p) by ring. rewrite Z.mod_add, Z.mod_small by lia.
    split; [reflexivity | discriminate].
  - cbn [orb]. split; [intros H'; exfalso; apply H'; reflexivity|]. intros Hm.
    pose proof (Z.div_mod A p ltac:(lia)) as E. rewrite Hm in E.
    assert (A / p = 0 \/ A / p = 1) as [Hq|Hq].
    { assert (0 <= A / p) by (apply Z.div_pos; lia).
      assert (A / p < 2) by (apply Z.div_lt_upper_bound; lia). lia. }
    all: rewrite Hq in E; lia.
Qed.

(** ** Sums of products: [Sym.crt_dot], [Fp.reduce_dot], [Fp.lin_const] *)

Import ListNotations.

Definition zsum (xs : list Z) : Z := fold_right Z.add 0 xs.

Lemma zsum_pair_up xs : zsum (pair_up Z.add xs) = zsum xs.
Proof.
  unfold zsum. revert xs. fix IH 1. intros [|x [|y r]]; cbn [pair_up fold_right]; try reflexivity.
  rewrite IH. ring.
Qed.

Lemma psum_zsum fuel xs : (1 <= length xs <= fuel)%nat -> psum_fuel Z.add 0 fuel xs = zsum xs.
Proof.
  revert xs; induction fuel as [|f IH]; intros xs Hl; [lia|].
  destruct xs as [|x [|y r]]; cbn [length] in Hl; [lia | cbn; ring |].
  cbn [psum_fuel]. rewrite IH, zsum_pair_up; [reflexivity|].
  pose proof (pair_up_length Z.add (x :: y :: r) ltac:(cbn; lia)). cbn [length] in *. lia.
Qed.

Lemma zsum_map_mul {X} (f : X -> Z) c xs : zsum (map (fun x => f x * c) xs) = zsum (map f xs) * c.
Proof. unfold zsum. induction xs as [|x xs IH]; cbn; [reflexivity | rewrite IH; ring]. Qed.

Lemma zsum_nonneg xs : Forall (fun x => 0 <= x) xs -> 0 <= zsum xs.
Proof. unfold zsum. induction 1; cbn; lia. Qed.

(** [t] computes Y mod M, for an integer Y: a sum's terms, before the sum is reduced. *)
Definition ewm (w : env) (v : value) (M : Z) (t : term) (Y : Z) : Prop := ew w t v (Y mod M).

Lemma ewm_fe_add w v a b A B :
  ewm w v p_s a A -> ewm w v p_s b B -> ewm w v p_s (fe_add_t a b) (A + B).
Proof.
  intros HA HB. pose proof p_s_bounds. unfold ewm.
  rewrite Z.add_mod by lia. apply ew_fe_add; assumption.
Qed.

Lemma ewm_sc_add w v a b A B :
  ewm w v n_s a A -> ewm w v n_s b B -> ewm w v n_s (sc_add_t a b) (A + B).
Proof.
  intros HA HB. pose proof n_s_bounds. unfold ewm.
  rewrite Z.add_mod by lia. apply ew_sc_add; assumption.
Qed.

(** A pairwise sum of [fe_add] (or [scalar_add]) computes the sum of its terms, reduced. *)
Lemma ewm_psum (M : Z) (add : term -> term -> term) w v ts Ys :
  (forall a b A B, ewm w v M a A -> ewm w v M b B -> ewm w v M (add a b) (A + B)) ->
  Forall2 (ewm w v M) ts Ys -> ts <> [] ->
  ewm w v M (pairwise_sum add Unit ts) (zsum Ys).
Proof.
  intros Hadd H Hne. pose proof (Forall2_length H) as Hl.
  assert (Hlen : (1 <= length ts)%nat) by (destruct ts; [congruence | cbn; lia]).
  rewrite <- (psum_zsum (length ts) Ys) by lia. unfold pairwise_sum.
  apply (psum_forall2 (ewm w v M) add Z.add Unit 0 (length ts) Hadd); [exact H | lia].
Qed.

(** *** [crt_dot]

    The operands are packed into a balanced tree (a pair per product, one word per square),
    and both multiplication jets run on every leaf in place; their results are summed per
    modulus.  [tree] is the term that packs the operands. *)

Definition jsel (fe sq : bool) : jet :=
  if fe then (if sq then FeSquare else FeMultiply) else (if sq then ScalarSquare else ScalarMultiply).

Fixpoint leaf_jets (fe : bool) (ps : list (list bool)) (sqs : list bool) : list term :=
  match ps, sqs with
  | p :: ps', sq :: sqs' => at_path p (Jet (jsel fe sq)) :: leaf_jets fe ps' sqs'
  | _, _ => []
  end.

Definition crt_dot_t (tree : term) (sqs : list bool) : term :=
  Comp tree (Pair (pairwise_sum fe_add_t Unit (leaf_jets true (balanced_paths (length sqs)) sqs))
                  (pairwise_sum sc_add_t Unit (leaf_jets false (balanced_paths (length sqs)) sqs))).

(** [Fp.reduce_dot]: the sum in CRT form, reduced once. *)
Definition reduce_dot_t (tree : term) (sqs : list bool) : term :=
  Comp (crt_dot_t tree sqs) (reduce_t (Take Iden) (Drop Iden)).

(** A leaf: a product A B, or a square A A. *)
Definition leaf : Type := (Z * option Z)%type.
Definition leaf_val (l : leaf) : value :=
  match snd l with None => encode 8 (fst l) | Some B => VPair (encode 8 (fst l)) (encode 8 B) end.
Definition leaf_prod (l : leaf) : Z := match snd l with None => fst l * fst l | Some B => fst l * B end.
Definition leaf_fe (l : leaf) : Z :=
  match snd l with None => fe (fst l) * fe (fst l) | Some B => fe (fst l) * fe B end.
Definition is_sq (l : leaf) : bool := match snd l with None => true | Some _ => false end.
Definition leaf_word (l : leaf) : Prop :=
  0 <= fst l < 2 ^ 256 /\ match snd l with None => True | Some B => 0 <= B < 2 ^ 256 end.

Lemma leaf_jet_ewm w tv p l (f : bool) :
  leaf_word l -> get_path p tv = Some (leaf_val l) ->
  ewm w tv (if f then p_s else n_s) (at_path p (Jet (jsel f (is_sq l)))) (leaf_prod l).
Proof.
  intros [HA HB] Hp. destruct l as [A [B|]]; cbn [fst snd leaf_val leaf_prod is_sq] in *;
    unfold ewm, ew; destruct f; cbn [jsel];
    (split; [first [apply mod_p_s_word | apply mod_n_s_word] |]);
    rewrite eval_at_path, Hp;
    first [ apply fe_multiply_words | apply scalar_multiply_words
          | apply fe_square_word | apply scalar_square_word ]; assumption.
Qed.

Lemma leaf_jets_ewm w tv (f : bool) ps ls :
  Forall leaf_word ls ->
  Forall2 (fun p x => get_path p tv = Some x) ps (map leaf_val ls) ->
  Forall2 (ewm w tv (if f then p_s else n_s)) (leaf_jets f ps (map is_sq ls)) (map leaf_prod ls).
Proof.
  intros Hw. revert ps. induction Hw as [|l ls Hl Hw IH]; intros ps H; inversion H; subst; cbn.
  - constructor.
  - constructor; [apply leaf_jet_ewm | apply IH]; assumption.
Qed.

Lemma Forall2_nonempty {X Y} (R : X -> Y -> Prop) xs ys : Forall2 R xs ys -> ys <> [] -> xs <> [].
Proof. intros H Hy. destruct H; congruence. Qed.

Theorem crt_dot_spec w v tree ls :
  ls <> [] -> Forall leaf_word ls ->
  eval w tree v = Some (balanced VPair VUnit (map leaf_val ls)) ->
  eval w (crt_dot_t tree (map is_sq ls)) v =
  Some (VPair (encode 8 (zsum (map leaf_prod ls) mod p_s)) (encode 8 (zsum (map leaf_prod ls) mod n_s))).
Proof.
  intros Hne Hw Ht. unfold crt_dot_t. rewrite length_map.
  set (tv := balanced VPair VUnit (map leaf_val ls)) in *.
  assert (Hm : map leaf_val ls <> []) by (destruct ls; [congruence | discriminate]).
  pose proof (balanced_paths_get (map leaf_val ls) Hm) as Hp. rewrite length_map in Hp.
  assert (Hpn : map leaf_prod ls <> []) by (destruct ls; [congruence | discriminate]).
  pose proof (leaf_jets_ewm w tv true _ ls Hw Hp) as Hf.
  pose proof (leaf_jets_ewm w tv false _ ls Hw Hp) as Hs.
  destruct (ewm_psum p_s fe_add_t w tv _ _ (ewm_fe_add w tv) Hf (Forall2_nonempty _ _ _ Hf Hpn))
    as [_ Ef].
  destruct (ewm_psum n_s sc_add_t w tv _ _ (ewm_sc_add w tv) Hs (Forall2_nonempty _ _ _ Hs Hpn))
    as [_ Es].
  cbn [eval]. rewrite Ht. cbn [eval]. rewrite Ef, Es. reflexivity.
Qed.

Lemma leaf_fe_mod l : (leaf_prod l * R_inv * R_inv) mod p = leaf_fe l mod p.
Proof.
  pose proof p_bounds. destruct l as [A [B|]]; unfold leaf_prod, leaf_fe, fe; cbn [fst snd];
    rewrite <- Z.mul_mod by lia; f_equal; ring.
Qed.

Lemma zsum_fe ls : (zsum (map leaf_prod ls) * R_inv * R_inv) mod p = zsum (map leaf_fe ls) mod p.
Proof.
  pose proof p_bounds. unfold zsum. induction ls as [|l ls IH]; cbn [map fold_right]; [reflexivity|].
  replace ((leaf_prod l + fold_right Z.add 0 (map leaf_prod ls)) * R_inv * R_inv)
    with (leaf_prod l * R_inv * R_inv + fold_right Z.add 0 (map leaf_prod ls) * R_inv * R_inv) by ring.
  rewrite Z.add_mod, IH, leaf_fe_mod, <- Z.add_mod by lia. reflexivity.
Qed.

Theorem reduce_dot_spec w v tree ls hi :
  ls <> [] -> Forall leaf_word ls ->
  eval w tree v = Some (balanced VPair VUnit (map leaf_val ls)) ->
  zsum (map leaf_prod ls) <= hi -> hi < CRT_MAX ->
  ew w (reduce_dot_t tree (map is_sq ls)) v (reduce (zsum (map leaf_prod ls))) /\
  reduce (zsum (map leaf_prod ls)) <= red_hi hi /\
  fe (reduce (zsum (map leaf_prod ls))) = zsum (map leaf_fe ls) mod p.
Proof.
  intros Hne Hw Ht Hle Hhi. set (S := zsum (map leaf_prod ls)).
  assert (HS : 0 <= S).
  { apply zsum_nonneg. clear -Hw. induction Hw as [|[A [B|]] ls [HA HB] Hw IH]; constructor;
      cbn [leaf_prod fst snd] in *; auto; nia. }
  assert (Hr : ew w (reduce_t (Take Iden) (Drop Iden))
                (VPair (encode 8 (S mod p_s)) (encode 8 (S mod n_s))) (reduce S)).
  { apply ew_reduce; (split; [first [apply mod_p_s_word | apply mod_n_s_word] | reflexivity]). }
  split; [|split].
  - destruct Hr as [Hr0 Hr]. split; [exact Hr0|].
    unfold reduce_dot_t. cbn [eval]. rewrite crt_dot_spec by assumption. exact Hr.
  - apply reduce_le; lia.
  - rewrite fe_reduce by lia. apply zsum_fe.
Qed.

(** *** [lin_const]: a sum of terms by constants, folded into one reduction

    Each operand x with the Montgomery constant c (= k R mod p for the field constant k) gives
    one [fe_multiply] and one [scalar_multiply]; the two sums are combined as in [mul_const].
    [lin_const_t] takes (operand, c) pairs; the lemma takes (operand, c, its word). *)

Definition lin_const_t (xs : list (term * Z)) : term :=
  sc_add_t (pairwise_sum sc_add_t Unit (map (fun xc => sc_mul_t (fst xc) (kw ((snd xc * C3) mod n_s))) xs))
           (sc_mul_t (pairwise_sum fe_add_t Unit
                        (map (fun xc => fe_mul_t (fst xc) (kw ((snd xc * C1) mod p_s))) xs))
                     (kw C23)).

Lemma reduce_folded S :
  ((S * C3) mod n_s + (((S * C1) mod p_s) * C23) mod n_s) mod n_s = reduce S.
Proof.
  pose proof p_s_bounds. pose proof n_s_bounds.
  unfold reduce, C23. cbv zeta.
  replace ((S mod p_s * C1) mod p_s) with ((S * C1) mod p_s) by (rewrite Z.mul_mod_idemp_l; lia).
  set (m := (S * C1) mod p_s).
  rewrite <- (Z.add_mod S), Z.mul_mod_idemp_l, (Z.mul_mod_idemp_r m) by lia.
  rewrite <- Z.add_mod by lia. f_equal. ring.
Qed.

Definition lin_ops (ts : list (term * Z * Z)) : list (term * Z) := map (fun t => (fst (fst t), snd (fst t))) ts.
Definition lin_sum (ts : list (term * Z * Z)) : Z := zsum (map (fun t => snd t * snd (fst t)) ts).
Definition lin_fe (ts : list (term * Z * Z)) : Z := zsum (map (fun t => fe (snd t) * fe (snd (fst t))) ts).

Theorem lin_const_spec w v ts hi :
  ts <> [] ->
  Forall (fun t => ew w (fst (fst t)) v (snd t) /\ 0 <= snd (fst t)) ts ->
  lin_sum ts <= hi -> hi < CRT_MAX ->
  ew w (lin_const_t (lin_ops ts)) v (reduce (lin_sum ts)) /\
  reduce (lin_sum ts) <= red_hi hi /\
  fe (reduce (lin_sum ts)) = lin_fe ts mod p.
Proof.
  intros Hne Hts Hle Hhi. pose proof p_s_bounds. pose proof n_s_bounds. pose proof p_bounds.
  set (S := lin_sum ts).
  assert (HS : 0 <= S).
  { apply zsum_nonneg. clear -Hts. induction Hts as [|t ts [[HX _] Hc] _ IH]; constructor; auto. nia. }
  assert (Hne' : forall (X : Type) (f : term * Z * Z -> X), map f ts <> []) by (intros; destruct ts; [congruence | discriminate]).
  (* the two sums *)
  assert (Hf : Forall2 (ewm w v p_s)
                 (map (fun xc => fe_mul_t (fst xc) (kw ((snd xc * C1) mod p_s))) (lin_ops ts))
                 (map (fun t => snd t * snd (fst t) * C1) ts)).
  { unfold lin_ops. rewrite map_map. clear -Hts. induction Hts as [|t ts [HX Hc] _ IH]; constructor; auto.
    cbn [fst snd]. unfold ewm. pose proof p_s_bounds.
    replace ((snd t * snd (fst t) * C1) mod p_s) with ((snd t * ((snd (fst t) * C1) mod p_s)) mod p_s)
      by (rewrite Z.mul_mod_idemp_r by lia; f_equal; ring).
    apply ew_fe_mul; [exact HX | apply ew_kw, mod_p_s_word]. }
  assert (Hs : Forall2 (ewm w v n_s)
                 (map (fun xc => sc_mul_t (fst xc) (kw ((snd xc * C3) mod n_s))) (lin_ops ts))
                 (map (fun t => snd t * snd (fst t) * C3) ts)).
  { unfold lin_ops. rewrite map_map. clear -Hts. induction Hts as [|t ts [HX Hc] _ IH]; constructor; auto.
    cbn [fst snd]. unfold ewm. pose proof n_s_bounds.
    replace ((snd t * snd (fst t) * C3) mod n_s) with ((snd t * ((snd (fst t) * C3) mod n_s)) mod n_s)
      by (rewrite Z.mul_mod_idemp_r by lia; f_equal; ring).
    apply ew_sc_mul; [exact HX | apply ew_kw, mod_n_s_word]. }
  pose proof (ewm_psum p_s fe_add_t w v _ _ (ewm_fe_add w v) Hf (Forall2_nonempty _ _ _ Hf (Hne' _ _))) as Ef.
  pose proof (ewm_psum n_s sc_add_t w v _ _ (ewm_sc_add w v) Hs (Forall2_nonempty _ _ _ Hs (Hne' _ _))) as Es.
  rewrite (zsum_map_mul (fun t => snd t * snd (fst t))) in Ef, Es. fold (lin_sum ts) in Ef, Es. fold S in Ef, Es.
  unfold ewm in Ef, Es.
  split; [|split].
  - rewrite <- reduce_folded. unfold lin_const_t.
    apply ew_sc_add; [exact Es|]. apply ew_sc_mul; [exact Ef | apply ew_kw, C23_word].
  - apply reduce_le; lia.
  - rewrite fe_reduce by lia. unfold S, lin_sum, lin_fe, zsum. clear -H1.
    induction ts as [|t ts IH]; cbn [map fold_right]; [reflexivity|].
    replace ((snd t * snd (fst t) + fold_right Z.add 0 (map (fun t => snd t * snd (fst t)) ts)) * R_inv * R_inv)
      with (snd t * R_inv * (snd (fst t) * R_inv)
            + fold_right Z.add 0 (map (fun t => snd t * snd (fst t)) ts) * R_inv * R_inv) by ring.
    rewrite Z.add_mod, IH by lia.
    replace ((snd t * R_inv * (snd (fst t) * R_inv)) mod p) with ((fe (snd t) * fe (snd (fst t))) mod p)
      by (unfold fe; rewrite <- Z.mul_mod by lia; reflexivity).
    rewrite <- Z.add_mod by lia. reflexivity.
Qed.

(** ** The checks of [curve.py]

    [is_zero_flag d]: d = 0 (mod p), by comparing the word with every multiple of p up to its
    bound, or-ed together left to right; [zero_check] verifies the flag.  The operand is put in
    a scope first ([Fp.scope]), so the comparisons read [Iden].  [n] is [d.hi // p]. *)

Definition or1_t (a b : term) : term := Comp (Pair a b) (Jet Or1).
Definition zero_cand (i : nat) : term := eq256_t Iden (kw (Z.of_nat i * p)).
Definition zero_flag_body (n : nat) : term := fold_left or1_t (map zero_cand (seq 1 n)) (zero_cand 0).
Definition is_zero_t (d : term) (n : nat) : term := Comp d (zero_flag_body n).
Definition zero_check_t (d : term) (n : nat) : term := Comp d (Comp (zero_flag_body n) (Jet Verify)).

Lemma eval_or_fold w v t b ts bs :
  eval w t v = Some (bit b) -> Forall2 (fun t b => eval w t v = Some (bit b)) ts bs ->
  eval w (fold_left or1_t ts t) v = Some (bit (fold_left orb bs b)).
Proof.
  intros Ht H. revert t b Ht. induction H as [|t' b' ts bs Ht' H IH]; intros t b Ht; [exact Ht|].
  cbn [fold_left]. apply IH. unfold or1_t. cbn [eval]. rewrite Ht, Ht'. apply or_1_bits.
Qed.

Lemma fold_orb bs b : fold_left orb bs b = b || existsb (fun x => x) bs.
Proof.
  revert b. induction bs as [|c bs IH]; intros b; cbn; [destruct b; reflexivity|].
  rewrite IH. destruct b, c; reflexivity.
Qed.

Lemma zero_flag_eval w D n :
  0 <= D < 2 ^ 256 -> D < (Z.of_nat n + 1) * p -> Z.of_nat n * p < 2 ^ 256 ->
  eval w (zero_flag_body n) (encode 8 D) = Some (bit (D mod p =? 0)).
Proof.
  intros HDw HD Hn. pose proof p_bounds. pose proof p_word.
  assert (Hc : forall i, (i <= n)%nat -> eval w (zero_cand i) (encode 8 D) = Some (bit (D =? Z.of_nat i * p))).
  { intros i Hi. apply eval_eq256; [split; [exact HDw | reflexivity] | apply ew_kw]. nia. }
  unfold zero_flag_body. rewrite (eval_or_fold w _ _ (D =? 0) _ (map (fun i => D =? Z.of_nat i * p) (seq 1 n))).
  - f_equal. f_equal. rewrite fold_orb. apply eq_iff_eq_true.
    rewrite Bool.orb_true_iff, existsb_exists, Z.eqb_eq, Z.eqb_eq. split.
    + intros [-> | (b & Hb & Hbt)]; [reflexivity|].
      apply in_map_iff in Hb as (i & Hi & _). rewrite Hbt in Hi. apply Z.eqb_eq in Hi.
      rewrite Hi. apply Z.mod_mul. lia.
    + intros Hm. pose proof (Z.div_mod D p ltac:(lia)) as E. rewrite Hm, Z.add_0_r in E.
      assert (Hq : 0 <= D / p <= Z.of_nat n).
      { split; [apply Z.div_pos; lia|]. apply Z.lt_succ_r, Z.div_lt_upper_bound; lia. }
      destruct (Z.eq_dec (D / p) 0) as [Hq0|Hq0]; [left; lia | right].
      exists true. split; [|reflexivity]. apply in_map_iff. exists (Z.to_nat (D / p)).
      split; [apply Z.eqb_eq; rewrite Z2Nat.id by lia; lia|]. apply in_seq. lia.
  - replace (Z.of_nat 0 * p) with 0 by lia. apply Hc. lia.
  - assert (Hs : forall i, In i (seq 1 n) -> (i <= n)%nat) by (intros i Hi; apply in_seq in Hi; lia).
    clear -Hc Hs. induction (seq 1 n) as [|i l IH]; cbn; constructor.
    + apply Hc, Hs. left. reflexivity.
    + apply IH. intros j Hj. apply Hs. right. exact Hj.
Qed.

Theorem is_zero_spec w v d D n :
  ew w d v D -> D < (Z.of_nat n + 1) * p -> Z.of_nat n * p < 2 ^ 256 ->
  eval w (is_zero_t d n) v = Some (bit (D mod p =? 0)).
Proof.
  intros [HD Ed] Hlt Hn. unfold is_zero_t. cbn [eval]. rewrite Ed. apply zero_flag_eval; lia.
Qed.

Theorem zero_check_spec w v d D n :
  ew w d v D -> D < (Z.of_nat n + 1) * p -> Z.of_nat n * p < 2 ^ 256 ->
  (succeeds w (zero_check_t d n) v <-> D mod p = 0).
Proof.
  intros [HD Ed] Hlt Hn. unfold succeeds, zero_check_t. cbn [eval]. rewrite Ed.
  rewrite zero_flag_eval by lia. cbn [eval]. rewrite verify_bit.
  destruct (Z.eqb_spec (D mod p) 0); split; congruence.
Qed.

(** [curve.py: eq_check a b]: [zero_check] of a - b, by [sub] with the multiple c of p. *)
Definition eq_check_t (a b : term) (c : Z) (n : nat) : term := zero_check_t (sub_t a b c) n.

Theorem eq_check_spec w v a b A B c n :
  ew w a v A -> ew w b v B -> B <= c -> c mod p = 0 -> A + c < p_s ->
  A + c < (Z.of_nat n + 1) * p -> Z.of_nat n * p < 2 ^ 256 ->
  (succeeds w (eq_check_t a b c n) v <-> fe A = fe B).
Proof.
  intros HA HB Hc Hp Hs Hlt Hn. pose proof (proj1 HA). pose proof (proj1 HB). pose proof p_bounds.
  destruct (sub_spec w v a b A B c HA HB Hc Hp Hs) as [Hd _].
  unfold eq_check_t. rewrite (zero_check_spec w v _ _ n Hd) by lia.
  rewrite fe_eq. replace (A + (c - B)) with (A - B + c) by ring.
  rewrite <- Zplus_mod_idemp_r, Hp, Z.add_0_r. split.
  - intros Hz. pose proof (Z.div_mod (A - B) p ltac:(lia)) as E. rewrite Hz, Z.add_0_r in E.
    replace A with (B + ((A - B) / p) * p) by lia. apply Z.mod_add. lia.
  - intros E. rewrite Zminus_mod, E, Z.sub_diag. apply Z.mod_0_l. lia.
Qed.

(** [curve.py: lt_const_check word bound]: word < bound, for a projected word (at path [q]) and a
    constant, by its four 64-bit limbs from the most significant one: lt0 or (eq0 and (lt1 or ...)). *)

Definition kw64 (c : Z) : term := Comp Unit (Const 6 c).
Definition limb_t (q lp : list bool) : term := at_path (q ++ lp) Iden.
Definition lt64_t (a b : term) : term := Comp (Pair a b) (Jet Lt64).
Definition eq64_t (a b : term) : term := Comp (Pair a b) (Jet Eq64).
Definition and1_t (a b : term) : term := Comp (Pair a b) (Jet And1).
(** Limb k of a word, counted from the least significant one. *)
Definition limb (x : Z) (k : Z) : Z := (x / 2 ^ (64 * k)) mod 2 ^ 64.

Definition lt_step (q lp : list bool) (c : Z) (acc : term) : term :=
  or1_t (lt64_t (limb_t q lp) (kw64 c)) (and1_t (eq64_t (limb_t q lp) (kw64 c)) acc).

Definition lt_const_t (q : list bool) (bound : Z) : term :=
  Comp (lt_step q [false; false] (limb bound 3)
         (lt_step q [false; true] (limb bound 2)
           (lt_step q [true; false] (limb bound 1)
             (lt64_t (limb_t q [true; true]) (kw64 (limb bound 0)))))) (Jet Verify).

Lemma lt_64_any x y :
  jet_sem Lt64 (VPair (encode 6 x) (encode 6 y)) = Some (bit (x mod 2 ^ 64 <? y mod 2 ^ 64)).
Proof. cbn [jet_sem]. unfold word_op2. rewrite !decode_encode. reflexivity. Qed.

Lemma eq_64_any x y :
  jet_sem Eq64 (VPair (encode 6 x) (encode 6 y)) = Some (bit (x mod 2 ^ 64 =? y mod 2 ^ 64)).
Proof. cbn [jet_sem]. unfold word_op2. rewrite !decode_encode. reflexivity. Qed.

Section Limbs.
  Variable w : env.
  Variable v : value.
  Variable q : list bool.
  Variable X : Z.
  Hypothesis Hq : get_path q v = Some (encode 8 X).

  Lemma limb_eval lp k :
    length lp = 2%nat -> modulus 6 ^ low lp = 2 ^ (64 * k) ->
    eval w (limb_t q lp) v = Some (encode 6 (X / 2 ^ (64 * k))).
  Proof.
    intros Hl Hk. unfold limb_t. rewrite eval_at_path, get_path_app, Hq.
    pose proof (get_path_word lp 6 X) as G. rewrite Hl in G. cbn [Nat.add] in G.
    rewrite G, Hk. reflexivity.
  Qed.

  Lemma lt_step_eval lp k c acc b :
    length lp = 2%nat -> modulus 6 ^ low lp = 2 ^ (64 * k) -> eval w acc v = Some (bit b) ->
    eval w (lt_step q lp c acc) v =
    Some (bit ((limb X k <? c mod 2 ^ 64) || ((limb X k =? c mod 2 ^ 64) && b))).
  Proof.
    intros Hl Hk Ha. unfold lt_step, or1_t, and1_t, lt64_t, eq64_t, kw64. cbn [eval].
    rewrite (limb_eval lp k Hl Hk), Ha. cbn [eval].
    rewrite lt_64_any, eq_64_any. cbn [eval]. rewrite and_1_bits. cbn [eval].
    rewrite or_1_bits. reflexivity.
  Qed.
End Limbs.

Lemma lex2 a c r s M :
  0 < M -> 0 <= r < M -> 0 <= s < M ->
  ((a <? c) || ((a =? c) && (r <? s)))%bool = (a * M + r <? c * M + s).
Proof.
  intros HM Hr Hs.
  destruct (Z.ltb_spec a c), (Z.eqb_spec a c), (Z.ltb_spec r s), (Z.ltb_spec (a * M + r) (c * M + s));
    cbn; try reflexivity; exfalso; nia.
Qed.

Lemma mod_split x k k' :
  0 <= k -> k' = k + 1 -> x mod 2 ^ (64 * k') = limb x k * 2 ^ (64 * k) + x mod 2 ^ (64 * k).
Proof.
  intros Hk ->. unfold limb. replace (64 * (k + 1)) with (64 * k + 64) by ring.
  rewrite Z.pow_add_r, Z.rem_mul_r by (try apply Z.pow_pos_nonneg; lia). ring.
Qed.

Lemma limb_mod x k : limb x k mod 2 ^ 64 = limb x k.
Proof. unfold limb. apply Z.mod_mod. lia. Qed.

Lemma mod_bound x k : 0 <= k -> 0 <= x mod 2 ^ (64 * k) < 2 ^ (64 * k).
Proof. intros Hk. apply Z.mod_pos_bound, Z.pow_pos_nonneg; lia. Qed.

Theorem lt_const_spec w v q X bound :
  get_path q v = Some (encode 8 X) -> 0 <= X < 2 ^ 256 -> 0 <= bound < 2 ^ 256 ->
  (succeeds w (lt_const_t q bound) v <-> X < bound).
Proof.
  intros Hq HX Hb.
  assert (H0 : eval w (lt64_t (limb_t q [true; true]) (kw64 (limb bound 0))) v =
               Some (bit (limb X 0 <? limb bound 0 mod 2 ^ 64))).
  { unfold lt64_t, kw64. cbn [eval]. rewrite (limb_eval w v q X Hq [true; true] 0 eq_refl eq_refl).
    cbn [eval]. rewrite lt_64_any. reflexivity. }
  pose proof (lt_step_eval w v q X Hq [true; false] 1 (limb bound 1) _ _ eq_refl eq_refl H0) as H1.
  pose proof (lt_step_eval w v q X Hq [false; true] 2 (limb bound 2) _ _ eq_refl eq_refl H1) as H2.
  pose proof (lt_step_eval w v q X Hq [false; false] 3 (limb bound 3) _ _ eq_refl eq_refl H2) as H3.
  unfold succeeds, lt_const_t. cbn [eval]. rewrite H3. cbn beta iota. rewrite verify_bit, !limb_mod.
  (* the comparison, limb by limb, is the comparison of the words *)
  replace (limb X 0) with (X mod 2 ^ (64 * 1)) by (unfold limb; rewrite Z.mul_0_r, Z.div_1_r; reflexivity).
  replace (limb bound 0) with (bound mod 2 ^ (64 * 1))
    by (unfold limb; rewrite Z.mul_0_r, Z.div_1_r; reflexivity).
  rewrite (lex2 (limb X 1) (limb bound 1) _ _ (2 ^ (64 * 1))) by (apply Z.pow_pos_nonneg || apply mod_bound; lia).
  rewrite <- (mod_split X 1 2), <- (mod_split bound 1 2) by lia.
  rewrite (lex2 (limb X 2) (limb bound 2) _ _ (2 ^ (64 * 2))) by (apply Z.pow_pos_nonneg || apply mod_bound; lia).
  rewrite <- (mod_split X 2 3), <- (mod_split bound 2 3) by lia.
  rewrite (lex2 (limb X 3) (limb bound 3) _ _ (2 ^ (64 * 3))) by (apply Z.pow_pos_nonneg || apply mod_bound; lia).
  rewrite <- (mod_split X 3 4), <- (mod_split bound 3 4) by lia.
  replace (2 ^ (64 * 4)) with (2 ^ 256) by reflexivity.
  rewrite !Z.mod_small by lia.
  destruct (Z.ltb_spec X bound); split; try congruence; lia.
Qed.
