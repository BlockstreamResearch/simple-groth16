(** * The window factors of [main]'s addition steps

    An addition step with windows computes g_N, g_D before it calls [STEP_A] ([pairing.py: win_factors]):
    in an environment of its own (the input word, z, z^2, zeta and E(c^-+1), if the step adds +-B), it
    computes kappa at zeta ([lin_const]), then for each window [T6] on the table entry (b1, b2) that a
    byte of the input selects ([select_const]), and multiplies the results.  Here: the pieces that every
    such step shares.  A table is a case tree of depth 8 over 256 constants of 4 words each. *)

From Stdlib Require Import ZArith List Lia.
From Groth16 Require Import Simplicity.Value Simplicity.Term Simplicity.Layout Arith.Constants Arith.Montgomery Arith.Blocks.
From Groth16 Require Import Simplicity.Jets Cert.IR Cert.Decompile Pairing.Bounds Pairing.Relations Functions.Words Functions.T6 Generated.Functions.
Import ListNotations.
Open Scope Z_scope.

(** ** Wide constants: a constant of 1024 bits is 4 words, most significant first *)

Definition words4 (x : Z) : list Z :=
  map (fun y => y mod modulus 8) [x / modulus 9 / modulus 8; x / modulus 9; x / modulus 8; x].

Lemma encode10 x :
  encode 10 x = VPair (VPair (encode 8 (nth 0 (words4 x) 0)) (encode 8 (nth 1 (words4 x) 0)))
                      (VPair (encode 8 (nth 2 (words4 x) 0)) (encode 8 (nth 3 (words4 x) 0))).
Proof. cbn [words4 map nth]. rewrite !encode_mod, (encode_S 9), !(encode_S 8). reflexivity. Qed.

Lemma words4_range x i : 0 <= nth i (words4 x) 0 < 2 ^ 256.
Proof.
  replace (2 ^ 256) with (modulus 8) by reflexivity.
  assert (0 < modulus 8) by (vm_compute; reflexivity).
  destruct i as [|[|[|[|i]]]]; cbn [words4 map nth]; try (apply Z.mod_pos_bound; lia). destruct i; lia.
Qed.

(** ** A table: the case tree of [select_const] over its 256 entries *)

Definition leafc (xs : list Z) (d : Z) : term := Comp Unit (Comp Unit (Const 10 (nth (Z.to_nat d) xs 0))).

(** The entries of a case tree, in order (not trusted: [ctree 8 (leafc xs) 0 = t] is checked). *)
Fixpoint ctree_leaves (t : term) : list Z :=
  match t with
  | Case a b => ctree_leaves a ++ ctree_leaves b
  | Comp Unit (Comp Unit (Const _ x)) => [x]
  | _ => []
  end.

(** Every entry is 4 words below p. *)
Definition tab_ok (xs : list Z) : bool :=
  (length xs =? 256)%nat && forallb (fun x => forallb (fun y => y <=? p - 1) (words4 x)) xs.

(** The entry as (b1, b2) in F_p2, b1 = b_0 + b_1 zeta and b2 = b_2 + b_3 zeta. *)
Definition wentry (x : Z) : (Z * Z) * (Z * Z) :=
  let b := map fe (words4 x) in ((nth 0 b 0, nth 1 b 0), (nth 2 b 0, nth 3 b 0)).

(** The byte of the input word X at the path q (5 steps into the word). *)
Definition wdig (X : Z) (q : list bool) : Z := (X / modulus 3 ^ low q) mod 256.

(** ** One window: [T6] on the selected entry and (z, z^2, zeta, kappa)

    It runs on (kappa, env), env = (((X, z), z^2), (zeta, base)); [qi] is the byte's path in X. *)

Definition wargs : term :=
  Pair (Pair (at_path [true; false; false; true] Iden) (at_path [true; false; true] Iden))
       (Pair (at_path [true; true; false] Iden) (at_path [false] Iden)).

Definition wcall (qi : list bool) (xs : list Z) : term :=
  Comp (Pair (Comp (Comp (at_path ([true; false; false; false] ++ qi) Iden) DIGIT8) (ctree 8 (leafc xs) 0)) wargs) T6.

Definition wenv (X Z1 Z2 ZT : Z) (base : value) : value :=
  VPair (VPair (VPair (encode 8 X) (encode 8 Z1)) (encode 8 Z2)) (VPair (encode 8 ZT) base).

(** T6's variables: the entry's 4 words, then z, z^2, zeta, kappa. *)
Definition t6v (x Z1 Z2 ZT K : Z) : nat -> Z :=
  fun i => nth i (map fe (words4 x ++ [Z1; Z2; ZT; K])) 0.

(** The table lookup: the case tree on the byte reaches its entry, 4 words. *)
Lemma wsel w qi xs X K Z1 Z2 ZT base :
  length qi = 5%nat ->
  eval w (Comp (Comp (at_path ([true; false; false; false] ++ qi) Iden) DIGIT8) (ctree 8 (leafc xs) 0))
       (VPair (encode 8 K) (wenv X Z1 Z2 ZT base)) = Some (encode 10 (nth (Z.to_nat (wdig X qi)) xs 0)).
Proof.
  intros Hq.
  assert (Hg : get_path ([true; false; false; false] ++ qi) (VPair (encode 8 K) (wenv X Z1 Z2 ZT base))
               = Some (encode 3 (X / modulus 3 ^ low qi))).
  { rewrite get_path_app. cbn [get_path wenv].
    replace (encode 8 X) with (encode (length qi + 3) X) by (rewrite Hq; reflexivity). apply get_path_word. }
  rewrite (eval_select _ _ _ _ _ Hg). reflexivity.
Qed.

(** T6's input: the entry (4 words below p) and (z, z^2, zeta, kappa). *)
Lemma wentry_matches x Z1 Z2 ZT K :
  (forall i, nth i (words4 x) 0 <= p - 1) ->
  0 <= Z1 <= KB -> 0 <= Z2 <= KB -> 0 <= ZT <= KB -> 0 <= K <= KB ->
  matches (t6v x Z1 Z2 ZT K) (VPair (encode 10 x)
     (VPair (VPair (encode 8 Z1) (encode 8 Z2)) (VPair (encode 8 ZT) (encode 8 K)))) t6_in.
Proof.
  intros Hx H1 H2 H3 HK. assert (HKB : KB < 2 ^ 256) by (vm_compute; reflexivity).
  rewrite encode10.
  set (w0 := nth 0 (words4 x) 0). set (w1 := nth 1 (words4 x) 0).
  set (w2 := nth 2 (words4 x) 0). set (w3 := nth 3 (words4 x) 0).
  assert (Hw : words4 x = [w0; w1; w2; w3]) by reflexivity.
  pose proof (Hx 0%nat). pose proof (Hx 1%nat). pose proof (Hx 2%nat). pose proof (Hx 3%nat).
  pose proof (words4_range x 0). pose proof (words4_range x 1). pose proof (words4_range x 2).
  pose proof (words4_range x 3).
  unfold t6_in, t6v. rewrite Hw.
  cbv [ws balanced bal_fuel combine seq map length firstn skipn Nat.div2 fst snd Nat.add repeat matches].
  cbn [pden nth app].
  repeat match goal with |- _ /\ _ => split end;
    match goal with |- exists X, mword _ (encode 8 ?Y) _ _ _ => exists Y end;
    (split; [reflexivity|]); rewrite Z.mod_small by apply fe_range;
    repeat split; try reflexivity; lia.
Qed.

Lemma wcall_ok w qi xs X Z1 Z2 ZT K base :
  length qi = 5%nat -> tab_ok xs = true -> 0 <= X < 2 ^ 256 ->
  0 <= Z1 <= KB -> 0 <= Z2 <= KB -> 0 <= ZT <= KB -> 0 <= K <= KB ->
  exists g, eval w (wcall qi xs) (VPair (encode 8 K) (wenv X Z1 Z2 ZT base)) = Some g /\
    matches (fun i => nth i (t6_spec (t6v (nth (Z.to_nat (wdig X qi)) xs 0) Z1 Z2 ZT K)) 0) g t6_res.
Proof.
  intros Hq Ht HX H1 H2 H3 HK.
  set (x := nth (Z.to_nat (wdig X qi)) xs 0).
  assert (Hx : forall i, nth i (words4 x) 0 <= p - 1).
  { apply andb_prop in Ht. destruct Ht as [Hlen Hall]. apply Nat.eqb_eq in Hlen.
    intros i. rewrite forallb_forall in Hall.
    assert (Hin : In x xs).
    { unfold x. apply nth_In. rewrite Hlen. unfold wdig.
      assert (0 <= (X / modulus 3 ^ low qi) mod 256 < 256) by (apply Z.mod_pos_bound; lia). lia. }
    specialize (Hall x Hin). rewrite forallb_forall in Hall.
    destruct (Nat.lt_ge_cases i 4) as [Hi|Hi].
    - apply Z.leb_le, Hall, nth_In. exact Hi.
    - rewrite nth_overflow by exact Hi. pose proof p_bounds. lia. }
  destruct (T6_spec w _ _ (wentry_matches x Z1 Z2 ZT K Hx H1 H2 H3 HK)) as [g [Hev HR]].
  exists g. split; [|exact HR].
  pose proof (wsel w qi xs X K Z1 Z2 ZT base Hq) as Hs.
  unfold wcall. set (sel := Comp (Comp _ DIGIT8) _) in *. cbn [eval]. rewrite Hs. cbn [wargs at_path eval wenv get_path].
  unfold x in Hev. exact Hev.
Qed.

(** ** kappa at zeta: [lin_const] of (1, kappa_0) and (zeta, kappa_1), on env *)

Definition ONE : Z := 0x0e0a77c19a07df2f666ea36f7879462c0a78eb28f5c70b3dd35d438cc58f09cc.
Definition KC0 : Z := (114379990588080632064746948606142933367254497047766898624342247617568483029325 * C1_inv) mod p_s.
Definition KC1 : Z := (25888475235985328245107334046657865576950606327683865943781167156239780109518 * C1_inv) mod p_s.

Definition kappa_t : term := lin_const_t [(kw ONE, KC0); (at_path [true; false] Iden, KC1)].

(** Its operands, with the words they take. *)
Definition kts (ZT : Z) : list (term * Z * Z) := [(kw ONE, KC0, ONE); (at_path [true; false] Iden, KC1, ZT)].

Lemma kappa_ops ZT : kappa_t = lin_const_t (lin_ops (kts ZT)).
Proof. reflexivity. Qed.

Lemma kappa_sum ZT : 0 <= ZT <= KB -> lin_sum (kts ZT) <= ONE * KC0 + KB * KC1.
Proof.
  intros HZ. unfold lin_sum, kts, zsum. cbn [map fold_right fst snd].
  assert (0 <= KC1) by (vm_compute; congruence). nia.
Qed.

Lemma kappa_args w X Z1 Z2 ZT base :
  0 <= ZT <= KB ->
  Forall (fun t => ew w (fst (fst t)) (wenv X Z1 Z2 ZT base) (snd t) /\ 0 <= snd (fst t)) (kts ZT).
Proof.
  intros HZ. assert (HKB : KB < 2 ^ 256) by (vm_compute; reflexivity). unfold kts. cbn [fst snd].
  assert (0 <= KC0) by (vm_compute; congruence). assert (0 <= KC1) by (vm_compute; congruence).
  constructor; [split; [apply ew_kw; vm_compute; split; congruence | assumption]|].
  constructor; [split; [split; [cbn [fst snd]; lia | cbn [fst snd]; rewrite eval_at_path; reflexivity] | assumption]
               | constructor].
Qed.

Lemma kappa_fe ZT : lin_fe (kts ZT) mod p = (fst KAPPA + snd KAPPA * fe ZT) mod p.
Proof.
  unfold lin_fe, kts, zsum. cbn [map fold_right fst snd].
  replace (fe ONE) with 1 by (vm_compute; reflexivity).
  replace (fe KC0) with (fst KAPPA) by (vm_compute; reflexivity).
  replace (fe KC1) with (snd KAPPA) by (vm_compute; reflexivity).
  f_equal. ring.
Qed.

Lemma kappa_ok w X Z1 Z2 ZT base :
  0 <= ZT <= KB ->
  exists K, eval w kappa_t (wenv X Z1 Z2 ZT base) = Some (encode 8 K) /\ 0 <= K <= KB /\
    fe K = (fst KAPPA + snd KAPPA * fe ZT) mod p.
Proof.
  intros HZ.
  destruct (lin_const_spec w (wenv X Z1 Z2 ZT base) (kts ZT) (ONE * KC0 + KB * KC1)) as [[HK0 HK] [Hb Hfe]].
  - discriminate.
  - exact (kappa_args w X Z1 Z2 ZT base HZ).
  - exact (kappa_sum ZT HZ).
  - vm_compute. reflexivity.
  - exists (reduce (lin_sum (kts ZT))). split; [rewrite (kappa_ops ZT); exact HK|]. split.
    + assert (red_hi (ONE * KC0 + KB * KC1) <= KB) by (vm_compute; congruence). lia.
    + rewrite Hfe. apply kappa_fe.
Qed.
