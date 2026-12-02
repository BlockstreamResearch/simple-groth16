(** * Pilot: simple-groth16's [examples/fp_mul.simpl] is correct, for every witness

    [fp_mul.simpl] is the smallest piece of the verifier: one multiplication in BN254's field,
    23 generated lines ([Generated/FpMul.v] is their translation).  Its witness is two words
    a and b, field elements in Montgomery form.  The program

    - checks that the two top bits of a and of b are 0 ([n16] to [n21]),
    - multiplies them with the secp256k1 jets and reduces the product ([n1] to [n9]),
    - accepts if the result is the expected word, or that word plus p ([n11] to [n15]).

    [fp_mul_correct] says exactly which witnesses it accepts: those that are two words below
    2^254 whose field elements multiply to the expected one.  Both directions: the program
    accepts no other witness (soundness), and accepts every such one (completeness).

    The proof composes the pieces the way the program does.  The bit checks give the bound
    a, b < 2^254; that bound gives a b < CRT_MAX, the precondition of [Montgomery.reduce_exact];
    the theorem then says what [n9] computes; and [n9]'s output is below 2p, which is what the
    final comparison assumes.  Each step uses only the statements of the others. *)

From Stdlib Require Import ZArith Bool String Lia.
From Groth16 Require Import Simplicity.Value Simplicity.Jets Simplicity.Term.
From Groth16 Require Import Arith.Constants Arith.Montgomery Generated.FpMul.
Open Scope Z_scope.

(** The expected product in Montgomery form, the word of [k10]; [k12] is that word plus p. *)
Definition expected : Z := 0x0229747b29e4416505ccb29c373055ec9ad9278333dd9d8b6ca1ddc40784b131.

(** The field element a Montgomery word x stands for: x R^-1 mod p. *)
Definition from_mont (x : Z) : Z := (x * R_inv) mod p.

Definition input (a b : Z) : value := VPair (encode 8 a) (encode 8 b).

(** ** The program's constants are the ones of [Arith.Constants] *)

Lemma k3_C1 : k3 = Comp Unit (Const 8 C1). Proof. reflexivity. Qed.
Lemma k5_p : k5 = Comp Unit (Const 8 p). Proof. reflexivity. Qed.
Lemma k8_C3 : k8 = Comp Unit (Const 8 C3). Proof. reflexivity. Qed.
Lemma k10_expected : k10 = Comp Unit (Const 8 expected). Proof. reflexivity. Qed.
Lemma k12_expected : k12 = Comp Unit (Const 8 (expected + p)). Proof. reflexivity. Qed.

Lemma expected_bounds : 0 <= expected < p.
Proof. split; vm_compute; congruence. Qed.

Lemma expected_word : 0 <= expected < 2 ^ 256.
Proof. split; vm_compute; congruence. Qed.

Lemma expected_p_word : 0 <= expected + p < 2 ^ 256.
Proof. split; vm_compute; congruence. Qed.

Lemma reduce_word S : 0 <= reduce S < 2 ^ 256.
Proof. unfold reduce. apply mod_n_s_word. Qed.

(** ** The multiplication: [n9] computes [reduce (a b)] *)

Section Multiplication.
  Variable w : env.
  Variables a b : Z.
  Hypothesis Ha : 0 <= a < 2 ^ 256.
  Hypothesis Hb : 0 <= b < 2 ^ 256.

  Let m := ((a * b) mod p_s * C1) mod p_s.

  Lemma n1_eval : eval w n1 (input a b) = Some (encode 8 ((a * b) mod p_s)).
  Proof. unfold n1, input. cbn [eval]. apply fe_multiply_words; assumption. Qed.

  Lemma n2_eval : eval w n2 (input a b) = Some (encode 8 ((a * b) mod n_s)).
  Proof. unfold n2, input. cbn [eval]. apply scalar_multiply_words; assumption. Qed.

  Lemma n4_eval : eval w n4 (input a b) = Some (encode 8 m).
  Proof.
    unfold n4. rewrite k3_C1. cbn [eval]. rewrite n1_eval. cbn [eval].
    apply fe_multiply_words; [apply mod_p_s_word | apply C1_word].
  Qed.

  Lemma n6_eval : eval w n6 (input a b) = Some (encode 8 ((m * p) mod n_s)).
  Proof.
    unfold n6. rewrite k5_p. cbn [eval]. rewrite n4_eval. cbn [eval].
    apply scalar_multiply_words; [apply mod_p_s_word | apply p_word].
  Qed.

  Lemma n7_eval :
    eval w n7 (input a b) = Some (encode 8 (((a * b) mod n_s + (m * p) mod n_s) mod n_s)).
  Proof.
    unfold n7. cbn [eval]. rewrite n2_eval, n6_eval. cbn [eval].
    apply scalar_add_words; apply mod_n_s_word.
  Qed.

  Lemma n9_eval : eval w n9 (input a b) = Some (encode 8 (reduce (a * b))).
  Proof.
    unfold n9. rewrite k8_C3. cbn [eval]. rewrite n7_eval. cbn [eval].
    rewrite scalar_multiply_words by (apply mod_n_s_word || apply C3_word).
    reflexivity.
  Qed.
End Multiplication.

(** ** The bound checks: [n18] and [n21] accept a word below 2^254 *)

(** Seven [take]s from a 256-bit word reach its top two bits: x / 2^254. *)
Lemma div_top x :
  x / modulus 7 / modulus 6 / modulus 5 / modulus 4 / modulus 3 / modulus 2 / modulus 1
  = x / 2 ^ 254.
Proof.
  rewrite !Z.div_div by (vm_compute; congruence).
  f_equal; try (vm_compute; reflexivity).
Qed.

Lemma top_two_bits y : 0 <= y < 4 -> negb (Z.odd (y / 2) || Z.odd y) = (y =? 0).
Proof. intros H. assert (y = 0 \/ y = 1 \/ y = 2 \/ y = 3) as [-> | [-> | [-> | ->]]] by lia; reflexivity. Qed.

Lemma top_quarter x : 0 <= x < 2 ^ 256 -> 0 <= x / 2 ^ 254 < 4.
Proof.
  intros Hx. assert (0 < 2 ^ 254) by reflexivity.
  split; [apply Z.div_pos; lia|].
  apply Z.div_lt_upper_bound; [lia|]. replace (2 ^ 254 * 4) with (2 ^ 256) by reflexivity. lia.
Qed.

Lemma top_zero x : 0 <= x < 2 ^ 256 -> (x / 2 ^ 254 =? 0) = (x <? 2 ^ 254).
Proof.
  intros Hx. assert (0 < 2 ^ 254) by reflexivity.
  destruct (Z.ltb_spec x (2 ^ 254)) as [Hlt | Hge].
  - rewrite Z.div_small by lia. reflexivity.
  - apply Z.eqb_neq. intros E. apply Z.div_small_iff in E; lia.
Qed.

(** Seven [take]s take a 256-bit word to its top two bits. *)
Definition top7 : term := Take (Take (Take (Take (Take (Take (Take Iden)))))).

Lemma top7_eval w x : eval w top7 (encode 8 x) = Some (encode 1 (x / 2 ^ 254)).
Proof. unfold top7. rewrite !eval_take_word. cbn [eval]. rewrite div_top. reflexivity. Qed.

(** Then or_1, complement_1 and verify on those two bits. *)
Ltac top_check :=
  change (Take (Take (Take (Take (Take (Take (Take Iden))))))) with top7; cbn [eval];
  rewrite top7_eval; cbn beta iota;
  rewrite encode_S, !encode_0, modulus_0, or_1_bits; cbn beta iota;
  rewrite complement_1_bit; cbn beta iota; rewrite verify_bit;
  rewrite top_two_bits, top_zero by first [assumption | apply top_quarter; assumption];
  reflexivity.

Lemma n18_eval w a b : 0 <= a < 2 ^ 256 ->
  eval w n18 (input a b) = if a <? 2 ^ 254 then Some VUnit else None.
Proof. intros Ha. unfold n18, n17, n16, input. top_check. Qed.

Lemma n21_eval w a b : 0 <= b < 2 ^ 256 ->
  eval w n21 (input a b) = if b <? 2 ^ 254 then Some VUnit else None.
Proof. intros Hb. unfold n21, n20, n19, input. top_check. Qed.

(** ** The comparison: [n15] accepts the expected word, or the expected word plus p *)

Lemma n15_eval w q : 0 <= q < 2 ^ 256 ->
  eval w n15 (encode 8 q) = if (q =? expected) || (q =? expected + p) then Some VUnit else None.
Proof.
  intros Hq. unfold n15, n14, n11, n13. rewrite k10_expected, k12_expected. cbn [eval].
  rewrite !eq_256_words by (assumption || apply expected_word || apply expected_p_word).
  cbn beta iota. rewrite or_1_bits. cbn beta iota. rewrite verify_bit. reflexivity.
Qed.

(** ** The whole body *)

Definition body : term := Comp (Pair n18 (Pair n21 (Comp n9 n15))) Unit.

Lemma main_body : main = Comp w_in body.
Proof. reflexivity. Qed.

Lemma body_eval w a b : 0 <= a < 2 ^ 256 -> 0 <= b < 2 ^ 256 ->
  eval w body (input a b) =
  if (a <? 2 ^ 254) && (b <? 2 ^ 254)
     && ((reduce (a * b) =? expected) || (reduce (a * b) =? expected + p))
  then Some VUnit else None.
Proof.
  intros Ha Hb. unfold body. cbn [eval].
  rewrite n18_eval, n21_eval, n9_eval by assumption. cbn beta iota.
  rewrite n15_eval by apply reduce_word.
  destruct (a <? 2 ^ 254), (b <? 2 ^ 254),
           ((reduce (a * b) =? expected) || (reduce (a * b) =? expected + p)); reflexivity.
Qed.

(** Whatever the program accepts is a pair of words: the jets read nothing else. *)
Lemma body_input w v r : eval w body v = Some r ->
  exists a b, v = input a b /\ 0 <= a < 2 ^ 256 /\ 0 <= b < 2 ^ 256.
Proof.
  unfold body. intros H.
  apply eval_comp_some in H as (c & H & _).
  apply eval_pair_some in H as (_ & d & _ & H & _).
  apply eval_pair_some in H as (_ & e & _ & H & _).
  apply eval_comp_some in H as (f & H & _).
  unfold n9 in H. apply eval_comp_some in H as (g & H & _).
  apply eval_pair_some in H as (h & _ & H & _ & _).
  unfold n7 in H. apply eval_comp_some in H as (i & H & _).
  apply eval_pair_some in H as (j & _ & H & _ & _).
  unfold n2 in H. apply eval_comp_some in H as (l & H & Hjet).
  apply eval_pair_some in H as (x & y & Hx & Hy & ->).
  apply eval_take_some in Hx as (x' & y' & -> & Hx).
  cbn [eval] in Hx, Hy. injection Hx as ->. injection Hy as ->.
  cbn [eval jet_sem word_op2] in Hjet.
  destruct (decode 8 x) as [a|] eqn:Ea; [|discriminate].
  destruct (decode 8 y) as [b|] eqn:Eb; [|discriminate].
  exists a, b. unfold input.
  rewrite (encode_decode _ _ _ Ea), (encode_decode _ _ _ Eb).
  apply decode_range in Ea. apply decode_range in Eb. rewrite modulus_8 in Ea, Eb. auto.
Qed.

(** ** The arithmetic of the final check *)

Lemma ps_R_inv x : (((x * R_inv) mod p) * p_s) mod p = x mod p.
Proof.
  pose proof p_bounds.
  rewrite Z.mul_mod_idemp_l by lia.
  replace (x * R_inv * p_s) with (x * (p_s * R_inv)) by ring.
  rewrite <- Z.mul_mod_idemp_r, R_inv_spec, Z.mul_1_r by lia. reflexivity.
Qed.

(** Multiplying by R^-1 is injective on F_p. *)
Lemma R_inv_cancel t e : 0 <= t < p -> 0 <= e < p ->
  ((t * R_inv) mod p =? (e * R_inv) mod p) = (t =? e).
Proof.
  intros Ht He. apply eq_iff_eq_true. rewrite !Z.eqb_eq. split; [|intros ->; reflexivity].
  intros E. rewrite <- (Z.mod_small t p), <- (Z.mod_small e p) by assumption.
  rewrite <- (ps_R_inv t), <- (ps_R_inv e), E. reflexivity.
Qed.

(** A word below 2p is the expected element iff it is the expected word or that plus p. *)
Lemma two_words q : 0 <= q < 2 * p ->
  ((q =? expected) || (q =? expected + p)) = (q mod p =? expected).
Proof.
  intros Hq. pose proof p_bounds. pose proof expected_bounds.
  pose proof (Z.div_mod q p ltac:(lia)). pose proof (Z.mod_pos_bound q p ltac:(lia)).
  assert (0 <= q / p < 2) by (split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia).
  assert (q / p = 0 \/ q / p = 1) as [Hd | Hd] by lia;
    apply eq_iff_eq_true; rewrite Bool.orb_true_iff, !Z.eqb_eq; rewrite Hd in *;
    split; intros; lia.
Qed.

Lemma product_check a b : 0 <= a < 2 ^ 254 -> 0 <= b < 2 ^ 254 ->
  ((reduce (a * b) =? expected) || (reduce (a * b) =? expected + p))
  = ((from_mont a * from_mont b) mod p =? from_mont expected).
Proof.
  intros Ha Hb. pose proof p_bounds. pose proof p_s_bounds. pose proof expected_bounds.
  (* a b is below 2^508, below CRT_MAX: the reduction is exact *)
  assert (Hab : 0 <= a * b < 2 ^ 254 * 2 ^ 254) by nia.
  assert (HS : 0 <= a * b < CRT_MAX).
  { assert (2 ^ 254 * 2 ^ 254 <= CRT_MAX) by (vm_compute; congruence). lia. }
  pose proof (reduce_bound _ HS) as [Hr0 Hr].
  pose proof (reduce_mod_p _ HS) as Hmod.
  (* and the reduced word is below 2p *)
  assert (Hr2 : reduce (a * b) < 2 * p).
  { assert (2 ^ 254 * 2 ^ 254 <= p * p_s) by (vm_compute; congruence). nia. }
  rewrite two_words by lia. rewrite Hmod.
  unfold from_mont. rewrite <- Z.mul_mod by lia.
  replace (a * R_inv * (b * R_inv)) with (a * b * R_inv * R_inv) by ring.
  rewrite <- (Z.mul_mod_idemp_l (a * b * R_inv) R_inv p) by lia.
  rewrite R_inv_cancel; [reflexivity | apply Z.mod_pos_bound; lia | assumption].
Qed.

(** ** The theorem *)

Theorem fp_mul_correct (w : env) :
  eval w main VUnit = Some VUnit <->
  exists a b, w "w_in"%string = Some (input a b) /\
    0 <= a < 2 ^ 254 /\ 0 <= b < 2 ^ 254 /\
    (from_mont a * from_mont b) mod p = from_mont expected.
Proof.
  assert (Hlt : 2 ^ 254 < 2 ^ 256) by reflexivity.
  rewrite main_body. unfold w_in. cbn [eval].
  destruct (w "w_in"%string) as [v|] eqn:Ew.
  2: { split; [intros H; discriminate H | intros (? & ? & H & _); discriminate H]. }
  split.
  - intros H. destruct (body_input _ _ _ H) as (a & b & -> & Ha & Hb).
    rewrite body_eval in H by assumption.
    destruct (a <? 2 ^ 254) eqn:Ea, (b <? 2 ^ 254) eqn:Eb; cbn [andb] in H; try discriminate H.
    apply Z.ltb_lt in Ea, Eb.
    destruct ((reduce (a * b) =? expected) || (reduce (a * b) =? expected + p)) eqn:Ep;
      try discriminate H.
    rewrite product_check in Ep by lia. apply Z.eqb_eq in Ep.
    exists a, b. repeat split; lia || assumption.
  - intros (a & b & Hv & Ha & Hb & Hp). injection Hv as ->.
    rewrite body_eval by lia. rewrite product_check by lia.
    assert (Ea : (a <? 2 ^ 254) = true) by (apply Z.ltb_lt; lia).
    assert (Eb : (b <? 2 ^ 254) = true) by (apply Z.ltb_lt; lia).
    apply Z.eqb_eq in Hp. rewrite Ea, Eb, Hp. reflexivity.
Qed.

(** ** The witness simple-groth16 ships ([examples/fp_mul.w0.json]) is accepted *)

Definition a0 : Z := 0x2dd5a884e578c43e4aba495248611de2495d458d8a41528330dbf7df2f29082f.
Definition b0 : Z := 0x2b25c259209d3756f33228d54dfed5607943117fa1d9e49e5a33f15b077c3660.

Definition w0 : env := fun n => if String.eqb n "w_in" then Some (input a0 b0) else None.

Example fp_mul_accepts_w0 : eval w0 main VUnit = Some VUnit.
Proof. vm_compute. reflexivity. Qed.

(** and the theorem says why: its field elements multiply to the expected one. *)
Example fp_mul_w0_product : (from_mont a0 * from_mont b0) mod p = from_mont expected.
Proof. vm_compute. reflexivity. Qed.
