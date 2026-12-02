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

    The program is made of the blocks of [Simplicity/Layout.v] and [Arith/Blocks.v]
    ([main_blocks], by conversion), and the proof uses only their statements: the bit checks give
    a, b < 2^254, so a b < CRT_MAX ([mul_spec]'s precondition); [mul_spec] gives the reduced word,
    below 2p, and its field element; below 2p is what [assert_eq_const_spec] needs. *)

From Stdlib Require Import ZArith Bool List String Lia.
From Groth16 Require Import Simplicity.Value Simplicity.Jets Simplicity.Term Simplicity.Layout.
From Groth16 Require Import Arith.Constants Arith.Montgomery Arith.Blocks Generated.FpMul.
Import ListNotations.
Open Scope Z_scope.

(** The expected product in Montgomery form, the word of [k10]; [k12] is that word plus p. *)
Definition expected : Z := 0x0229747b29e4416505ccb29c373055ec9ad9278333dd9d8b6ca1ddc40784b131.

Definition input (a b : Z) : value := VPair (encode 8 a) (encode 8 b).

(** ** The program is the library's blocks *)

Definition product : term := Comp (mul_t (Take Iden) (Drop Iden)) (assert_eq_const_t Iden expected).
Definition body : term := Comp (pairs [top2_check [false]; top2_check [true]; product]) Unit.

Lemma main_blocks : main = Comp w_in body.
Proof. reflexivity. Qed.

(** ** The bounds [fp.py] assumes *)

(** A checked word's bound ([pairing.F_HI]). *)
Definition F_HI : Z := 2 ^ 254 - 1.

Lemma F_HI_crt : F_HI * F_HI < CRT_MAX.
Proof. vm_compute. reflexivity. Qed.

Lemma F_HI_red : red_hi (F_HI * F_HI) < 2 * p.
Proof. vm_compute. reflexivity. Qed.

Lemma expected_bounds : 0 <= expected < p.
Proof. split; vm_compute; congruence. Qed.

(** ** The product check *)

Lemma product_spec w a b : 0 <= a < 2 ^ 254 -> 0 <= b < 2 ^ 254 ->
  succeeds w product (input a b) <-> (fe a * fe b) mod p = fe expected.
Proof.
  intros Ha Hb. pose proof expected_bounds. pose proof F_HI_red.
  assert (Hta : ew w (Take Iden) (input a b) a) by (split; [lia | reflexivity]).
  assert (Htb : ew w (Drop Iden) (input a b) b) by (split; [lia | reflexivity]).
  destruct (mul_spec w _ _ _ a b F_HI F_HI Hta Htb ltac:(unfold F_HI; lia) ltac:(unfold F_HI; lia)
              F_HI_crt) as ([Hq0 Hq] & Hle & Hfe).
  unfold succeeds, product. cbn [eval]. rewrite Hq. cbn beta iota.
  change (eval w (assert_eq_const_t Iden expected) (encode 8 (reduce (a * b))) <> None)
    with (succeeds w (assert_eq_const_t Iden expected) (encode 8 (reduce (a * b)))).
  rewrite (assert_eq_const_spec w _ Iden (reduce (a * b))) by (split; [lia | reflexivity] || lia).
  rewrite <- Hfe, fe_eq, (Z.mod_small expected) by lia. reflexivity.
Qed.

(** ** Whatever the program accepts is a pair of words *)

Lemma body_input w v r : eval w body v = Some r ->
  exists a b, v = input a b /\ 0 <= a < 2 ^ 256 /\ 0 <= b < 2 ^ 256.
Proof.
  unfold body. intros H. apply eval_comp_some in H as (c & H & _). cbn [pairs] in H.
  apply eval_pair_some in H as (_ & d & _ & H & _).
  apply eval_pair_some in H as (_ & e & _ & H & _).
  unfold product in H. apply eval_comp_some in H as (f & H & _).
  (* the reduction's last jet ran, so did the ones below it, down to scalar_multiply(a, b) *)
  unfold mul_t, reduce_t, sc_mul_t, sc_add_t in H.
  destruct (jet2_inv _ ScalarMultiply _ _ _ _ I H) as (X & _ & [_ HX] & _).
  destruct (jet2_inv _ ScalarAdd _ _ _ _ I HX) as (Y & _ & [_ HY] & _).
  destruct (jet2_inv _ ScalarMultiply _ _ _ _ I HY) as (a & b & [Ha Ea] & [Hb Eb]).
  apply eval_take_some in Ea as (x & y & -> & Ea). cbn [eval] in Ea, Eb.
  injection Ea as ->. injection Eb as ->. exists a, b. auto.
Qed.

(** ** The theorem *)

Theorem fp_mul_correct (w : env) :
  eval w main VUnit = Some VUnit <->
  exists a b, w "w_in"%string = Some (input a b) /\
    0 <= a < 2 ^ 254 /\ 0 <= b < 2 ^ 254 /\
    (fe a * fe b) mod p = fe expected.
Proof.
  rewrite main_blocks. unfold w_in. cbn [eval].
  destruct (w "w_in"%string) as [v|] eqn:Ew.
  2: { split; [intros H; discriminate H | intros (? & ? & H & _); discriminate H]. }
  split.
  - intros H. destruct (body_input _ _ _ H) as (a & b & -> & Ha & Hb).
    unfold body in H. rewrite eval_checks in H. repeat rewrite Forall_cons_iff in H.
    destruct H as (H1 & H2 & H3 & _).
    rewrite (top2_check_succeeds w [false] (input a b) a eq_refl Ha) in H1.
    rewrite (top2_check_succeeds w [true] (input a b) b eq_refl Hb) in H2.
    rewrite product_spec in H3 by lia.
    exists a, b. repeat split; lia || assumption.
  - intros (a & b & Hv & Ha & Hb & Hp). injection Hv as ->.
    unfold body. rewrite eval_checks. repeat rewrite Forall_cons_iff.
    rewrite (top2_check_succeeds w [false] (input a b) a eq_refl ltac:(lia)).
    rewrite (top2_check_succeeds w [true] (input a b) b eq_refl ltac:(lia)).
    rewrite product_spec by lia. repeat split; lia || assumption || constructor.
Qed.

(** ** The witness simple-groth16 ships ([examples/fp_mul.w0.json]) is accepted *)

Definition a0 : Z := 0x2dd5a884e578c43e4aba495248611de2495d458d8a41528330dbf7df2f29082f.
Definition b0 : Z := 0x2b25c259209d3756f33228d54dfed5607943117fa1d9e49e5a33f15b077c3660.

Definition w0 : env := fun n => if String.eqb n "w_in" then Some (input a0 b0) else None.

Example fp_mul_accepts_w0 : eval w0 main VUnit = Some VUnit.
Proof. vm_compute. reflexivity. Qed.

(** and the theorem says why: its field elements multiply to the expected one. *)
Example fp_mul_w0_product : (fe a0 * fe b0) mod p = fe expected.
Proof. vm_compute. reflexivity. Qed.
