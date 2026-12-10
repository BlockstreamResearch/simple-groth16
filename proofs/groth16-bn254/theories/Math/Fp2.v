(** * curve.py's F_p2 helpers are F_p2 arithmetic (M6a)

    [curve.py]'s [add2], [mul2], [sqr2], [norm2] act on pairs (a0, a1) = a0 + a1 u of F_p words.  Component by
    component they are [fp.py]'s blocks, whose specs ([Arith/Blocks.v]) give the field elements of the results:
    [add2] two [Fp.add]s; [mul2] = ([reduce_dot] of (a0, b0), (a1, neg b1); of (a0, b1), (a1, b0)); [sqr2] =
    ([reduce_dot] of (a0, a0), (a1, neg a1); of (double a0, a1)); [norm2] two [Fp.normalize]s, which multiply by
    [to_mont 1] = p_s mod p ([normalize_spec]: the field element is kept, [fe_one]).  [add2] .. [norm2] here are
    those field elements as functions of the operands' ([mul2_leaves0] .. [sqr2_leaves1]: the sums that
    [reduce_dot_spec] gives).  Then: [mul2] and [sqr2] are [Relations]' [f2mul] ([mul2_f2mul], [sqr2_f2mul]), and
    in MathComp's F_p2 ([Math/Fields.v], by [psi2]) the four are +, *, squaring and the identity ([psi2_add2],
    [psi2_mul2], [psi2_sqr2], [psi2_norm2]). *)

From Stdlib Require Import ZArith Lia List.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq ssralg poly qpoly qfpoly zmodp.
From Common Require Import Simplicity.Value Simplicity.Jets Simplicity.Term.
From BN254 Require Import Arith.Constants Arith.Montgomery Arith.Blocks Pairing.Relations.
From BN254 Require Import Math.Fields.
Set Implicit Arguments. Unset Strict Implicit. Unset Printing Implicit Defensive.
Import ListNotations.

(** ** curve.py's helpers on field values: what fp.py's blocks give, component by component *)
Section Values.
Local Open Scope Z_scope.

(** [add2]: two [Fp.add]s ([add_spec]). *)
Definition add2 (a b : fp2) : fp2 := ((fst a + fst b) mod p, (snd a + snd b) mod p).
(** [mul2]: [reduce_dot] of (a0, b0), (a1, neg b1), and of (a0, b1), (a1, b0) ([reduce_dot_spec], [neg_spec]). *)
Definition mul2 (a b : fp2) : fp2 :=
  ((fst a * fst b + snd a * ((- snd b) mod p)) mod p, (fst a * snd b + snd a * fst b) mod p).
(** [sqr2]: [reduce_dot] of (a0, a0), (a1, neg a1), and of (double a0, a1). *)
Definition sqr2 (a : fp2) : fp2 :=
  ((fst a * fst a + snd a * ((- snd a) mod p)) mod p, (((fst a + fst a) mod p) * snd a) mod p).
(** [norm2]: two [Fp.normalize]s, times the constant 1 ([normalize_spec]). *)
Definition norm2 (a : fp2) : fp2 := ((fst a * 1) mod p, (snd a * 1) mod p).

Lemma p_pos' : 0 < p. Proof. pose proof p_bounds. lia. Qed.
Lemma p_neq0 : p <> 0. Proof. pose proof p_bounds. lia. Qed.

Lemma mul2_f2mul a b : mul2 a b = f2mul a b.
Proof.
  have Hp := p_neq0. unfold mul2, f2mul. f_equal.
  rewrite -Z.add_mod_idemp_r // Z.mul_mod_idemp_r // Z.add_mod_idemp_r //. f_equal. ring.
Qed.

Lemma sqr2_f2mul a : sqr2 a = f2mul a a.
Proof.
  have Hp := p_neq0. unfold sqr2, f2mul. f_equal.
  - rewrite -Z.add_mod_idemp_r // Z.mul_mod_idemp_r // Z.add_mod_idemp_r //. f_equal. ring.
  - rewrite Z.mul_mod_idemp_l //. f_equal. ring.
Qed.

Lemma norm2_mod a : norm2 a = (fst a mod p, snd a mod p).
Proof. unfold norm2. by rewrite !Z.mul_1_r. Qed.

(** [Fp.normalize] multiplies by [to_mont 1] = p_s mod p, whose field element is 1. *)
Lemma fe_one : fe (p_s mod p) = 1.
Proof. have Hp := p_neq0. unfold fe. rewrite Z.mul_mod_idemp_l; [exact Hp | exact R_inv_spec]. Qed.

Theorem normalize_spec w v a A ha :
  ew w a v A -> A <= ha -> ha * (p_s mod p) < CRT_MAX ->
  ew w (mul_const_t a (p_s mod p)) v (reduce (A * (p_s mod p))) /\
  reduce (A * (p_s mod p)) <= red_hi (ha * (p_s mod p)) /\
  fe (reduce (A * (p_s mod p))) = fe A.
Proof.
  intros HA Ha Hm. have Hp := p_pos'. pose proof (Z.mod_pos_bound p_s p Hp).
  destruct (mul_const_spec w v a A ha (p_s mod p) HA Ha ltac:(lia) Hm) as (H1 & H2 & H3).
  split; [exact H1|]. split; [exact H2|]. rewrite H3 fe_one Z.mul_1_r. unfold fe. apply Z.mod_mod. lia.
Qed.

(** The leaves of [mul2] and [sqr2] as [reduce_dot_spec] sums them: N is the word of [neg], D of [double]. *)
Lemma mul2_leaves0 A0 A1 B0 B1 N : fe N = (- fe B1) mod p ->
  zsum (map leaf_fe [(A0, Some B0); (A1, Some N)]) mod p = fst (mul2 (fe A0, fe A1) (fe B0, fe B1)).
Proof. intros HN. cbn [zsum map fold_right leaf_fe fst snd mul2]. by rewrite HN Z.add_0_r. Qed.

Lemma mul2_leaves1 A0 A1 B0 B1 :
  zsum (map leaf_fe [(A0, Some B1); (A1, Some B0)]) mod p = snd (mul2 (fe A0, fe A1) (fe B0, fe B1)).
Proof. cbn [zsum map fold_right leaf_fe fst snd mul2]. by rewrite Z.add_0_r. Qed.

Lemma sqr2_leaves0 A0 A1 N : fe N = (- fe A1) mod p ->
  zsum (map leaf_fe [(A0, None); (A1, Some N)]) mod p = fst (sqr2 (fe A0, fe A1)).
Proof. intros HN. cbn [zsum map fold_right leaf_fe fst snd sqr2]. by rewrite HN Z.add_0_r. Qed.

Lemma sqr2_leaves1 A0 A1 D : fe D = (fe A0 + fe A0) mod p ->
  zsum (map leaf_fe [(D, Some A1)]) mod p = snd (sqr2 (fe A0, fe A1)).
Proof. intros HD. cbn [zsum map fold_right leaf_fe fst snd sqr2]. by rewrite HD Z.add_0_r. Qed.

End Values.

(** ** They are F_p2's operations ([psi2]: Z pairs into MathComp's F_p2) *)
Import GRing.Theory.
Local Open Scope ring_scope.

Lemma psi2_add2 a b : psi2 (add2 a b) = psi2 a + psi2 b.
Proof.
  rewrite /psi2 -in_qpolyD. congr (in_qpoly h2 _).
  rewrite /add2 /= !phi_mod !phiD !polyCD mulrDl. exact: addrACA.
Qed.

Lemma psi2_mul2 a b : psi2 (mul2 a b) = psi2 a * psi2 b.
Proof. by rewrite mul2_f2mul psi2_mul. Qed.

Lemma psi2_sqr2 a : psi2 (sqr2 a) = psi2 a ^+ 2.
Proof. by rewrite sqr2_f2mul psi2_mul expr2. Qed.

Lemma psi2_norm2 a : psi2 (norm2 a) = psi2 a.
Proof. by rewrite norm2_mod /psi2 /= !phi_mod. Qed.
