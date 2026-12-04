(** * BN254's integers from x (M6a)

    [bn254.py]: p = 36x^4 + 36x^3 + 24x^2 + 6x + 1 and r = 36x^4 + 36x^3 + 18x^2 + 6x + 1 for x = [BN_X], the trace
    t = 6x^2 + 1 with r = p + 1 - t ([p_of_x], [r_of_x], [r_trace]); [ATE_NAF] is a non-adjacent form of 6x + 2
    (digits -1, 0, 1, no two adjacent nonzero, top digit 1: [ate_naf_ok]), and [STEPS] ([pairing.loop_steps]) has 65
    doublings, 8 + 13 additions of +-Q and the two Frobenius additions ([steps_count]).  All by computation.
    That p and r are prime: [Math/Primes.v]. *)

From Stdlib Require Import ZArith List.
From Groth16 Require Import Arith.Constants Pairing.Relations.
Import ListNotations. Open Scope Z_scope.

Definition bn_p (x : Z) : Z := 36 * x ^ 4 + 36 * x ^ 3 + 24 * x ^ 2 + 6 * x + 1.
Definition bn_r (x : Z) : Z := 36 * x ^ 4 + 36 * x ^ 3 + 18 * x ^ 2 + 6 * x + 1.
Definition bn_t (x : Z) : Z := 6 * x ^ 2 + 1.

(** r, BN254's group order (the scalar field's modulus). *)
Definition BN_R : Z := 0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000001.

Lemma p_of_x : p = bn_p BN_X.
Proof. vm_compute. reflexivity. Qed.

Lemma r_of_x : BN_R = bn_r BN_X.
Proof. vm_compute. reflexivity. Qed.

Lemma r_trace x : bn_r x = bn_p x + 1 - bn_t x.
Proof. unfold bn_r, bn_p, bn_t. ring. Qed.

(** ** The NAF of 6x + 2 *)
Fixpoint naf_val (ds : list Z) : Z := match ds with [] => 0 | d :: ds' => d + 2 * naf_val ds' end.

Definition digit_ok (d : Z) : bool := (d =? -1) || (d =? 0) || (d =? 1).

Fixpoint nonadjacent (ds : list Z) : bool :=
  match ds with
  | d :: (e :: _) as ds' => ((d =? 0) || (e =? 0)) && nonadjacent ds'
  | _ => true
  end.

Lemma ate_naf_ok :
  naf_val ATE_NAF = 6 * BN_X + 2 /\ forallb digit_ok ATE_NAF = true /\ nonadjacent ATE_NAF = true /\
  last ATE_NAF 0 = 1.
Proof. vm_compute. repeat split. Qed.

Definition is_kind (k : kind) (k' : kind) : bool :=
  match k, k' with KD, KD | KAp, KAp | KAm, KAm | KF1, KF1 | KF2, KF2 => true | _, _ => false end.

Lemma steps_count :
  length (filter (is_kind KD) STEPS) = 65%nat /\ length (filter (is_kind KAp) STEPS) = 8%nat /\
  length (filter (is_kind KAm) STEPS) = 13%nat /\ length (filter (is_kind KF1) STEPS) = 1%nat /\
  length (filter (is_kind KF2) STEPS) = 1%nat /\ length STEPS = 88%nat.
Proof. vm_compute. repeat split. Qed.
