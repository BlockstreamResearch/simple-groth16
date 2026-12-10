(** * Level 1: the CRT-Montgomery reduction is exact

    A product S = A B of two words is known to the program only by its residues: S mod p_s
    ([fe_multiply]) and S mod n_s ([scalar_multiply]).  Four more jets reduce it:

    <<
      m = (S mod p_s) C1 mod p_s                         fe_multiply
      Q = ((S mod n_s + m p mod n_s) mod n_s) C3 mod n_s  scalar_multiply, scalar_add, scalar_multiply
    >>

    [reduce] is exactly what the jets compute.  The theorem: for S below [CRT_MAX],
    Q p_s = S + m p, so Q is the exact quotient (S + m p) / p_s, and Q = S R^-1 (mod p).  This
    is the step simple-groth16's generator relies on at every multiplication, with its bound
    [CRT_MAX] ([groth/core/fp.py]); here it is proven instead of assumed. *)

From Stdlib Require Import ZArith Lia.
From Common Require Import Simplicity.Jets.
From BN254 Require Import Arith.Constants.
Open Scope Z_scope.

Definition reduce (S : Z) : Z :=
  let m := ((S mod p_s) * C1) mod p_s in
  (((S mod n_s + (m * p) mod n_s) mod n_s) * C3) mod n_s.

Section Reduce.
  Variable S : Z.
  Hypothesis HS : 0 <= S < CRT_MAX.

  Let m := ((S mod p_s) * C1) mod p_s.

  Let ps_pos : 0 < p_s.
  Proof. apply p_s_bounds. Qed.

  Let m_bounds : 0 <= m < p_s.
  Proof. apply Z.mod_pos_bound, ps_pos. Qed.

  (** S + m p is a multiple of p_s ... *)
  Let divisible : exists K, S + m * p = K * p_s.
  Proof.
    pose proof ps_pos.
    pose proof (Z.div_mod S p_s ltac:(lia)) as E1.
    pose proof (Z.div_mod ((S mod p_s) * C1) p_s ltac:(lia)) as E2.
    pose proof (Z.div_mod (p * C1) p_s ltac:(lia)) as E3.
    rewrite C1_spec in E3.
    change (((S mod p_s) * C1) mod p_s) with m in E2.
    set (s0 := S mod p_s) in *. set (q1 := S / p_s) in *.
    set (q2 := s0 * C1 / p_s) in *. set (q3 := p * C1 / p_s) in *.
    exists (q1 + s0 * q3 + s0 - q2 * p).
    assert (E2p : s0 * C1 * p = (p_s * q2 + m) * p) by (rewrite E2; reflexivity).
    assert (E3s : s0 * (p * C1) = s0 * (p_s * q3 + (p_s - 1))) by (rewrite E3; reflexivity).
    nia.
  Qed.

  (** ... below n_s p_s ... *)
  Let sum_bounds : 0 <= S + m * p < n_s * p_s.
  Proof.
    pose proof p_bounds. pose proof m_bounds. pose proof ps_pos. unfold CRT_MAX in HS.
    assert (m * p <= (p_s - 1) * p) by (apply Z.mul_le_mono_nonneg_r; lia).
    assert (0 <= m * p) by (apply Z.mul_nonneg_nonneg; lia).
    nia.
  Qed.

  (** ... so its quotient K is below n_s, and the scalar jets compute it exactly. *)
  Theorem reduce_exact : reduce S * p_s = S + m * p.
  Proof.
    destruct divisible as [K HK].
    pose proof ps_pos. pose proof n_s_bounds as Hn. pose proof sum_bounds as Hb.
    assert (HKb : 0 <= K < n_s) by nia.
    assert (Hred : reduce S = K).
    { unfold reduce. cbv zeta. change (((S mod p_s) * C1) mod p_s) with m.
      rewrite <- Z.add_mod by lia. rewrite HK.
      rewrite Z.mul_mod_idemp_l by lia.
      rewrite <- Z.mul_assoc, <- Z.mul_mod_idemp_r by lia.
      rewrite C3_spec, Z.mul_1_r. apply Z.mod_small. lia. }
    rewrite Hred. lia.
  Qed.

  Theorem reduce_bound : 0 <= reduce S /\ reduce S * p_s <= S + (p_s - 1) * p.
  Proof.
    pose proof p_bounds. pose proof m_bounds. pose proof ps_pos. pose proof reduce_exact as E.
    assert (m * p <= (p_s - 1) * p) by (apply Z.mul_le_mono_nonneg_r; lia).
    split; [|lia].
    assert (0 <= reduce S * p_s) by nia. nia.
  Qed.

  (** In F_p: Q = S R^-1. *)
  Theorem reduce_mod_p : reduce S mod p = (S * R_inv) mod p.
  Proof.
    pose proof p_bounds.
    rewrite <- (Z.mul_1_r (reduce S)), <- R_inv_spec.
    rewrite Z.mul_mod_idemp_r, Z.mul_assoc, reduce_exact by lia.
    replace ((S + m * p) * R_inv) with (S * R_inv + (m * R_inv) * p) by ring.
    apply Z.mod_add. lia.
  Qed.
End Reduce.
