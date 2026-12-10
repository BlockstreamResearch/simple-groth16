(** * [ring] modulo p (G0, frozen)

    Copied from groth16-bn254/theories/Cert/Zp.v (commit a0290b7).  Changed: p is BLS12-381's, from
    [Base.Params] (BN254: [Arith.Constants]); [p_nz] from [p_pos].

    Equality in F_p as a relation on Z, [eqp x y := x mod p = y mod p], with [ring] for it.  The
    coefficients are integers compared modulo p, so a Montgomery constant's field element (a large
    integer) and the spec's small one (-2, or -3/2 as an integer) are equal when they agree mod p.
    It compares the checker's field expressions ([Cert/IR.v]) with the specs.

    [ring] picks a ring by its carrier, so a ring on Z modulo p would hide the usual one.  It is
    therefore declared inside a section, where it is needed, and is gone after the section:

      Section S.
        Add Ring Zp : Zp_ring (setoid eqp_equiv Zp_ext, morphism Zp_morph, constants [Zcst]).
        ...
      End S. *)

From Stdlib Require Import ZArith Setoid Morphisms Ring Ring_theory ZArithRing Lia.
From BLS12381 Require Import Base.Params.
Open Scope Z_scope.

Definition eqp (x y : Z) : Prop := x mod p = y mod p.

Lemma p_nz : p <> 0.
Proof. pose proof p_pos. lia. Qed.

#[global] Instance eqp_equiv : Equivalence eqp.
Proof. unfold eqp. split; [intros x | intros x y | intros x y z]; congruence. Qed.

#[global] Instance eqp_add : Proper (eqp ==> eqp ==> eqp) Z.add.
Proof.
  intros a b H c d H'. unfold eqp in *. pose proof p_nz.
  rewrite Z.add_mod, H, H', <- Z.add_mod by lia. reflexivity.
Qed.

#[global] Instance eqp_mul : Proper (eqp ==> eqp ==> eqp) Z.mul.
Proof.
  intros a b H c d H'. unfold eqp in *. pose proof p_nz.
  rewrite Z.mul_mod, H, H', <- Z.mul_mod by lia. reflexivity.
Qed.

#[global] Instance eqp_sub : Proper (eqp ==> eqp ==> eqp) Z.sub.
Proof.
  intros a b H c d H'. unfold eqp in *. pose proof p_nz.
  rewrite Zminus_mod, H, H', <- Zminus_mod. reflexivity.
Qed.

#[global] Instance eqp_opp : Proper (eqp ==> eqp) Z.opp.
Proof.
  intros a b H. rewrite <- (Z.sub_0_l a), <- (Z.sub_0_l b). apply eqp_sub; [reflexivity | exact H].
Qed.

Lemma Zp_ring : ring_theory 0 1 Z.add Z.mul Z.sub Z.opp eqp.
Proof. constructor; intros; unfold eqp; f_equal; ring. Qed.

Lemma Zp_ext : ring_eq_ext Z.add Z.mul Z.opp eqp.
Proof. constructor; [exact eqp_add | exact eqp_mul | exact eqp_opp]. Qed.

Lemma Zp_morph :
  ring_morph 0 1 Z.add Z.mul Z.sub Z.opp eqp 0 1 Z.add Z.mul Z.sub Z.opp
             (fun x y => Z.eqb (x mod p) (y mod p)) (fun x => x).
Proof. constructor; intros; try reflexivity. apply Z.eqb_eq. assumption. Qed.

(** -3/2 and 3/2 in F_p, as integers. *)
Definition half3 : Z := Eval vm_compute in (3 * ((p + 1) / 2)) mod p.

Lemma half3_spec : eqp (2 * half3) 3.
Proof. vm_compute. reflexivity. Qed.

Section Test.
  Add Ring Zp : Zp_ring (setoid eqp_equiv Zp_ext, morphism Zp_morph, constants [Zcst]).

  Example eqp_test (x : Z) : eqp ((p - 2) * x + 3 * x) x.
  Proof. unfold p. ring. Qed.
End Test.
