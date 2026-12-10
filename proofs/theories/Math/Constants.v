(** * The pairing's F_p and F_p2 constants as field elements (M6a)

    [pairing.THREE_HALVES] is [Cert/Zp.v]'s [half3], 3/2 in F_p ([half3_F]).  [pairing.KAPPA]
    ([Relations.KAPPA]) is 1/(3 xi) in F_p2 ([kappa_F]).  The cube root of unity of [pairing.DERIVED]
    ([Main/Final.v]'s [OMEGA]) is xi^((p^2-1)/3) ([R3_omega], [omega_frob]), a nontrivial cube root of 1
    in F_p ([omega_cube], [omega_neq1]).  The Frobenius constants [FROB_W]: the Frobenius box. *)

From Stdlib Require Import ZArith Lia.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq ssralg poly qpoly qfpoly zmodp fintype.
From Groth16 Require Import Arith.Constants Pairing.Relations Math.Fields Math.Curves.
From Groth16 Require Cert.Zp Main.Final.
Set Implicit Arguments. Unset Strict Implicit. Unset Printing Implicit Defensive.
Import GRing.Theory PNI.
Local Open Scope ring_scope.
Local Notation F := 'F_pn.
Local Notation OMEGA := Main.Final.OMEGA.

(** ** 3/2: [pairing.THREE_HALVES] is [Cert/Zp.v]'s [half3] *)
Lemma half3_val : Cert.Zp.half3 = 10944121435919637611123202872628637544348155578648911831344518947322613104293%Z.
Proof. reflexivity. Qed.

Lemma two_neq0 : (2%:R : F) != 0.
Proof.
  apply/eqP => H.
  have := @phi_inj 2%Z 0%Z ltac:(unfold p; lia) ltac:(unfold p; lia).
  rewrite (@phi_nat 2%Z ltac:(lia)) phi0 H. by move=> /(_ erefl).
Qed.

Lemma half3_F : phi Cert.Zp.half3 = 3%:R / 2%:R.
Proof.
  have H : phi (2 * Cert.Zp.half3)%Z = phi 3%Z by apply/phi_eqp; exact: Cert.Zp.half3_spec.
  rewrite phiM (@phi_nat 2%Z ltac:(lia)) (@phi_nat 3%Z ltac:(lia)) in H.
  rewrite -H mulrC mulKf //. exact: two_neq0.
Qed.

(** ** kappa = 1 / (3 xi) ([pairing.KAPPA], [Relations.KAPPA]) *)
Lemma kappa_mul : f2mul KAPPA (f2mul (3, 0)%Z XI) = (1, 0)%Z.
Proof. vm_compute. reflexivity. Qed.

Lemma three2_neq0 : (3%:R : F2) != 0.
Proof.
  apply/eqP => H.
  have Hr3 : reduced2 (3, 0)%Z by rewrite /reduced2 /=; unfold p; lia.
  have Hr0 : reduced2 (0, 0)%Z by rewrite /reduced2 /=; unfold p; lia.
  have := psi2_inj Hr3 Hr0. rewrite psi2_3 psi2_zero H. by move=> /(_ erefl).
Qed.

Lemma kappa_F : psi2 KAPPA = (3%:R * xi2)^-1.
Proof.
  have H : psi2 (f2mul KAPPA (f2mul (3, 0)%Z XI)) = 1 by rewrite kappa_mul psi2_one.
  rewrite psi2_mul psi2_mul psi2_3 -/xi2 in H.
  have Hn : (3%:R : F2) * xi2 != 0 by rewrite mulf_neq0 ?three2_neq0 ?xi2_neq0.
  apply: (mulIf Hn). by rewrite H mulVf.
Qed.

(** ** The cube root of unity in [pairing.DERIVED] ('X2': X_B times [bn254.FROB2[2]] = xi^((p^2 - 1)/3), in
    F_p): [Main/Final.v]'s [OMEGA]. *)
Lemma R3_omega : R3 = (OMEGA, 0)%Z.
Proof. vm_compute. reflexivity. Qed.

Lemma omega_frob : psi2 (OMEGA, 0)%Z = xi2 ^+ Pos.to_nat E3.
Proof. by rewrite -R3_omega -R3_eq psi2_pow. Qed.

Lemma omega_cube : phi OMEGA ^+ 3 = 1.
Proof.
  have E : (OMEGA * (OMEGA * OMEGA) mod p)%Z = 1%Z by vm_compute.
  by rewrite exprS expr2 -!phiM -phi_mod E phi1.
Qed.

Lemma omega_neq1 : phi OMEGA != 1.
Proof.
  (* [apply/eqP] would compute [phi OMEGA == 1]. *)
  apply: (contraTneq _ isT) => H.
  have H1 : (0 <= OMEGA < p)%Z by unfold OMEGA, p; lia.
  have H2 : (0 <= 1 < p)%Z by unfold p; lia.
  have := @phi_inj OMEGA 1%Z H1 H2. rewrite phi1 => /(_ H). by unfold OMEGA.
Qed.
