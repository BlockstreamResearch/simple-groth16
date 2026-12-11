(** * [T6]: a window factor of the addition steps (level 1)

    [pairing.py: t6_body].  The input is (b_0 .. b_3), (z, z^2, zeta, K): a table entry (b1, b2)
    as 4 words below p, b1 = b_0 + b_1 zeta and b2 = b_2 + b_3 zeta at z, and the run's z, z^2,
    zeta = z^6 - 9 and K (kappa at zeta).  [T6] returns (sigma + B2, sigma - B2) at z, where
    sigma(z) = z (K + B1^2 + z^2 B2 (B1 + z^2 B2)).

    [T6_spec]: on every input within its bounds, [T6] returns two words within the checker's bounds
    ([t6_hi]) whose field elements are [t6_spec] of the input's. *)

From Stdlib Require Import ZArith List Ring ZArithRing.
From Common Require Import Simplicity.Value Simplicity.Term Simplicity.Layout.
From BN254 Require Import Arith.Constants Arith.Blocks.
From BN254 Require Import Cert.Zp Cert.IR Cert.Decompile Pairing.Bounds Generated.Functions.
Import ListNotations.
Open Scope Z_scope.

Definition t6_ir : blk :=
  Eval vm_compute in match decompile T6 with Some x => x | None => BUnit end.

Lemma T6_ir : compile t6_ir = T6.
Proof. reflexivity. Qed.

(** The variables: b_0 .. b_3 are 0 to 3; z, z^2, zeta, K are 4 to 7. *)
Definition t6_in : aval := APair (ws (repeat (p - 1) 4) 0) (ws (repeat KB 4) 4).

Definition t6_out : aval :=
  Eval vm_compute in match acheck t6_ir t6_in with Some R => R | None => AUnit end.

Lemma t6_check : acheck t6_ir t6_in = Some t6_out.
Proof. vm_compute. reflexivity. Qed.

(** The bounds of the two results, the generator's [t6_hi]. *)
Definition t6_hi : list Z := Eval vm_compute in his t6_out.

(** ** The spec, in F_p *)

Definition t6_spec (v : nat -> Z) : list Z :=
  let z := v 4%nat in let z2 := v 5%nat in let zeta := v 6%nat in let K := v 7%nat in
  let B1 := v 0%nat + v 1%nat * zeta in
  let B2 := v 2%nat + v 3%nat * zeta in
  let sigma := z * (K + B1 * B1 + z2 * B2 * (B1 + z2 * B2)) in
  [sigma + B2; sigma - B2].

Definition t6_res : aval := ws t6_hi 0.

Section Spec.
  Add Ring Zp : Zp_ring (setoid eqp_equiv Zp_ext, morphism Zp_morph, constants [Zcst]).

  Lemma t6_next rho : weaken_ok rho (fun i => nth i (t6_spec rho) 0) t6_out t6_res.
  Proof.
    unfold t6_out, t6_res, t6_hi, ws.
    cbv [balanced bal_fuel combine seq map length firstn skipn Nat.div2 fst snd Nat.add weaken_ok his app].
    repeat match goal with |- _ /\ _ => split end.
    all: match goal with
         | |- _ <= _ => vm_compute; congruence
         | |- eqp _ _ => cbn [pden nth t6_spec]; ring
         end.
  Qed.
End Spec.

Theorem T6_spec w rho v :
  matches rho v t6_in ->
  exists r, eval w T6 v = Some r /\ matches (fun i => nth i (t6_spec rho) 0) r t6_res.
Proof.
  intros Hm. destruct (cert_sound rho w t6_ir T6 _ _ v T6_ir t6_check Hm) as [r [Hr HR]].
  exists r. split; [exact Hr|]. exact (matches_weaken _ _ _ _ _ HR (t6_next rho)).
Qed.
