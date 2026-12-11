(** * [STEP_A]: an addition step of the loop, with a committed value (level 1)

    [pairing.py: step_body('A', True)] (the 'F' steps that commit use it too).  The input is
    ((((N, D, se, x, y), so), (run, run_commit)), (lambda, a)), ((xQ, yQ, gN, gD), d): as for
    [STEP_D] (see [StepD.v]), with the point Q added at z and the window factors gN, gD (within
    [KB]).  [STEP_A] checks a below 2^254 and returns the next state: N and D times gN, gD and the
    lines through T and Q, the slope's relation lambda (xQ - x) = yQ - y added to se, the sum
    x, y of T and Q, and so and N, D from a(z) as in [STEP_D].

    [STEP_A_spec]: on every input within the loop's bounds, if [STEP_A] succeeds, a's words are
    below 2^254, and it returns the next state within the loop's bounds, whose field elements are
    [stepa_spec] of the input's. *)

From Stdlib Require Import ZArith List Ring ZArithRing.
From Common Require Import Simplicity.Value Simplicity.Term Simplicity.Layout.
From BN254 Require Import Arith.Constants Arith.Blocks.
From BN254 Require Import Cert.Zp Cert.IR Cert.Decompile Pairing.Bounds Generated.Functions.
From BN254 Require Import Functions.StepD.
Import ListNotations.
Open Scope Z_scope.

Definition stepa_ir : blk :=
  Eval vm_compute in match decompile STEP_A with Some x => x | None => BUnit end.

Lemma STEP_A_ir : compile stepa_ir = STEP_A.
Proof. reflexivity. Qed.

(** xQ, yQ, gN, gD are 29 to 32, d 33 to 36. *)
Definition stepa_in : aval :=
  APair (APair (APair step_state step_run) (step_leaf (2 ^ 256 - 1)))
        (APair (ws (repeat KB 4) 29) (ws (repeat (p - 1) 4) 33)).

Definition stepa_tight : aval :=
  APair (APair (APair step_state step_run) (step_leaf F_HI))
        (APair (ws (repeat KB 4) 29) (ws (repeat (p - 1) 4) 33)).

Lemma stepa_tighten : fold_right tighten stepa_in (guards stepa_ir) = stepa_tight.
Proof. vm_compute. reflexivity. Qed.

Definition stepa_out : aval :=
  Eval vm_compute in match acheck stepa_ir stepa_tight with Some R => R | None => AUnit end.

Lemma stepa_check : acheck stepa_ir (fold_right tighten stepa_in (guards stepa_ir)) = Some stepa_out.
Proof. rewrite stepa_tighten. vm_compute. reflexivity. Qed.

Definition stepa_spec (v : nat -> Z) : list Z :=
  let N := v 0%nat in let D := v 1%nat in let se := v 2%nat in let x := v 3%nat in let y := v 4%nat in
  let so := v 5%nat in
  let z3 := v 6%nat in let zeta := v 7%nat in let z3zeta := v 8%nat in let nxpz := v 9%nat in
  let yp := v 10%nat in let xcz := v 11%nat in let xczz := v 12%nat in let yc := v 13%nat in
  let r2 := v 14%nat in let z := v 15%nat in
  let lam := v 21%nat + v 22%nat * zeta in
  let az := v 23%nat + v 24%nat * v 16%nat + v 25%nat * v 17%nat + v 26%nat * v 18%nat
            + v 27%nat * v 19%nat + v 28%nat * v 20%nat in
  let xq := v 29%nat in let yq := v 30%nat in let gn := v 31%nat in let gd := v 32%nat in
  let m := lam * x - y in
  let oB := nxpz * lam + z3 * m in
  let od := xcz * v 33%nat + xczz * v 34%nat + z3 * v 35%nat + z3zeta * v 36%nat in
  let x' := lam * lam - x - xq in
  let N' := N * gn * ((yp - oB) * (yc - od)) in
  let D' := D * gd * ((yp + oB) * (yc + od)) in
  [az + z; az - z;
   se * r2 + (lam * (xq - x) - yq + y);  (* the slope's relation: lambda (xQ - x) = yQ - y *)
   x';                                   (* x' = lambda^2 - x - xQ *)
   m - lam * x';
   so * r2 + N' * (az - z) - D' * (az + z)].

Section Spec.
  Add Ring Zp : Zp_ring (setoid eqp_equiv Zp_ext, morphism Zp_morph, constants [Zcst]).

  Lemma stepa_next rho : weaken_ok rho (fun i => nth i (stepa_spec rho) 0) stepa_out step_state.
  Proof.
    unfold stepa_out, step_state, ws.
    cbv [balanced bal_fuel combine seq map length firstn skipn Nat.div2 fst snd Nat.add weaken_ok].
    repeat match goal with |- _ /\ _ => split end.
    all: match goal with
         | |- _ <= _ => vm_compute; congruence
         | |- eqp _ _ => cbn [pden nth stepa_spec]; ring
         end.
  Qed.
End Spec.

Theorem STEP_A_spec w rho v r :
  matches rho v stepa_in -> eval w STEP_A v = Some r ->
  matches rho v stepa_tight /\ matches (fun i => nth i (stepa_spec rho) 0) r step_state.
Proof.
  intros Hm He.
  destruct (cert_guarded rho w stepa_ir STEP_A _ _ v r STEP_A_ir stepa_check Hm He) as [Ht HR].
  rewrite stepa_tighten in Ht. split; [exact Ht|]. exact (matches_weaken _ _ _ _ _ HR (stepa_next rho)).
Qed.
