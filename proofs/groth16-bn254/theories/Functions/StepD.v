(** * [STEP_D_] and [STEP_D]: the doubling steps of the loop (level 1)

    [pairing.py: step_body('D', False)] and [step_body('D', True)].  [STEP_D_] commits nothing;
    [STEP_D] also reads a committed F_p6 element a, see the end of this file.

    [STEP_D_]: [pairing.py: step_body('D', False)].  The input is (((N, D, se, x, y), run), lambda), d: the
    loop state, the 9 run values ([RUN_ANY], within [KB]), the step's slope hint lambda (two
    words, any), and the step's 4 line constants of delta (below p).  [STEP_D_] returns the next
    (N, D, se, x, y).

    [STEP_D__spec]: on every input within the loop's bounds, [STEP_D_] returns the next state,
    again within the loop's bounds (the loop's invariant), whose field elements are [stepd_spec]
    of the input's: the doubling step of [pairing.relations] at z (N and D times the lines at -z
    and z, the slope's relation added to se, and the doubled point x, y). *)

From Stdlib Require Import ZArith List Lia Ring ZArithRing.
From Common Require Import Simplicity.Value Simplicity.Term Simplicity.Layout.
From BN254 Require Import Arith.Constants Arith.Blocks.
From BN254 Require Import Cert.Zp Cert.IR Cert.Decompile Pairing.Bounds Generated.Functions.
Import ListNotations.
Open Scope Z_scope.

Definition stepd_ir : blk :=
  Eval vm_compute in match decompile STEP_D_ with Some x => x | None => BUnit end.

Lemma STEP_D__ir : compile stepd_ir = STEP_D_.
Proof. reflexivity. Qed.

(** The variables: N, D, se, x, y are 0 to 4; the run values ([RUN_ANY]: z^3, zeta = z^6 - 9,
    z^3 zeta, -xP z, yP, xC z, xC z zeta, yC, r^2) 5 to 13; lambda 14, 15; d 16 to 19. *)
Definition stepd_in : aval :=
  APair (APair (APair (ws [bN; bD; bse; bx; by_] 0) (ws (repeat KB 9) 5))
               (ws [2 ^ 256 - 1; 2 ^ 256 - 1] 14))
        (ws (repeat (p - 1) 4) 16).

Definition stepd_out : aval :=
  Eval vm_compute in match acheck stepd_ir stepd_in with Some R => R | None => AUnit end.

Lemma stepd_check : acheck stepd_ir stepd_in = Some stepd_out.
Proof. vm_compute. reflexivity. Qed.

(** ** The spec, in F_p

    lambda = l0 + l1 zeta (an F_p2 element at z); the line of B is yP + oB at z and yP - oB at -z,
    with oB = -xP z lambda + z^3 (lambda x - y); delta's line is yC + od and yC - od, with
    od = xC z (d0 + d1 zeta) + z^3 (d2 + d3 zeta). *)

Definition stepd_spec (v : nat -> Z) : list Z :=
  let N := v 0%nat in let D := v 1%nat in let se := v 2%nat in let x := v 3%nat in let y := v 4%nat in
  let z3 := v 5%nat in let zeta := v 6%nat in let z3zeta := v 7%nat in let nxpz := v 8%nat in
  let yp := v 9%nat in let xcz := v 10%nat in let xczz := v 11%nat in let yc := v 12%nat in
  let r2 := v 13%nat in
  let lam := v 14%nat + v 15%nat * zeta in
  let m := lam * x - y in
  let oB := nxpz * lam + z3 * m in
  let od := xcz * v 16%nat + xczz * v 17%nat + z3 * v 18%nat + z3zeta * v 19%nat in
  let x' := lam * lam - 2 * x in
  [N * N * ((yp - oB) * (yc - od));      (* N' = N^2 l(-z) *)
   D * D * ((yp + oB) * (yc + od));      (* D' = D^2 l(z) *)
   se * r2 + lam * y - half3 * (x * x); (* se' = se r^2 + (lambda y - 3/2 x^2) *)
   x';                                   (* x' = lambda^2 - 2x *)
   m - lam * x'].                        (* y' = lambda (x - x') - y *)

(** The loop's state: five words within the loop's bounds, the variables 0 to 4. *)
Definition stepd_state : aval := ws [bN; bD; bse; bx; by_] 0.

Section Spec.
  Add Ring Zp : Zp_ring (setoid eqp_equiv Zp_ext, morphism Zp_morph, constants [Zcst]).

  (** The checker's result is the next state: within the bounds, and the spec in F_p. *)
  Lemma stepd_next rho : weaken_ok rho (fun i => nth i (stepd_spec rho) 0) stepd_out stepd_state.
  Proof.
    unfold stepd_out, stepd_state, ws.
    cbv [balanced bal_fuel combine seq map length firstn skipn Nat.div2 fst snd Nat.add weaken_ok].
    repeat match goal with |- _ /\ _ => split end.
    all: match goal with
         | |- _ <= _ => vm_compute; congruence
         | |- eqp _ _ => cbn [pden nth stepd_spec]; unfold half3; ring
         end.
  Qed.
End Spec.

Theorem STEP_D__spec w rho v :
  matches rho v stepd_in ->
  exists r, eval w STEP_D_ v = Some r /\ matches (fun i => nth i (stepd_spec rho) 0) r stepd_state.
Proof.
  intros Hm. destruct (cert_sound rho w stepd_ir STEP_D_ _ _ v STEP_D__ir stepd_check Hm) as [r [Hr HR]].
  exists r. split; [exact Hr|]. exact (matches_weaken _ _ _ _ _ HR (stepd_next rho)).
Qed.

(** ** [STEP_D]: a doubling step with a committed value

    [pairing.py: step_body('D', True)].  The input is ((((N, D, se, x, y), so), (run, run_commit)),
    (lambda, a)), d: the committed loop state, the run values ([RUN_ANY], then [RUN_COMMIT]: z,
    z^2, z^4 .. z^10), the slope hint lambda and the committed a (6 words, any; [STEP_D] checks
    them below 2^254, by [TOP2]), and delta's 4 line constants.  It returns the next state:
    N and D times the lines as in [STEP_D_] are folded into so, N (a(z) - z) - D (a(z) + z), with
    a(z) = a_0 + a_1 z^2 + ... + a_5 z^10, and N, D become a(z) + z, a(z) - z.

    [STEP_D_spec]: on every input within the loop's bounds, if [STEP_D] succeeds, a's words are
    below 2^254, and it returns the next state within the loop's bounds, whose field elements are
    [stepdc_spec] of the input's. *)

Definition stepdc_ir : blk :=
  Eval vm_compute in match decompile STEP_D with Some x => x | None => BUnit end.

Lemma STEP_D_ir : compile stepdc_ir = STEP_D.
Proof. reflexivity. Qed.

(** The committed loop state ((N, D, se, x, y), so): the variables 0 to 5. *)
Definition step_state : aval := APair (ws [bN; bD; bse; bx; by_] 0) (ws [bso] 5).

(** The run values: [RUN_ANY] (as in [stepd_in]) 6 to 14, then z, z^2, z^4 .. z^10, 15 to 20. *)
Definition step_run : aval := APair (ws (repeat KB 9) 6) (ws (repeat KB 6) 15).

(** The leaf: lambda (21, 22), any words, and a (23 to 28) within h. *)
Definition step_leaf (h : Z) : aval :=
  APair (ws [2 ^ 256 - 1; 2 ^ 256 - 1] 21) (APair (ws (repeat h 4) 23) (ws (repeat h 2) 27)).

(** d: 29 to 32.  [stepdc_tight] has a below 2^254, as [STEP_D]'s checks give. *)
Definition stepdc_in : aval :=
  APair (APair (APair step_state step_run) (step_leaf (2 ^ 256 - 1))) (ws (repeat (p - 1) 4) 29).

Definition stepdc_tight : aval :=
  APair (APair (APair step_state step_run) (step_leaf F_HI)) (ws (repeat (p - 1) 4) 29).

Lemma stepdc_tighten : fold_right tighten stepdc_in (guards stepdc_ir) = stepdc_tight.
Proof. vm_compute. reflexivity. Qed.

Definition stepdc_out : aval :=
  Eval vm_compute in match acheck stepdc_ir stepdc_tight with Some R => R | None => AUnit end.

Lemma stepdc_check : acheck stepdc_ir (fold_right tighten stepdc_in (guards stepdc_ir)) = Some stepdc_out.
Proof. rewrite stepdc_tighten. vm_compute. reflexivity. Qed.

Definition stepdc_spec (v : nat -> Z) : list Z :=
  let N := v 0%nat in let D := v 1%nat in let se := v 2%nat in let x := v 3%nat in let y := v 4%nat in
  let so := v 5%nat in
  let z3 := v 6%nat in let zeta := v 7%nat in let z3zeta := v 8%nat in let nxpz := v 9%nat in
  let yp := v 10%nat in let xcz := v 11%nat in let xczz := v 12%nat in let yc := v 13%nat in
  let r2 := v 14%nat in let z := v 15%nat in
  let lam := v 21%nat + v 22%nat * zeta in
  let az := v 23%nat + v 24%nat * v 16%nat + v 25%nat * v 17%nat + v 26%nat * v 18%nat
            + v 27%nat * v 19%nat + v 28%nat * v 20%nat in
  let m := lam * x - y in
  let oB := nxpz * lam + z3 * m in
  let od := xcz * v 29%nat + xczz * v 30%nat + z3 * v 31%nat + z3zeta * v 32%nat in
  let x' := lam * lam - 2 * x in
  let N' := N * N * ((yp - oB) * (yc - od)) in
  let D' := D * D * ((yp + oB) * (yc + od)) in
  [az + z; az - z;                         (* N, D := a(z) + z, a(z) - z *)
   se * r2 + lam * y - half3 * (x * x);
   x';
   m - lam * x';
   so * r2 + N' * (az - z) - D' * (az + z)]. (* so' = so r^2 + N' (a(z) - z) - D' (a(z) + z) *)

Section SpecC.
  Add Ring Zp : Zp_ring (setoid eqp_equiv Zp_ext, morphism Zp_morph, constants [Zcst]).

  Lemma stepdc_next rho : weaken_ok rho (fun i => nth i (stepdc_spec rho) 0) stepdc_out step_state.
  Proof.
    unfold stepdc_out, step_state, ws.
    cbv [balanced bal_fuel combine seq map length firstn skipn Nat.div2 fst snd Nat.add weaken_ok].
    repeat match goal with |- _ /\ _ => split end.
    all: match goal with
         | |- _ <= _ => vm_compute; congruence
         | |- eqp _ _ => cbn [pden nth stepdc_spec]; unfold half3; ring
         end.
  Qed.
End SpecC.

Theorem STEP_D_spec w rho v r :
  matches rho v stepdc_in -> eval w STEP_D v = Some r ->
  matches rho v stepdc_tight /\ matches (fun i => nth i (stepdc_spec rho) 0) r step_state.
Proof.
  intros Hm He.
  destruct (cert_guarded rho w stepdc_ir STEP_D _ _ v r STEP_D_ir stepdc_check Hm He) as [Ht HR].
  rewrite stepdc_tighten in Ht. split; [exact Ht|]. exact (matches_weaken _ _ _ _ _ HR (stepdc_next rho)).
Qed.
