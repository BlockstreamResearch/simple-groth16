(** * One step of [main]'s loop keeps the loop's invariant

    Before a step, the state's words match [step_state] and the run's words [step_run] under
    [sval z r se so s v]: N, D, x, y of [Relations.step]'s state s at z, the Horner sums se and so of its
    relations, and the run values at z and r ([Bridge.run_any], [run_commit]).  Step k's leaf (lambda, a)
    and line constants d match under its function's valuation ([Bridge.stepd_val] ...).  Each lemma takes a
    run of a shared body ([Main/Bodies.v]) that succeeds, moves to its function's valuation
    ([matches_weaken]), applies the function's spec ([Functions/]) and [Bridge]'s step, and gives the
    state after the step under [sval] of s, se, so advanced by [Relations.step]. *)

From Stdlib Require Import ZArith List Lia.
From Groth16 Require Import Simplicity.Value Simplicity.Term Simplicity.Layout Arith.Constants Arith.Blocks.
From Groth16 Require Import Cert.Zp Cert.IR Pairing.Bounds Pairing.Relations Pairing.Bridge.
From Groth16 Require Import Generated.Functions Functions.StepD Functions.StepA.
From Groth16 Require Import Generated.MainLoop Main.Bodies.
Import ListNotations.
Open Scope Z_scope.

Lemma Forall2_eqp_nth l l' : Forall2 eqp l l' -> forall i, eqp (nth i l 0) (nth i l' 0).
Proof. induction 1 as [|x y l l' Hxy _ IH]; intros [|i]; cbn; [reflexivity | reflexivity | exact Hxy | apply IH]. Qed.

(** [weaken_ok] between two valuations that read the same numbers (or [eqp] ones, by [Hs]). *)
Ltac wk :=
  cbv [ws balanced bal_fuel combine seq map length firstn skipn Nat.div2 fst snd Nat.add weaken_ok repeat];
  repeat match goal with |- _ /\ _ => split end;
  match goal with
  | |- _ <= _ => lia
  | |- eqp _ _ => cbn [pden]
  | |- True => exact I
  end.

(** The loop state's valuation: N, D, se, x, y, so, then the run values. *)
Definition sval (z r se so : Z) (s : lstate (num_ring z)) (v : values) : nat -> Z :=
  fun j => nth j ([lN _ s; lD _ s; se; lx _ s; ly _ s; so] ++ run_any z r (vP v) (vC v) ++ run_commit z) 0.

Section Steps.
  Variables (w : env) (z r : Z) (v : values) (lines : list (fp2 * fp2)) (commit : list bool) (cm cp : Z).

  (** The run's words do not depend on the state. *)
  Lemma run_keep se so s se' so' s' run :
    matches (sval z r se so s v) run step_run -> matches (sval z r se' so' s' v) run step_run.
  Proof.
    intros H. unfold step_run in *. destruct run as [| | | ra rc]; try contradiction. destruct H as [Ha Hc].
    split; (eapply matches_weaken; [eassumption|]); wk; reflexivity.
  Qed.

  (** [n1490]: a doubling that commits nothing. *)
  Lemma step_d_ok k s rels se so st h ra rc rr lam d out :
    nth k commit false = false -> nth k (vwin v) [] = [] ->
    matches (sval z r se so s v) st step_state ->
    matches (sval z r se so s v) (VPair ra rc) step_run ->
    matches (stepd_val z r se s v lines k) lam (ws [2 ^ 256 - 1; 2 ^ 256 - 1] 14) ->
    matches (stepd_val z r se s v lines k) d (ws (repeat (p - 1) 4) 16) ->
    eval w n1490 (VPair (VPair (VPair (VPair st h) (VPair (VPair ra rc) rr)) lam) d) = Some out ->
    let st' := step (num_ring z) v lines commit cm cp (s, rels) (k, KD) in
    exists slope st2 h', snd st' = rels ++ [slope] /\ sha64 h lam = Some h' /\
      out = VPair (VPair st2 h') (VPair (VPair ra rc) rr) /\
      matches (sval z r (se * (r * r) + slope) so (fst st') v) st2 step_state.
  Proof.
    intros Hc Hw Hst Hrun Hlam Hd Hrun_ st'.
    destruct st as [| | | core so_v]; try contradiction. destruct Hst as [Hcore Hso].
    destruct Hrun as [Hra _].
    destruct (body_d_ _ _ _ _ _ _ _ _ _ _ Hrun_) as [r1 [h' [E [Hh ->]]]].
    set (rho := stepd_val z r se s v lines k).
    assert (Hin : matches rho (VPair (VPair (VPair core ra) lam) d) stepd_in).
    { unfold stepd_in. cbn [matches]. repeat split.
      - eapply matches_weaken; [exact Hcore|]. wk. all: reflexivity.
      - eapply matches_weaken; [exact Hra|]. wk. all: reflexivity.
      - exact Hlam.
      - exact Hd. }
    destruct (STEP_D__spec w rho _ Hin) as [r2 [E2 HR]]. rewrite E in E2. injection E2 as <-.
    destruct (stepd_step z r v lines commit cm cp k s rels se Hc Hw) as [slope [Hrels HF]].
    exists slope, (VPair r1 so_v), h'. split; [exact Hrels|]. split; [exact Hh|]. split; [reflexivity|].
    cbn [matches]. split.
    - eapply matches_weaken; [exact HR|]. unfold stepd_state. wk.
      all: etransitivity; [apply (Forall2_eqp_nth _ _ HF) | reflexivity].
    - eapply matches_weaken; [exact Hso|]. wk. all: reflexivity.
  Qed.

  (** [n1523]: a doubling that commits a. *)
  Lemma step_dc_ok k s rels se so st h ra rc rr lam a1 a2 d out b0 b1 b2 b3 b4 b5 :
    nth k commit false = true -> nth k (vwin v) [] = [] -> nth k (va v) [] = [b0; b1; b2; b3; b4; b5] ->
    matches (sval z r se so s v) st step_state ->
    matches (sval z r se so s v) (VPair ra rc) step_run ->
    matches (stepdc_val z r se so s v lines k) (VPair lam (VPair a1 a2)) (step_leaf (2 ^ 256 - 1)) ->
    matches (stepdc_val z r se so s v lines k) d (ws (repeat (p - 1) 4) 29) ->
    eval w n1523 (VPair (VPair (VPair (VPair st h) (VPair (VPair ra rc) rr)) (VPair lam (VPair a1 a2))) d)
      = Some out ->
    let st' := step (num_ring z) v lines commit cm cp (s, rels) (k, KD) in
    exists slope crel st2 h', snd st' = rels ++ [slope; crel] /\ sha_leaf h lam a1 a2 = Some h' /\
      out = VPair (VPair st2 h') (VPair (VPair ra rc) rr) /\
      matches (stepdc_val z r se so s v lines k) (VPair lam (VPair a1 a2)) (step_leaf F_HI) /\
      matches (sval z r (se * (r * r) + slope) (so * (r * r) + crel) (fst st') v) st2 step_state.
  Proof.
    intros Hc Hw Ha Hst Hrun Hleaf Hd Hrun_ st'.
    destruct st as [| | | core so_v]; try contradiction.
    destruct (body_dc _ _ _ _ _ _ _ _ _ _ _ _ Hrun_) as [r1 [h' [E [Hh ->]]]].
    set (rho := stepdc_val z r se so s v lines k).
    assert (Hin : matches rho (VPair (VPair (VPair (VPair core so_v) (VPair ra rc)) (VPair lam (VPair a1 a2))) d)
                          stepdc_in).
    { unfold stepdc_in. split; [split; [split|]|]; [| | exact Hleaf | exact Hd].
      - eapply matches_weaken; [exact Hst|]. unfold step_state. wk. all: reflexivity.
      - eapply matches_weaken; [exact Hrun|]. unfold step_run. wk. all: reflexivity. }
    destruct (STEP_D_spec w rho _ _ Hin E) as [Ht HR].
    destruct (stepdc_step z r v lines commit cm cp k s rels se so b0 b1 b2 b3 b4 b5 Hc Hw Ha)
      as [slope [crel [Hrels HF]]].
    exists slope, crel, r1, h'. split; [exact Hrels|]. split; [exact Hh|]. split; [reflexivity|]. split.
    - unfold stepdc_tight in Ht. cbn [matches] in Ht. tauto.
    - eapply matches_weaken; [exact HR|]. unfold step_state. wk.
      all: etransitivity; [apply (Forall2_eqp_nth _ _ HF) | reflexivity].
  Qed.
End Steps.
