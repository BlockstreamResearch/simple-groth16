(** * One step of [main]'s loop keeps the loop's invariant

    Before a step, the state's words match [step_state] and the run's words [step_run] under
    [sval z r se so s v]: N, D, x, y of [Relations.step]'s state s at z, the Horner sums se and so of its
    relations, and the run values at z and r ([Bridge.run_any], [run_commit]).  Step k's leaf (lambda, a)
    and line constants d match under its function's valuation ([Bridge.stepd_val] ...).  Each lemma takes a
    run of a shared body ([Main/Bodies.v]) that succeeds, moves to its function's valuation
    ([matches_weaken]), applies the function's spec ([Functions/]) and [Bridge]'s step, and gives the
    state after the step under [sval] of s, se, so advanced by [Relations.step]. *)

From Stdlib Require Import ZArith List Lia.
From Common Require Import Simplicity.Value Simplicity.Term Simplicity.Layout.
From BN254 Require Import Arith.Constants Arith.Montgomery Arith.Blocks.
From BN254 Require Import Cert.Zp Cert.IR Pairing.Bounds Pairing.Relations Pairing.Bridge.
From BN254 Require Import Generated.Functions Functions.StepD Functions.StepA.
From BN254 Require Import Generated.MainLoop Main.Bodies.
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

(** The run's values c_p, c_m (E(c) = c_p / c_m at z) and B at z, as [n1505] and [n1515] read them. *)
Definition restv (z cm cp : Z) (v : values) : nat -> Z :=
  fun j => nth j [cp; cm; at_z z (fst (vB v)); at_z z (snd (vB v))] 0.

(** [n1501]: -Y_B, by [mul_const] with the Montgomery word of -1. *)
Definition C1501 : Z := 15537367993719455909907449462855742678907882278146377936676643359962522579835.
Definition P1501 : list bool := [false; false; true; true; false; true; true].

Lemma fe_eqp Y A : eqp (fe Y) A -> fe Y = A mod p.
Proof. unfold eqp. intros H. rewrite <- H. rewrite Z.mod_small by apply fe_range. reflexivity. Qed.

Lemma n1501_neg w x Y nyb :
  get_path P1501 x = Some (encode 8 Y) -> 0 <= Y <= KB -> eval w n1501 x = Some nyb ->
  exists Y', nyb = encode 8 Y' /\ 0 <= Y' <= KB /\ Y' < 2 ^ 256 /\ eqp (fe Y') (- fe Y).
Proof.
  intros Hg HY H.
  assert (HKB : KB < 2 ^ 256) by (vm_compute; reflexivity).
  change n1501 with (mul_const_t (at_path P1501 Iden) C1501) in H.
  assert (HA : ew w (at_path P1501 Iden) x Y) by (split; [lia | rewrite eval_at_path, Hg; reflexivity]).
  destruct (mul_const_spec w x _ Y KB C1501 HA (proj2 HY)) as [[[Hr0 Hr1] Hev] [Hb Hfe]];
    [vm_compute; congruence | vm_compute; reflexivity |].
  rewrite Hev in H. injection H as <-. exists (reduce (Y * C1501)).
  split; [reflexivity|]. split; [split; [lia|]|split; [lia|]].
  - assert (red_hi (KB * C1501) <= KB) by (vm_compute; congruence). lia.
  - unfold eqp. rewrite Hfe, Z.mod_mod by exact p_nz.
    replace (fe C1501) with (p - 1) by (vm_compute; reflexivity).
    replace (fe Y * (p - 1)) with (- fe Y + fe Y * p) by ring. apply Z_mod_plus_full.
Qed.

Section Neg.
  Add Ring Zp : Zp_ring (setoid eqp_equiv Zp_ext, morphism Zp_morph, constants [Zcst]).

  Lemma neg_at_z z b : eqp (- at_z z b) (at_z z (f2neg b)).
  Proof. unfold at_z, f2neg. cbn [fst snd]. rewrite !mod_eqp. ring. Qed.
End Neg.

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

  (** [n1515]: an addition of +B without windows. *)
  Lemma step_ap_ok k s rels se so st h ra rc cpw cmw xbw ybw more lam a1 a2 d out b0 b1 b2 b3 b4 b5 :
    nth k commit false = true -> nth k (vwin v) [] = [] -> nth k (va v) [] = [b0; b1; b2; b3; b4; b5] ->
    matches (sval z r se so s v) st step_state ->
    matches (sval z r se so s v) (VPair ra rc) step_run ->
    matches (restv z cm cp v) (VPair (VPair cpw cmw) (VPair xbw ybw)) (ws [KB; KB; KB; KB] 0) ->
    matches (stepa_val z r se so cm cp KAp s v lines k) (VPair lam (VPair a1 a2)) (step_leaf (2 ^ 256 - 1)) ->
    matches (stepa_val z r se so cm cp KAp s v lines k) d (ws (repeat (p - 1) 4) 33) ->
    eval w n1515 (VPair (VPair (VPair (VPair st h) (VPair (VPair ra rc) (rest cpw cmw xbw ybw more)))
                               (VPair lam (VPair a1 a2))) d) = Some out ->
    let st' := step (num_ring z) v lines commit cm cp (s, rels) (k, KAp) in
    exists slope crel st2 h', snd st' = rels ++ [slope; crel] /\ sha_leaf h lam a1 a2 = Some h' /\
      out = VPair (VPair st2 h') (VPair (VPair ra rc) (rest cpw cmw xbw ybw more)) /\
      matches (stepa_val z r se so cm cp KAp s v lines k) (VPair lam (VPair a1 a2)) (step_leaf F_HI) /\
      matches (sval z r (se * (r * r) + slope) (so * (r * r) + crel) (fst st') v) st2 step_state.
  Proof.
    intros Hc Hw Ha Hst Hrun Hrest Hleaf Hd Hrun_ st'.
    destruct st as [| | | core so_v]; try contradiction.
    destruct (body_ap _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hrun_) as [r1 [h' [E [Hh ->]]]].
    assert (Hin : matches (stepa_val z r se so cm cp KAp s v lines k)
                    (VPair (VPair (VPair (VPair core so_v) (VPair ra rc)) (VPair lam (VPair a1 a2)))
                           (VPair (VPair (VPair xbw ybw) (VPair cmw cpw)) d)) stepa_in).
    { unfold stepa_in. split; [split; [split|] | split]; [| | exact Hleaf | | exact Hd].
      - eapply matches_weaken; [exact Hst|]. unfold step_state. wk. all: reflexivity.
      - eapply matches_weaken; [exact Hrun|]. unfold step_run. wk. all: reflexivity.
      - destruct Hrest as [[Hcp Hcm] [Hxb Hyb]].
        split; split; (eapply matches_weaken; [eassumption|]); wk;
          unfold restv, stepa_val; rewrite Hw, Ha; reflexivity. }
    destruct (STEP_A_spec w _ _ _ Hin E) as [Ht HR].
    destruct (stepa_step z r v lines commit cm cp k s rels se so KAp b0 b1 b2 b3 b4 b5 ltac:(discriminate) Hc Ha)
      as [slope [crel [Hrels HF]]].
    exists slope, crel, r1, h'. split; [exact Hrels|]. split; [exact Hh|]. split; [reflexivity|]. split.
    - unfold stepa_tight in Ht. cbn [matches] in Ht. tauto.
    - eapply matches_weaken; [exact HR|]. unfold step_state. wk.
      all: etransitivity; [apply (Forall2_eqp_nth _ _ HF) | reflexivity].
  Qed.

  (** [n1505]: an addition of -B without windows; y_Q is [n1501]'s -Y_B. *)
  Lemma step_am_ok k s rels se so st h ra rc cpw cmw xbw ybw more lam a1 a2 d out b0 b1 b2 b3 b4 b5 :
    nth k commit false = true -> nth k (vwin v) [] = [] -> nth k (va v) [] = [b0; b1; b2; b3; b4; b5] ->
    matches (sval z r se so s v) st step_state ->
    matches (sval z r se so s v) (VPair ra rc) step_run ->
    matches (restv z cm cp v) (VPair (VPair cpw cmw) (VPair xbw ybw)) (ws [KB; KB; KB; KB] 0) ->
    matches (stepa_val z r se so cm cp KAm s v lines k) (VPair lam (VPair a1 a2)) (step_leaf (2 ^ 256 - 1)) ->
    matches (stepa_val z r se so cm cp KAm s v lines k) d (ws (repeat (p - 1) 4) 33) ->
    eval w n1505 (VPair (VPair (VPair (VPair st h) (VPair (VPair ra rc) (rest cpw cmw xbw ybw more)))
                               (VPair lam (VPair a1 a2))) d) = Some out ->
    let st' := step (num_ring z) v lines commit cm cp (s, rels) (k, KAm) in
    exists slope crel st2 h', snd st' = rels ++ [slope; crel] /\ sha_leaf h lam a1 a2 = Some h' /\
      out = VPair (VPair st2 h') (VPair (VPair ra rc) (rest cpw cmw xbw ybw more)) /\
      matches (stepa_val z r se so cm cp KAm s v lines k) (VPair lam (VPair a1 a2)) (step_leaf F_HI) /\
      matches (sval z r (se * (r * r) + slope) (so * (r * r) + crel) (fst st') v) st2 step_state.
  Proof.
    intros Hc Hw Ha Hst Hrun Hrest Hleaf Hd Hrun_ st'.
    destruct st as [| | | core so_v]; try contradiction.
    destruct (body_am _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hrun_) as [nyb [r1 [h' [En [E [Hh ->]]]]]].
    assert (Hin : matches (stepa_val z r se so cm cp KAm s v lines k)
                    (VPair (VPair (VPair (VPair core so_v) (VPair ra rc)) (VPair lam (VPair a1 a2)))
                           (VPair (VPair (VPair xbw nyb) (VPair cpw cmw)) d)) stepa_in).
    { unfold stepa_in. split; [split; [split|] | split]; [| | exact Hleaf | | exact Hd].
      - eapply matches_weaken; [exact Hst|]. unfold step_state. wk. all: reflexivity.
      - eapply matches_weaken; [exact Hrun|]. unfold step_run. wk. all: reflexivity.
      - cbv [ws balanced bal_fuel combine seq map length firstn skipn Nat.div2 fst snd Nat.add repeat] in Hrest |- *.
        destruct Hrest as [[Hcp Hcm] [Hxb Hyb]]. split; [split|split].
        + eapply matches_weaken; [exact Hxb|]. cbn [weaken_ok pden]. split; [lia|].
          unfold restv, stepa_val; rewrite Hw, Ha; reflexivity.
        + destruct Hyb as [Y [Hyv [HY [HYw HYf]]]]. subst ybw.
          eapply n1501_neg in En; [|reflexivity | exact HY]. destruct En as [Y' [-> [HY' [HYw' HYf']]]].
          exists Y'. split; [reflexivity|]. split; [exact HY'|]. split; [exact HYw'|]. apply fe_eqp.
          cbn [pden]. unfold stepa_val; rewrite Hw, Ha. cbn [nth app run_any run_commit step_point g2_neg fst snd].
          rewrite HYf', <- neg_at_z. apply eqp_opp. cbn [pden] in HYf. rewrite HYf.
          etransitivity; [apply mod_eqp | reflexivity].
        + eapply matches_weaken; [exact Hcp|]. cbn [weaken_ok pden]. split; [lia|].
          unfold restv, stepa_val; rewrite Hw, Ha; reflexivity.
        + eapply matches_weaken; [exact Hcm|]. cbn [weaken_ok pden]. split; [lia|].
          unfold restv, stepa_val; rewrite Hw, Ha; reflexivity. }
    destruct (STEP_A_spec w _ _ _ Hin E) as [Ht HR].
    destruct (stepa_step z r v lines commit cm cp k s rels se so KAm b0 b1 b2 b3 b4 b5 ltac:(discriminate) Hc Ha)
      as [slope [crel [Hrels HF]]].
    exists slope, crel, r1, h'. split; [exact Hrels|]. split; [exact Hh|]. split; [reflexivity|]. split.
    - unfold stepa_tight in Ht. cbn [matches] in Ht. tauto.
    - eapply matches_weaken; [exact HR|]. unfold step_state. wk.
      all: etransitivity; [apply (Forall2_eqp_nth _ _ HF) | reflexivity].
  Qed.
End Steps.
