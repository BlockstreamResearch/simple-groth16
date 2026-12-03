(** * A Frobenius step (F1, F2) keeps the loop's invariant

    As [WinStep] for the A± steps.  The point added is psi(B) for F1, read as (X_1, Y_1) from run_rest's last
    part m1, and -psi^2(B) for F2, which the program computes as (X_B * N(FROB1_2), Y_B): psi^2 scales x by the
    norm of FROB1_2 ([C8807] is its Montgomery word) and -psi^2 keeps y, as the norm of FROB1_3 is -1.  The
    window factors are [WindowsF]', with no base: N and D are not multiplied by c_m, c_p. *)
From Stdlib Require Import ZArith List Lia Setoid.
From Groth16 Require Import Simplicity.Value Simplicity.Jets Simplicity.Term Simplicity.Layout.
From Groth16 Require Import Arith.Constants Arith.Montgomery Arith.Blocks.
From Groth16 Require Import Cert.Zp Cert.IR Pairing.Bounds Pairing.Relations Pairing.Bridge.
From Groth16 Require Import Generated.Functions Functions.StepD Functions.StepA Functions.T6.
From Groth16 Require Import Main.Bodies Main.StepOk Main.Windows Main.WindowsF Main.WinStep.
Import ListNotations.
Open Scope Z_scope.

(** The windows' environment ((X, z), (z^2, zeta)), from run_rest's X and the run's z, z^2, zeta. *)
Definition envF : term :=
  Pair (Pair (at_path [false; true; true; true; true] Iden) (at_path [false; true; false; true; false; false; false] Iden))
       (Pair (at_path [false; true; false; true; false; false; true] Iden)
             (at_path [false; true; false; false; false; false; false; true] Iden)).

Lemma envF_ok w rho st h ra rc cpw cmw xbw ybw m1 X leaf :
  let x := VPair (VPair (VPair st h) (VPair (VPair ra rc) (rest cpw cmw xbw ybw (VPair m1 (encode 8 X))))) leaf in
  matches rho (VPair ra rc) step_run ->
  exists Z1 Z2 ZT, eval w envF x = Some (wenvF X Z1 Z2 ZT) /\
    0 <= Z1 <= KB /\ 0 <= Z2 <= KB /\ 0 <= ZT <= KB /\
    fe Z1 = rho 15%nat mod p /\ fe Z2 = rho 16%nat mod p /\ fe ZT = rho 7%nat mod p.
Proof.
  intros x Hrun.
  edestruct (matches_path rho [true; false; false; false] _ _ (AWord KB (PVar 15)) Hrun) as [x1 [G1 [Z1 [-> [B1 [_ F1]]]]]];
    [reflexivity|].
  edestruct (matches_path rho [true; false; false; true] _ _ (AWord KB (PVar 16)) Hrun) as [x2 [G2 [Z2 [-> [B2 [_ F2]]]]]];
    [reflexivity|].
  edestruct (matches_path rho [false; false; false; false; true] _ _ (AWord KB (PVar 7)) Hrun) as [x3 [G3 [ZT [-> [B3 [_ F3]]]]]];
    [reflexivity|].
  cbn [get_path] in G1, G2, G3.
  exists Z1, Z2, ZT. split; [|repeat split; first [lia | assumption]].
  unfold envF, x, rest. cbn [eval at_path get_path]. rewrite G1, G2, G3. reflexivity.
Qed.

(** The point added: F1 reads m1, F2 computes X_B * N(FROB1_2) and reads Y_B. *)
Definition C8807 : Z := 0x2682e6175be4850609f3aff95630c8d4dbb91f20e3ece8b72d337c580be807cb.

Definition qyF (kd : kind) : term :=
  match kd with
  | KF1 => at_path [false; true; true; true; false] Iden
  | _ => Pair (mul_const_t (at_path [false; true; true; false; true; false] Iden) C8807)
              (at_path [false; true; true; false; true; true] Iden)
  end.

Lemma frob2_xb w q x Y nxb :
  get_path q x = Some (encode 8 Y) -> 0 <= Y <= KB -> eval w (mul_const_t (at_path q Iden) C8807) x = Some nxb ->
  exists Y', nxb = encode 8 Y' /\ 0 <= Y' <= KB /\ fe Y' = (fe Y * fe C8807) mod p.
Proof.
  intros Hg HY H.
  assert (HKB : KB < 2 ^ 256) by (vm_compute; reflexivity).
  assert (HA : ew w (at_path q Iden) x Y) by (split; [lia | rewrite eval_at_path, Hg; reflexivity]).
  destruct (mul_const_spec w x _ Y KB C8807 HA (proj2 HY)) as [[[Hr0 Hr1] Hev] [Hb Hfe]];
    [vm_compute; congruence | vm_compute; reflexivity |].
  rewrite Hev in H. injection H as <-. exists (reduce (Y * C8807)).
  split; [reflexivity|]. split; [split; [lia|]|exact Hfe].
  assert (red_hi (KB * C8807) <= KB) by (vm_compute; congruence). lia.
Qed.

Section Frob.
  Add Ring Zp : Zp_ring (setoid eqp_equiv Zp_ext, morphism Zp_morph, constants [Zcst]).

  (** psi^2 on a coordinate: conj(conj(a) F) F = N(F) a. *)
  Lemma frob2_at_z z a F :
    eqp (at_z z (f2mul (f2conj (f2mul (f2conj a) F)) F)) ((fst F * fst F + snd F * snd F) * at_z z a).
  Proof. destruct a as [a0 a1], F as [c d]. unfold at_z, f2mul, f2conj. cbn [fst snd]. repeat setoid_rewrite mod_eqp. ring. Qed.

  Lemma frob2_x z B : eqp (at_z z (fst (step_point B KF2))) (fe C8807 * at_z z (fst B)).
  Proof.
    cbn [step_point g2_neg g2_frobenius fst]. rewrite frob2_at_z.
    replace (fe C8807) with ((fst FROB1_2 * fst FROB1_2 + snd FROB1_2 * snd FROB1_2) mod p) by (vm_compute; reflexivity).
    rewrite mod_eqp. reflexivity.
  Qed.

End Frob.

Lemma frob2_y z B : eqp (at_z z (snd (step_point B KF2))) (at_z z (snd B)).
Proof.
  cbn [step_point g2_neg g2_frobenius snd]. rewrite <- neg_at_z, frob2_at_z.
  rewrite <- (mod_eqp (fst FROB1_3 * fst FROB1_3 + snd FROB1_3 * snd FROB1_3)).
  replace ((fst FROB1_3 * fst FROB1_3 + snd FROB1_3 * snd FROB1_3) mod p) with (p - 1) by (vm_compute; reflexivity).
  unfold eqp. replace (- ((p - 1) * at_z z (snd B))) with (at_z z (snd B) + (- at_z z (snd B)) * p) by ring.
  apply Z_mod_plus_full.
Qed.

(** fin's results are the windows' products, from (1, 1). *)
Definition fin_okF (l : list (list bool * term)) (R : aval) : Prop :=
  forall z X Z1 Z2 ZT K,
    fe Z1 = z mod p -> fe Z2 = (z * z) mod p -> fe ZT = (z * z * z * (z * z * z) - 9) mod p ->
    fe K = (fst KAPPA + snd KAPPA * fe ZT) mod p ->
    weaken_ok (frhoF l X Z1 Z2 ZT K)
              (fun j => nth j [fst (gfacb z (1, 1) (wins_of l X)); snd (gfacb z (1, 1) (wins_of l X))] 0)
              R (ws [KB; KB] 0).

Section Step.
  Variables (w : env) (z r : Z) (v : values) (lines : list (fp2 * fp2)) (commit : list bool) (cm cp : Z).

  Lemma step_wf_core k kd s rels se so core so_v ra rc lam a1 a2 y g c r1 l fin R X Z1 Z2 ZT
      b0 b1 b2 b3 b4 b5 :
    kd = KF1 \/ kd = KF2 -> nth k commit false = true -> nth k (va v) [] = [b0; b1; b2; b3; b4; b5] ->
    nth k (vwin v) [] = wins_of l X -> Forall wok l -> acheck fin (fin_inF (length l)) = Some R -> fin_okF l R ->
    0 <= X < 2 ^ 256 -> 0 <= Z1 <= KB -> 0 <= Z2 <= KB -> 0 <= ZT <= KB ->
    fe Z1 = z mod p -> fe Z2 = (z * z) mod p -> fe ZT = (z * z * z * (z * z * z) - 9) mod p ->
    eval w (wfacF l fin) (wenvF X Z1 Z2 ZT) = Some g ->
    matches (sval z r se so s v) (VPair core so_v) step_state ->
    matches (sval z r se so s v) (VPair ra rc) step_run ->
    matches (stepa_val z r se so cm cp kd s v lines k) y (APair (AWord KB (PVar 29)) (AWord KB (PVar 30))) ->
    matches (stepa_val z r se so cm cp kd s v lines k) (VPair lam (VPair a1 a2)) (step_leaf (2 ^ 256 - 1)) ->
    matches (stepa_val z r se so cm cp kd s v lines k) c (ws (repeat (p - 1) 4) 33) ->
    eval w STEP_A (VPair (VPair (VPair (VPair core so_v) (VPair ra rc)) (VPair lam (VPair a1 a2))) (VPair (VPair y g) c))
      = Some r1 ->
    let st' := step (num_ring z) v lines commit cm cp (s, rels) (k, kd) in
    exists slope crel, snd st' = rels ++ [slope; crel] /\
      matches (stepa_val z r se so cm cp kd s v lines k) (VPair lam (VPair a1 a2)) (step_leaf F_HI) /\
      matches (sval z r (se * (r * r) + slope) (so * (r * r) + crel) (fst st') v) r1 step_state.
  Proof.
    intros Hkd Hc Ha Hw Hl Hfin Hfo HX H1 H2 H3 F1 F2 F3 Eg Hst Hrun Hy Hleaf Hd E st'.
    assert (Hk : kd <> KD) by (destruct Hkd as [-> | ->]; discriminate).
    assert (Hgb : gbase kd cm cp = (1, 1)) by (destruct Hkd as [-> | ->]; reflexivity).
    destruct (wfacF_ok w l fin R X Z1 Z2 ZT Hl Hfin HX H1 H2 H3) as [K [g' [FK [Eg' HR]]]].
    rewrite Eg in Eg'. injection Eg' as <-.
    pose proof (Hfo z X Z1 Z2 ZT K F1 F2 F3 FK) as Hwk.
    pose proof (matches_weaken _ _ _ _ _ HR Hwk) as Hg.
    assert (Hin : matches (stepa_val z r se so cm cp kd s v lines k)
                    (VPair (VPair (VPair (VPair core so_v) (VPair ra rc)) (VPair lam (VPair a1 a2)))
                           (VPair (VPair y g) c)) stepa_in).
    { unfold stepa_in. split; [split; [split|] | split]; [| | exact Hleaf | | exact Hd].
      - eapply matches_weaken; [exact Hst|]. unfold step_state. wk. all: reflexivity.
      - eapply matches_weaken; [exact Hrun|]. unfold step_run. wk. all: reflexivity.
      - cbv [ws balanced bal_fuel combine seq map length firstn skipn Nat.div2 fst snd Nat.add repeat].
        split; [exact Hy|]. eapply matches_weaken; [exact Hg|].
        cbv [ws balanced bal_fuel combine seq map length firstn skipn Nat.div2 Nat.add weaken_ok]. cbn [pden nth].
        unfold stepa_val. rewrite Hw, Ha, gfac_base, Hgb. cbn [nth app run_any run_commit fst snd].
        split; (split; [lia | reflexivity]). }
    destruct (STEP_A_spec w _ _ _ Hin E) as [Ht HR'].
    destruct (stepa_step z r v lines commit cm cp k s rels se so kd b0 b1 b2 b3 b4 b5 Hk Hc Ha)
      as [slope [crel [Hrels HF]]].
    exists slope, crel. split; [exact Hrels|]. split.
    - unfold stepa_tight in Ht. cbn [matches] in Ht. tauto.
    - eapply matches_weaken; [exact HR'|]. unfold step_state. wk.
      all: etransitivity; [apply (Forall2_eqp_nth _ _ HF) | reflexivity].
  Qed.

  (** F1 needs m1 to be psi(B)'s coordinates at z. *)
  Definition m1_ok (m1 : value) : Prop :=
    exists X1 Y1, m1 = VPair (encode 8 X1) (encode 8 Y1) /\ 0 <= X1 <= KB /\ 0 <= Y1 <= KB /\
      fe X1 = at_z z (fst (step_point (vB v) KF1)) mod p /\ fe Y1 = at_z z (snd (step_point (vB v) KF1)) mod p.

  Lemma step_wf_ok k kd s rels se so st h ra rc cpw cmw xbw ybw m1 X lam a1 a2 d out b0 b1 b2 b3 b4 b5 l fin R :
    kd = KF1 \/ kd = KF2 -> (kd = KF1 -> m1_ok m1) ->
    nth k commit false = true -> nth k (va v) [] = [b0; b1; b2; b3; b4; b5] ->
    nth k (vwin v) [] = wins_of l X -> Forall wok l -> acheck fin (fin_inF (length l)) = Some R -> fin_okF l R ->
    0 <= X < 2 ^ 256 ->
    matches (sval z r se so s v) st step_state ->
    matches (sval z r se so s v) (VPair ra rc) step_run ->
    matches (restv z cm cp v) (VPair (VPair cpw cmw) (VPair xbw ybw)) (ws [KB; KB; KB; KB] 0) ->
    matches (stepa_val z r se so cm cp kd s v lines k) (VPair lam (VPair a1 a2)) (step_leaf (2 ^ 256 - 1)) ->
    (forall y c, eval w d y = Some c -> matches (stepa_val z r se so cm cp kd s v lines k) c (ws (repeat (p - 1) 4) 33)) ->
    eval w (wbody (qyF kd) (Comp envF (wfacF l fin)) d)
         (VPair (VPair (VPair st h) (VPair (VPair ra rc) (rest cpw cmw xbw ybw (VPair m1 (encode 8 X)))))
                (VPair lam (VPair a1 a2))) = Some out ->
    let st' := step (num_ring z) v lines commit cm cp (s, rels) (k, kd) in
    exists slope crel st2 h', snd st' = rels ++ [slope; crel] /\ sha_leaf h lam a1 a2 = Some h' /\
      out = VPair (VPair st2 h') (VPair (VPair ra rc) (rest cpw cmw xbw ybw (VPair m1 (encode 8 X)))) /\
      matches (stepa_val z r se so cm cp kd s v lines k) (VPair lam (VPair a1 a2)) (step_leaf F_HI) /\
      matches (sval z r (se * (r * r) + slope) (so * (r * r) + crel) (fst st') v) st2 step_state.
  Proof.
    intros Hkd Hm1 Hc Ha Hw Hl Hfin Hfo HX Hst Hrun Hrest Hleaf Hd Hrun_ st'.
    assert (HKB : KB < 2 ^ 256) by (vm_compute; reflexivity).
    destruct st as [| | | core so_v]; try contradiction.
    destruct (body_win _ _ _ _ _ _ _ _ _ _ _ _ _ Hrun_) as [y [g [c [r1 [h' [Ey [Eg [Ec [E [Hh ->]]]]]]]]]].
    cbv [ws balanced bal_fuel combine seq map length firstn skipn Nat.div2 fst snd Nat.add repeat matches] in Hrest.
    destruct Hrest as [[[CP [-> [Bcp [_ Fcp]]]] [CM [-> [Bcm [_ Fcm]]]]] [[XB [-> [Bxb [_ Fxb]]]] [YB [-> [Byb [_ Fyb]]]]]].
    cbn [pden restv nth] in Fcp, Fcm, Fxb, Fyb.
    destruct (envF_ok w (sval z r se so s v) (VPair core so_v) h ra rc (encode 8 CP) (encode 8 CM) (encode 8 XB)
                      (encode 8 YB) m1 X (VPair lam (VPair a1 a2)) Hrun) as [Z1 [Z2 [ZT [Eenv [H1 [H2 [H3 [F1 [F2 F3]]]]]]]]].
    cbn [sval nth app run_any run_commit] in F1, F2, F3.
    cbn [eval] in Eg. rewrite Eenv in Eg.
    assert (Hy : matches (stepa_val z r se so cm cp kd s v lines k) y (APair (AWord KB (PVar 29)) (AWord KB (PVar 30)))).
    { destruct Hkd as [-> | ->].
      - destruct (Hm1 eq_refl) as (X1 & Y1 & -> & BX1 & BY1 & FX1 & FY1).
        unfold qyF in Ey. rewrite eval_at_path in Ey. cbn [get_path rest] in Ey. injection Ey as <-.
        split.
        + exists X1. split; [reflexivity|]. split; [lia|]. split; [lia|].
          cbn [pden]. unfold stepa_val. rewrite Ha. cbn [nth app run_any run_commit]. exact FX1.
        + exists Y1. split; [reflexivity|]. split; [lia|]. split; [lia|].
          cbn [pden]. unfold stepa_val. rewrite Ha. cbn [nth app run_any run_commit]. exact FY1.
      - unfold qyF in Ey. cbn [eval] in Ey.
        assert (Ey2 : eval w (at_path [false; true; true; false; true; true] Iden)
                        (VPair (VPair (VPair (VPair core so_v) h)
                                      (VPair (VPair ra rc) (rest (encode 8 CP) (encode 8 CM) (encode 8 XB) (encode 8 YB)
                                                                 (VPair m1 (encode 8 X)))))
                               (VPair lam (VPair a1 a2))) = Some (encode 8 YB)) by reflexivity.
        rewrite Ey2 in Ey. clear E Eg Ey2.
        revert Ey. case_eq (eval w (mul_const_t (at_path [false; true; true; false; true; false] Iden) C8807)
                                 (VPair (VPair (VPair (VPair core so_v) h)
                                               (VPair (VPair ra rc) (rest (encode 8 CP) (encode 8 CM) (encode 8 XB)
                                                                          (encode 8 YB) (VPair m1 (encode 8 X)))))
                                        (VPair lam (VPair a1 a2))));
          [intros nxb En Ey | intros _ Ey; discriminate]. injection Ey as <-.
        eapply frob2_xb in En; [|reflexivity | exact Bxb]. destruct En as [X' [-> [HX' FX']]].
        split.
        + exists X'. split; [reflexivity|]. split; [exact HX'|]. split; [lia|]. apply fe_eqp.
          cbn [pden]. unfold stepa_val. rewrite Ha. cbn [nth app run_any run_commit].
          rewrite FX', frob2_x, mod_eqp, Fxb, mod_eqp. apply Zp_ring.(Rmul_comm).
        + exists YB. split; [reflexivity|]. split; [lia|]. split; [lia|]. apply fe_eqp.
          cbn [pden]. unfold stepa_val. rewrite Ha. cbn [nth app run_any run_commit].
          rewrite frob2_y, Fyb. apply mod_eqp. }
    destruct (step_wf_core k kd s rels se so core so_v ra rc lam a1 a2 y g c r1 l fin R X Z1 Z2 ZT
                b0 b1 b2 b3 b4 b5 Hkd Hc Ha Hw Hl Hfin Hfo HX H1 H2 H3 F1 F2 F3 Eg Hst Hrun Hy
                Hleaf (Hd _ _ Ec) E) as [slope [crel [Hrels [HL HS]]]].
    exists slope, crel, r1, h'. split; [exact Hrels|]. split; [exact Hh|]. split; [reflexivity|].
    split; [exact HL | exact HS].
  Qed.
End Step.
