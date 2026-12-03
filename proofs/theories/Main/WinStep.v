(** * The addition steps with windows (+-B): their body and their step

    Such a step's body is [wbody]: [STEP_A] on the state, the leaf and ((X_Q, Y_Q), (g_N, g_D)) with the
    step's line constants, where g_N, g_D are the window factors ([Main/Windows.v]) computed in the
    environment [envA] (the input word X, z, z^2, zeta and the base E(c^-+1)); the transcript absorbs the
    leaf as in the shared bodies.  [pairing.py: PairingCheck.step_value, win_factors]. *)

From Stdlib Require Import ZArith List Lia.
From Groth16 Require Import Simplicity.Value Simplicity.Jets Simplicity.Term Simplicity.Layout.
From Groth16 Require Import Arith.Constants Arith.Montgomery Arith.Blocks.
From Groth16 Require Import Cert.Zp Cert.IR Pairing.Bounds Pairing.Relations Pairing.Bridge.
From Groth16 Require Import Generated.Functions Functions.StepD Functions.StepA Functions.T6.
From Groth16 Require Import Main.Bodies Main.StepOk Main.Windows.
Import ListNotations.
Open Scope Z_scope.

(** ** The body *)

(** The transcript absorbs the leaf (lambda, a), on (state, leaf). *)
Definition wsha : term :=
  Comp (Pair (Comp (Pair (Comp (Pair (at_path [false; false; true] Iden) (at_path [true; false] Iden))
                               (Jet (Sha256Ctx8Add 6)))
                         (at_path [true; true; false] Iden)) (Jet (Sha256Ctx8Add 7)))
             (at_path [true; true; true] Iden)) (Jet (Sha256Ctx8Add 6)).

(** qy: (X_Q, Y_Q); wf: (g_N, g_D); d: the line constants. *)
Definition wbody (qy wf d : term) : term :=
  Pair (Pair (Comp (Pair (Pair (Pair (at_path [false; false; false] Iden) (at_path [false; true; false] Iden))
                               (at_path [true] Iden))
                         (Pair (Pair qy wf) d)) STEP_A) wsha)
       (at_path [false; true] Iden).

Lemma body_win w qy wf d st h ra rc rr lam a1 a2 out :
  let x := VPair (VPair (VPair st h) (VPair (VPair ra rc) rr)) (VPair lam (VPair a1 a2)) in
  eval w (wbody qy wf d) x = Some out ->
  exists y g c r h', eval w qy x = Some y /\ eval w wf x = Some g /\ eval w d x = Some c /\
    eval w STEP_A (VPair (VPair (VPair st (VPair ra rc)) (VPair lam (VPair a1 a2))) (VPair (VPair y g) c))
      = Some r /\
    sha_leaf h lam a1 a2 = Some h' /\ out = VPair (VPair r h') (VPair (VPair ra rc) rr).
Proof.
  intros x. unfold wbody, wsha, sha_leaf, sha64, sha128, x. intros H.
  cbn [eval at_path get_path] in H. split_runs H. injection H as <-. cbn beta iota. eauto 12.
Qed.

(** ** The environment of the window factors: (((X, z), z^2), (zeta, base)) *)

Definition envA (bq : term) : term :=
  Pair (Pair (Pair (at_path [false; true; true; true; true] Iden) (at_path [false; true; false; true; false; false; false] Iden))
             (at_path [false; true; false; true; false; false; true] Iden))
       (Pair (at_path [false; true; false; false; false; false; false; true] Iden) bq).

Lemma envA_ok w bq rho st h ra rc cpw cmw xbw ybw m1 X leaf b :
  let x := VPair (VPair (VPair st h) (VPair (VPair ra rc) (rest cpw cmw xbw ybw (VPair m1 (encode 8 X))))) leaf in
  matches rho (VPair ra rc) step_run -> eval w bq x = Some b ->
  exists Z1 Z2 ZT, eval w (envA bq) x = Some (wenv X Z1 Z2 ZT b) /\
    0 <= Z1 <= KB /\ 0 <= Z2 <= KB /\ 0 <= ZT <= KB /\
    fe Z1 = rho 15%nat mod p /\ fe Z2 = rho 16%nat mod p /\ fe ZT = rho 7%nat mod p.
Proof.
  intros x Hrun Hb.
  edestruct (matches_path rho [true; false; false; false] _ _ (AWord KB (PVar 15)) Hrun) as [x1 [G1 [Z1 [-> [B1 [_ F1]]]]]];
    [reflexivity|].
  edestruct (matches_path rho [true; false; false; true] _ _ (AWord KB (PVar 16)) Hrun) as [x2 [G2 [Z2 [-> [B2 [_ F2]]]]]];
    [reflexivity|].
  edestruct (matches_path rho [false; false; false; false; true] _ _ (AWord KB (PVar 7)) Hrun) as [x3 [G3 [ZT [-> [B3 [_ F3]]]]]];
    [reflexivity|].
  cbn [get_path] in G1, G2, G3.
  exists Z1, Z2, ZT. split; [|repeat split; first [lia | assumption]].
  unfold envA. cbn [eval]. rewrite Hb. unfold x, rest. cbn [eval at_path get_path]. rewrite G1, G2, G3. reflexivity.
Qed.

(** ** The step's point and base

    -B: (X_B, -Y_B), -Y_B by [mul_const] with the Montgomery word of -1 ([n1501_neg]); +B: (X_B, Y_B).
    The base: E(c^-1) = c_m / c_p ... as [gfac] takes it, (c_p, c_m) for -B and (c_m, c_p) for +B. *)

Definition qyt (kd : kind) : term :=
  match kd with
  | KAm => Pair (at_path [false; true; true; false; true; false] Iden)
                (mul_const_t (at_path [false; true; true; false; true; true] Iden) C1501)
  | _ => at_path [false; true; true; false; true] Iden
  end.

Definition bqt (kd : kind) : term :=
  match kd with
  | KAm => at_path [false; true; true; false; false] Iden
  | _ => Pair (at_path [false; true; true; false; false; true] Iden) (at_path [false; true; true; false; false; false] Iden)
  end.

Lemma neg_yb w q x Y nyb :
  get_path q x = Some (encode 8 Y) -> 0 <= Y <= KB -> eval w (mul_const_t (at_path q Iden) C1501) x = Some nyb ->
  exists Y', nyb = encode 8 Y' /\ 0 <= Y' <= KB /\ Y' < 2 ^ 256 /\ eqp (fe Y') (- fe Y).
Proof.
  intros Hg HY H.
  assert (HKB : KB < 2 ^ 256) by (vm_compute; reflexivity).
  assert (HA : ew w (at_path q Iden) x Y) by (split; [lia | rewrite eval_at_path, Hg; reflexivity]).
  destruct (mul_const_spec w x _ Y KB C1501 HA (proj2 HY)) as [[[Hr0 Hr1] Hev] [Hb Hfe]];
    [vm_compute; congruence | vm_compute; reflexivity |].
  rewrite Hev in H. injection H as <-. exists (reduce (Y * C1501)).
  split; [reflexivity|]. split; [split; [lia|]|split; [lia|]].
  - assert (red_hi (KB * C1501) <= KB) by (vm_compute; congruence). lia.
  - unfold eqp. rewrite Hfe, Z.mod_mod by exact p_nz.
    replace (fe C1501) with (p - 1) by (vm_compute; reflexivity).
    replace (fe Y * (p - 1)) with (- fe Y + fe Y * p) by ring. apply Z_mod_plus_full.
Qed.

(** [gfac] from its base. *)
Definition gbase (kd : kind) (cm cp : Z) : Z * Z :=
  match kd with KAp => (cm, cp) | KAm => (cp, cm) | _ => (1, 1) end.

(** A window's two factors, as constants (atoms for [ring]). *)
Definition wfac1 (z : Z) : fp2 * fp2 -> Z := wf1 z.
Definition wfac2 (z : Z) : fp2 * fp2 -> Z := wf2 z.

Lemma t6_wfac z x Z1 Z2 ZT K :
  fe Z1 = z mod p -> fe Z2 = (z * z) mod p -> fe ZT = (z * z * z * (z * z * z) - 9) mod p ->
  fe K = (fst KAPPA + snd KAPPA * fe ZT) mod p ->
  eqp (nth 0 (t6_spec (t6v x Z1 Z2 ZT K)) 0) (wfac1 z (wentry x)) /\
  eqp (nth 1 (t6_spec (t6v x Z1 Z2 ZT K)) 0) (wfac2 z (wentry x)).
Proof. apply t6_wf. Qed.

Definition gfacb (z : Z) (base : Z * Z) (wins : list (fp2 * fp2)) : Z * Z :=
  let nd := fold_left (wmul (wfac1 z) (wfac2 z) z) wins base in
  if Nat.odd (length wins)
  then (rmul (num_ring z) (fst nd) (rX (num_ring z)), rmul (num_ring z) (snd nd) (rX (num_ring z)))
  else nd.

Lemma gfac_base z kd cm cp wins : gfac z kd cm cp wins = gfacb z (gbase kd cm cp) wins.
Proof. unfold gfacb, wfac1, wfac2. destruct kd; reflexivity. Qed.

(** ** What a step's products give: [gfacb] of its windows' entries, from the base (b0, b1)

    Each step proves it for its own [R] ([acheck fin (fin_in (length l)) = Some R]), by [t6_wf] and [ring]. *)

Definition wins_of (l : list (list bool * term)) (X : Z) : list (fp2 * fp2) :=
  map (fun qx => wentry (tleaf 8 (snd qx) (wdig X (fst qx)))) l.

Definition fin_ok (l : list (list bool * term)) (R : aval) : Prop :=
  forall z X Z1 Z2 ZT B0 B1 K b0 b1,
    fe Z1 = z mod p -> fe Z2 = (z * z) mod p -> fe ZT = (z * z * z * (z * z * z) - 9) mod p ->
    fe K = (fst KAPPA + snd KAPPA * fe ZT) mod p -> fe B0 = b0 mod p -> fe B1 = b1 mod p ->
    weaken_ok (frho l X Z1 Z2 ZT B0 B1 K)
              (fun j => nth j [fst (gfacb z (b0, b1) (wins_of l X)); snd (gfacb z (b0, b1) (wins_of l X))] 0)
              R (ws [KB; KB] 0).

(** ** The step *)

Section Step.
  Variables (w : env) (z r : Z) (v : values) (lines : list (fp2 * fp2)) (commit : list bool) (cm cp : Z).

  (** Given the window factors' run and [STEP_A]'s, as [step_am_ok] for a step without windows. *)
  Lemma step_wa_core k kd s rels se so core so_v ra rc lam a1 a2 y g c r1 l fin R X Z1 Z2 ZT B0 B1
      b0 b1 b2 b3 b4 b5 :
    kd <> KD -> nth k commit false = true -> nth k (va v) [] = [b0; b1; b2; b3; b4; b5] ->
    nth k (vwin v) [] = wins_of l X -> Forall wok l -> acheck fin (fin_in (length l)) = Some R -> fin_ok l R ->
    0 <= X < 2 ^ 256 -> 0 <= Z1 <= KB -> 0 <= Z2 <= KB -> 0 <= ZT <= KB -> 0 <= B0 <= KB -> 0 <= B1 <= KB ->
    fe Z1 = z mod p -> fe Z2 = (z * z) mod p -> fe ZT = (z * z * z * (z * z * z) - 9) mod p ->
    fe B0 = fst (gbase kd cm cp) mod p -> fe B1 = snd (gbase kd cm cp) mod p ->
    eval w (wfac l fin) (wenv X Z1 Z2 ZT (VPair (encode 8 B0) (encode 8 B1))) = Some g ->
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
    intros Hk Hc Ha Hw Hl Hfin Hfo HX H1 H2 H3 H4 H5 F1 F2 F3 F4 F5 Eg Hst Hrun Hy Hleaf Hd E st'.
    destruct (wfac_ok w l fin R X Z1 Z2 ZT B0 B1 Hl Hfin HX H1 H2 H3 H4 H5) as [K [g' [FK [Eg' HR]]]].
    rewrite Eg in Eg'. injection Eg' as <-.
    pose proof (Hfo z X Z1 Z2 ZT B0 B1 K _ _ F1 F2 F3 FK F4 F5) as Hwk.
    rewrite <- surjective_pairing in Hwk.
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
        unfold stepa_val. rewrite Hw, Ha, gfac_base. cbn [nth app run_any run_commit fst snd].
        split; (split; [lia | reflexivity]). }
    destruct (STEP_A_spec w _ _ _ Hin E) as [Ht HR'].
    destruct (stepa_step z r v lines commit cm cp k s rels se so kd b0 b1 b2 b3 b4 b5 Hk Hc Ha)
      as [slope [crel [Hrels HF]]].
    exists slope, crel. split; [exact Hrels|]. split.
    - unfold stepa_tight in Ht. cbn [matches] in Ht. tauto.
    - eapply matches_weaken; [exact HR'|]. unfold step_state. wk.
      all: etransitivity; [apply (Forall2_eqp_nth _ _ HF) | reflexivity].
  Qed.
  (** A step with windows that adds -B or +B keeps the loop's invariant ([step_am_ok]). *)
  Lemma step_wa_ok k kd s rels se so st h ra rc cpw cmw xbw ybw m1 X lam a1 a2 d out b0 b1 b2 b3 b4 b5 l fin R :
    kd = KAm \/ kd = KAp ->
    nth k commit false = true -> nth k (va v) [] = [b0; b1; b2; b3; b4; b5] ->
    nth k (vwin v) [] = wins_of l X -> Forall wok l -> acheck fin (fin_in (length l)) = Some R -> fin_ok l R ->
    0 <= X < 2 ^ 256 ->
    matches (sval z r se so s v) st step_state ->
    matches (sval z r se so s v) (VPair ra rc) step_run ->
    matches (restv z cm cp v) (VPair (VPair cpw cmw) (VPair xbw ybw)) (ws [KB; KB; KB; KB] 0) ->
    matches (stepa_val z r se so cm cp kd s v lines k) (VPair lam (VPair a1 a2)) (step_leaf (2 ^ 256 - 1)) ->
    (forall y c, eval w d y = Some c -> matches (stepa_val z r se so cm cp kd s v lines k) c (ws (repeat (p - 1) 4) 33)) ->
    eval w (wbody (qyt kd) (Comp (envA (bqt kd)) (wfac l fin)) d)
         (VPair (VPair (VPair st h) (VPair (VPair ra rc) (rest cpw cmw xbw ybw (VPair m1 (encode 8 X)))))
                (VPair lam (VPair a1 a2))) = Some out ->
    let st' := step (num_ring z) v lines commit cm cp (s, rels) (k, kd) in
    exists slope crel st2 h', snd st' = rels ++ [slope; crel] /\ sha_leaf h lam a1 a2 = Some h' /\
      out = VPair (VPair st2 h') (VPair (VPair ra rc) (rest cpw cmw xbw ybw (VPair m1 (encode 8 X)))) /\
      matches (stepa_val z r se so cm cp kd s v lines k) (VPair lam (VPair a1 a2)) (step_leaf F_HI) /\
      matches (sval z r (se * (r * r) + slope) (so * (r * r) + crel) (fst st') v) st2 step_state.
  Proof.
    intros Hkd Hc Ha Hw Hl Hfin Hfo HX Hst Hrun Hrest Hleaf Hd Hrun_ st'.
    assert (HKB : KB < 2 ^ 256) by (vm_compute; reflexivity).
    assert (Hk : kd <> KD) by (destruct Hkd as [-> | ->]; discriminate).
    destruct st as [| | | core so_v]; try contradiction.
    destruct (body_win _ _ _ _ _ _ _ _ _ _ _ _ _ Hrun_) as [y [g [c [r1 [h' [Ey [Eg [Ec [E [Hh ->]]]]]]]]]].
    cbv [ws balanced bal_fuel combine seq map length firstn skipn Nat.div2 fst snd Nat.add repeat matches] in Hrest.
    destruct Hrest as [[[CP [-> [Bcp [_ Fcp]]]] [CM [-> [Bcm [_ Fcm]]]]] [[XB [-> [Bxb [_ Fxb]]]] [YB [-> [Byb [_ Fyb]]]]]].
    cbn [pden restv nth] in Fcp, Fcm, Fxb, Fyb.
    set (x := VPair (VPair (VPair (VPair core so_v) h)
                           (VPair (VPair ra rc) (rest (encode 8 CP) (encode 8 CM) (encode 8 XB) (encode 8 YB)
                                                      (VPair m1 (encode 8 X)))))
                    (VPair lam (VPair a1 a2))) in *.
    (* the base: (c_p, c_m) for -B, (c_m, c_p) for +B *)
    destruct (match kd with KAm => (CP, CM) | _ => (CM, CP) end) as [B0 B1] eqn:EB.
    assert (Eb : eval w (bqt kd) x = Some (VPair (encode 8 B0) (encode 8 B1)))
      by (destruct Hkd as [-> | ->]; injection EB as <- <-; reflexivity).
    assert (HB : 0 <= B0 <= KB /\ 0 <= B1 <= KB /\
                 fe B0 = fst (gbase kd cm cp) mod p /\ fe B1 = snd (gbase kd cm cp) mod p)
      by (destruct Hkd as [-> | ->]; injection EB as <- <-; cbn [gbase fst snd]; repeat split; first [assumption | lia]).
    destruct HB as [HB0 [HB1 [FB0 FB1]]].
    destruct (envA_ok w (bqt kd) (sval z r se so s v) (VPair core so_v) h ra rc _ _ _ _ m1 X
                      (VPair lam (VPair a1 a2)) _ Hrun Eb) as [Z1 [Z2 [ZT [Eenv [H1 [H2 [H3 [F1 [F2 F3]]]]]]]]].
    cbn [sval nth app run_any run_commit] in F1, F2, F3.
    fold x in Eenv. cbn [eval] in Eg. rewrite Eenv in Eg.
    (* the point: (X_B, -Y_B) or (X_B, Y_B) *)
    assert (Hy : matches (stepa_val z r se so cm cp kd s v lines k) y (APair (AWord KB (PVar 29)) (AWord KB (PVar 30)))).
    { destruct Hkd as [-> | ->].
      - assert (Ex : eval w (at_path [false; true; true; false; true; false] Iden) x = Some (encode 8 XB))
          by reflexivity.
        unfold qyt in Ey. cbn [eval] in Ey. rewrite Ex in Ey. clear E Eg.
        revert Ey. case_eq (eval w (mul_const_t (at_path [false; true; true; false; true; true] Iden) C1501) x);
          [intros nyb En Ey | intros _ Ey; discriminate]. injection Ey as <-.
        eapply neg_yb in En; [|reflexivity | exact Byb]. destruct En as [Y' [-> [HY' [HYw' HYf']]]].
        split.
        + exists XB. split; [reflexivity|]. split; [lia|]. split; [lia|].
          cbn [pden]. unfold stepa_val. rewrite Ha. cbn [nth app run_any run_commit step_point g2_neg fst snd].
          exact Fxb.
        + exists Y'. split; [reflexivity|]. split; [exact HY'|]. split; [exact HYw'|]. apply fe_eqp.
          cbn [pden]. unfold stepa_val. rewrite Ha. cbn [nth app run_any run_commit step_point g2_neg fst snd].
          rewrite HYf', <- neg_at_z. apply eqp_opp. rewrite Fyb. apply mod_eqp.
      - assert (Ex : eval w (at_path [false; true; true; false; true] Iden) x
                       = Some (VPair (encode 8 XB) (encode 8 YB))) by reflexivity.
        unfold qyt in Ey. rewrite Ex in Ey. injection Ey as <-.
        split.
        + exists XB. split; [reflexivity|]. split; [lia|]. split; [lia|].
          cbn [pden]. unfold stepa_val. rewrite Ha. cbn [nth app run_any run_commit step_point fst snd].
          exact Fxb.
        + exists YB. split; [reflexivity|]. split; [lia|]. split; [lia|].
          cbn [pden]. unfold stepa_val. rewrite Ha. cbn [nth app run_any run_commit step_point fst snd].
          exact Fyb. }
    destruct (step_wa_core k kd s rels se so core so_v ra rc lam a1 a2 y g c r1 l fin R X Z1 Z2 ZT B0 B1
                b0 b1 b2 b3 b4 b5 Hk Hc Ha Hw Hl Hfin Hfo HX H1 H2 H3 HB0 HB1 F1 F2 F3 FB0 FB1 Eg Hst Hrun Hy
                Hleaf (Hd _ _ Ec) E) as [slope [crel [Hrels [HL HS]]]].
    exists slope, crel, r1, h'. split; [exact Hrels|]. split; [exact Hh|]. split; [reflexivity|].
    split; [exact HL | exact HS].
  Qed.
End Step.
