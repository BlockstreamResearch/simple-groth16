(** * [main]'s loop keeps its invariant, step by step

    [pstep] is [Relations.step] with the program's Horner sums: se gains the step's slope relation and so its
    committed value's, as [STEP_D_], [STEP_D] and [STEP_A] add them.  [linv acc S]: the loop state S is
    (((N, D, se, x, y), so), h), ((run_any, run_commit), run_rest)) with its words matching acc under [sval],
    and c_p, c_m, X_B, Y_B of run_rest under [restv]; run_rest's last part is mo, which no step changes; h is
    ht, the transcript so far: [tstep] absorbs step n's leaf ([sha64], or [sha_leaf] if it commits).

    [loop_inv]: if every step keeps [linv] ([step_ok]), a run of the loop that succeeds ends in a state
    matching [Relations]' fold over [STEPS], with h the transcript of all 88 leaves.  [shared_step_ok]: the 81 steps with a shared body keep it,
    given their leaf and line constants ([leaf_ok]: what the witness and the constants give, proven later). *)

From Stdlib Require Import ZArith List Lia.
From Common Require Import Simplicity.Value Simplicity.Term.
From BN254 Require Import Arith.Constants Arith.Blocks.
From BN254 Require Import Cert.Zp Cert.IR Pairing.Bounds Pairing.Relations Pairing.Bridge.
From BN254 Require Import Generated.Functions Functions.StepD Functions.StepA.
From BN254 Require Import Main.Steps Generated.MainLoop Generated.MainSteps Main.Loop Main.Bodies Main.StepOk.
Import ListNotations.
Open Scope Z_scope.

(** The loop's steps, numbered, as [Relations.relations] folds them. *)
Definition ksteps : list (nat * kind) := combine (seq 0 (length STEPS)) STEPS.

Definition obind (w : env) (o : option value) (s : lstep) : option value :=
  match o with Some st => step_eval w s st | None => None end.

Lemma obind_none w l : fold_left (obind w) l None = None.
Proof. induction l; cbn; auto. Qed.

Lemma firstn_snoc {A} (l : list A) n d : (n < length l)%nat -> firstn (S n) l = firstn n l ++ [nth n l d].
Proof.
  revert n; induction l as [|x l IH]; intros [|n] H; cbn in *; try lia; [destruct l; reflexivity|].
  rewrite IH by lia. reflexivity.
Qed.

Lemma skipn_len_app {A} (l m : list A) : skipn (length l) (l ++ m) = m.
Proof. induction l; cbn; auto. Qed.

Lemma Forall2_nth' {A B} (R : A -> B -> Prop) l l' da db :
  Forall2 R l l' -> forall n, (n < length l)%nat -> R (nth n l da) (nth n l' db).
Proof. induction 1 as [|x y l l' Hxy _ IH]; intros [|n] Hn; cbn in *; try lia; auto. apply IH. lia. Qed.

Lemma length_STEPS : length STEPS = 88%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma length_COMMIT : length COMMIT = 88%nat.
Proof. reflexivity. Qed.

Lemma length_main_loop : length main_loop = 88%nat.
Proof. reflexivity. Qed.

Lemma nth_ksteps n : (n < 88)%nat -> nth n ksteps (0%nat, KD) = (n, nth n STEPS KD).
Proof.
  intros Hn. unfold ksteps. rewrite combine_nth by (rewrite length_seq; reflexivity).
  rewrite seq_nth by (rewrite length_STEPS; exact Hn). reflexivity.
Qed.

(** Step n's leaf: its witness node's value. *)
Definition lwit (s : lstep) : term := match s with LShared wn _ _ => wn | LOwn wn _ => wn end.
Definition leafv (w : env) (n : nat) : option value := eval w (lwit (nth n main_loop (LOwn Unit Unit))) VUnit.

(** The transcript absorbs step n's leaf l: lambda, and a's two parts if step n commits. *)
Definition tabs (n : nat) (h l : value) : option value :=
  if nth n COMMIT false then match l with VPair lam (VPair a1 a2) => sha_leaf h lam a1 a2 | _ => None end
  else sha64 h l.

Definition tstep (w : env) (ht : option value) (ik : nat * kind) : option value :=
  match ht, leafv w (fst ik) with Some h, Some l => tabs (fst ik) h l | _, _ => None end.

(** Step n's committed words below 2^254, if it commits: its leaf matches [step_leaf F_HI] (lambda any words, a's
    6 words at most [F_HI]; under any valuation, only the bounds count), as [STEP_D]'s and [STEP_A]'s [TOP2] give. *)
Definition leaf_low (w : env) (n : nat) : Prop :=
  nth n COMMIT false = true -> exists l rho, leafv w n = Some l /\ matches rho l (step_leaf F_HI).

Section Loop.
  Variables (w : env) (z r : Z) (v : values) (lines : list (fp2 * fp2)) (cm cp : Z) (mo : value).

  Definition lacc : Type := (lstate (num_ring z) * list Z) * (Z * Z).

  Definition pstep (acc : lacc) (ik : nat * kind) : lacc :=
    let '(sr, (se, so)) := acc in
    let st' := step (num_ring z) v lines COMMIT cm cp sr ik in
    let nw := skipn (length (snd sr)) (snd st') in
    (st', (se * (r * r) + nth 0 nw 0, if nth (fst ik) COMMIT false then so * (r * r) + nth 1 nw 0 else so)).

  Definition linv (acc : lacc) (ht : option value) (S : value) : Prop :=
    let s := fst (fst acc) in let se := fst (snd acc) in let so := snd (snd acc) in
    exists st h ra rc cpw cmw xbw ybw,
      S = VPair (VPair st h) (VPair (VPair ra rc) (rest cpw cmw xbw ybw mo)) /\ ht = Some h /\
      matches (sval z r se so s v) st step_state /\
      matches (sval z r se so s v) (VPair ra rc) step_run /\
      matches (restv z cm cp v) (VPair (VPair cpw cmw) (VPair xbw ybw)) (ws [KB; KB; KB; KB] 0).

  Definition step_ok (n : nat) : Prop :=
    forall acc ht S S', linv acc ht S -> step_eval w (nth n main_loop (LOwn Unit Unit)) S = Some S' ->
      linv (pstep acc (n, nth n STEPS KD)) (tstep w ht (n, nth n STEPS KD)) S' /\ leaf_low w n.

  Theorem loop_inv a S0 acc0 ht0 S :
    (forall n, (n < 88)%nat -> step_ok n) ->
    eval w (Take (Take Iden)) a = Some S0 -> linv acc0 ht0 S0 ->
    eval w main_loop_last a = Some S ->
    linv (fold_left pstep ksteps acc0) (fold_left (tstep w) ksteps ht0) S /\ (forall n, (n < 88)%nat -> leaf_low w n).
  Proof.
    intros Hok H0 Hinv0 H. rewrite <- main_loop_term, (loop_eval _ _ _ main_loop_closed), H0 in H.
    change (fold_left (obind w) main_loop (Some S0) = Some S) in H.
    assert (Hn : forall n, (n <= 88)%nat -> forall S', fold_left (obind w) (firstn n main_loop) (Some S0) = Some S' ->
                   linv (fold_left pstep (firstn n ksteps) acc0) (fold_left (tstep w) (firstn n ksteps) ht0) S' /\
                   forall m, (m < n)%nat -> leaf_low w m).
    { induction n as [|n IH]; intros Hn S' HS.
      - cbn in HS |- *. injection HS as <-. split; [exact Hinv0 | intros; lia].
      - rewrite (firstn_snoc _ _ (LOwn Unit Unit)) in HS by (rewrite length_main_loop; lia).
        rewrite (firstn_snoc _ _ (0%nat, KD)) by (unfold ksteps; rewrite length_combine, length_seq, length_STEPS; lia).
        rewrite fold_left_app in HS. rewrite !fold_left_app. cbn [fold_left] in HS |- *.
        destruct (fold_left (obind w) (firstn n main_loop) (Some S0)) as [S1|] eqn:E1; [|discriminate HS].
        rewrite nth_ksteps by lia. destruct (IH ltac:(lia) S1 eq_refl) as [HI1 HI2].
        destruct (Hok n ltac:(lia) _ _ _ _ HI1 HS) as [Hl Hlow]. split; [exact Hl|].
        intros m Hm. destruct (Nat.eq_dec m n) as [->|]; [exact Hlow | apply HI2; lia]. }
    specialize (Hn 88%nat (le_n _) S).
    rewrite firstn_all2 in Hn by (rewrite length_main_loop; lia).
    rewrite firstn_all2 in Hn by (unfold ksteps; rewrite length_combine, length_seq, length_STEPS; lia).
    exact (Hn H).
  Qed.

  (** What step n's leaf l and line constants c give, if it has a shared body: no windows, and l and c
      matching under its function's valuation (with a's 6 values if it commits). *)
  Definition leaf_ok (n : nat) : Prop :=
    forall wn d b l c, nth n main_loop (LOwn Unit Unit) = LShared wn d b ->
      eval w wn VUnit = Some l -> eval w d VUnit = Some c ->
      nth n (vwin v) [] = [] /\
      if nth n COMMIT false then
        exists lam a1 a2 b0 b1 b2 b3 b4 b5, l = VPair lam (VPair a1 a2) /\
          nth n (va v) [] = [b0; b1; b2; b3; b4; b5] /\
          forall se so s,
            match nth n STEPS KD with
            | KD => matches (stepdc_val z r se so s v lines n) l (step_leaf (2 ^ 256 - 1)) /\
                    matches (stepdc_val z r se so s v lines n) c (ws (repeat (p - 1) 4) 29)
            | kd => matches (stepa_val z r se so cm cp kd s v lines n) l (step_leaf (2 ^ 256 - 1)) /\
                    matches (stepa_val z r se so cm cp kd s v lines n) c (ws (repeat (p - 1) 4) 33)
            end
      else forall se s, matches (stepd_val z r se s v lines n) l (ws [2 ^ 256 - 1; 2 ^ 256 - 1] 14) /\
                        matches (stepd_val z r se s v lines n) c (ws (repeat (p - 1) 4) 16).

  Lemma pstep_one s rels se so n kd slope :
    snd (step (num_ring z) v lines COMMIT cm cp (s, rels) (n, kd)) = rels ++ [slope] ->
    nth n COMMIT false = false ->
    pstep ((s, rels), (se, so)) (n, kd) = (step (num_ring z) v lines COMMIT cm cp (s, rels) (n, kd), (se * (r * r) + slope, so)).
  Proof. intros H Hc. unfold pstep. cbn [fst snd]. rewrite H, skipn_len_app, Hc. reflexivity. Qed.

  Lemma pstep_two s rels se so n kd slope crel :
    snd (step (num_ring z) v lines COMMIT cm cp (s, rels) (n, kd)) = rels ++ [slope; crel] ->
    nth n COMMIT false = true ->
    pstep ((s, rels), (se, so)) (n, kd)
      = (step (num_ring z) v lines COMMIT cm cp (s, rels) (n, kd), (se * (r * r) + slope, so * (r * r) + crel)).
  Proof. intros H Hc. unfold pstep. cbn [fst snd]. rewrite H, skipn_len_app, Hc. reflexivity. Qed.

  Theorem shared_step_ok n wn d b :
    (n < 88)%nat -> nth n main_loop (LOwn Unit Unit) = LShared wn d b -> leaf_ok n -> step_ok n.
  Proof.
    intros Hn En Hleaf [[s rels] [se so]] ht S S' Hinv Hev.
    pose proof (Forall2_nth' _ _ _ (LOwn Unit Unit) (KD, false) main_loop_kinds n
                  ltac:(rewrite length_main_loop; exact Hn)) as Hk.
    rewrite combine_nth in Hk by (rewrite length_STEPS, length_COMMIT; reflexivity).
    rewrite En in Hk, Hev. cbn [step_eval] in Hev.
    destruct (eval w wn VUnit) as [l|] eqn:El; [|discriminate Hev].
    destruct (eval w d VUnit) as [c|] eqn:Ec; [|discriminate Hev].
    destruct (Hleaf wn d b l c En El Ec) as [Hw Hlc].
    assert (Hlv : leafv w n = Some l) by (unfold leafv; rewrite En; exact El).
    unfold linv in Hinv. cbn [fst snd] in Hinv. destruct Hinv as (st & h & ra & rc & cpw & cmw & xbw & ybw & -> & -> & Hst & Hrun & Hrest).
    destruct (nth n STEPS KD) as [| | | |] eqn:Ek, (nth n COMMIT false) eqn:Ec'; cbn [step_kind_ok] in Hk;
      try contradiction; subst b.
    - (* KD, committed: n1523 *)
      destruct Hlc as (lam & a1 & a2 & b0 & b1 & b2 & b3 & b4 & b5 & -> & Ha & Hlc).
      destruct (Hlc se so s) as [Hl Hd].
      destruct (step_dc_ok w z r v lines COMMIT cm cp n s rels se so st h ra rc (rest cpw cmw xbw ybw mo)
                  lam a1 a2 c S' b0 b1 b2 b3 b4 b5 Ec' Hw Ha Hst Hrun Hl Hd Hev)
        as (slope & crel & st2 & h' & Hrels & Hh & -> & Hlo & Hst2).
      rewrite (pstep_two _ _ _ _ _ _ _ _ Hrels Ec').
      split; [|intros _; eexists _, _; split; [exact Hlv | exact Hlo]].
      unfold linv. cbn [fst snd]. exists st2, h', ra, rc, cpw, cmw, xbw, ybw. split; [reflexivity|].
      split; [unfold tstep, tabs; cbn [fst]; rewrite Hlv, Ec'; exact Hh|]. split; [exact Hst2|].
      split; [exact (run_keep _ _ _ _ _ _ _ _ _ _ Hrun) | exact Hrest].
    - (* KD, not committed: n1490 *)
      destruct (Hlc se s) as [Hl Hd].
      destruct (step_d_ok w z r v lines COMMIT cm cp n s rels se so st h ra rc (rest cpw cmw xbw ybw mo)
                  l c S' Ec' Hw Hst Hrun Hl Hd Hev) as (slope & st2 & h' & Hrels & Hh & -> & Hst2).
      rewrite (pstep_one _ _ _ _ _ _ _ Hrels Ec').
      split; [|intros Hc; rewrite Ec' in Hc; discriminate Hc].
      unfold linv. cbn [fst snd]. exists st2, h', ra, rc, cpw, cmw, xbw, ybw. split; [reflexivity|].
      split; [unfold tstep, tabs; cbn [fst]; rewrite Hlv, Ec'; exact Hh|]. split; [exact Hst2|].
      split; [exact (run_keep _ _ _ _ _ _ _ _ _ _ Hrun) | exact Hrest].
    - (* KAp: n1515 *)
      destruct Hlc as (lam & a1 & a2 & b0 & b1 & b2 & b3 & b4 & b5 & -> & Ha & Hlc).
      destruct (Hlc se so s) as [Hl Hd].
      destruct (step_ap_ok w z r v lines COMMIT cm cp n s rels se so st h ra rc cpw cmw xbw ybw mo
                  lam a1 a2 c S' b0 b1 b2 b3 b4 b5 Ec' Hw Ha Hst Hrun Hrest Hl Hd Hev)
        as (slope & crel & st2 & h' & Hrels & Hh & -> & Hlo & Hst2).
      rewrite (pstep_two _ _ _ _ _ _ _ _ Hrels Ec').
      split; [|intros _; eexists _, _; split; [exact Hlv | exact Hlo]].
      unfold linv. cbn [fst snd]. exists st2, h', ra, rc, cpw, cmw, xbw, ybw. split; [reflexivity|].
      split; [unfold tstep, tabs; cbn [fst]; rewrite Hlv, Ec'; exact Hh|]. split; [exact Hst2|].
      split; [exact (run_keep _ _ _ _ _ _ _ _ _ _ Hrun) | exact Hrest].
    - (* KAm: n1505 *)
      destruct Hlc as (lam & a1 & a2 & b0 & b1 & b2 & b3 & b4 & b5 & -> & Ha & Hlc).
      destruct (Hlc se so s) as [Hl Hd].
      destruct (step_am_ok w z r v lines COMMIT cm cp n s rels se so st h ra rc cpw cmw xbw ybw mo
                  lam a1 a2 c S' b0 b1 b2 b3 b4 b5 Ec' Hw Ha Hst Hrun Hrest Hl Hd Hev)
        as (slope & crel & st2 & h' & Hrels & Hh & -> & Hlo & Hst2).
      rewrite (pstep_two _ _ _ _ _ _ _ _ Hrels Ec').
      split; [|intros _; eexists _, _; split; [exact Hlv | exact Hlo]].
      unfold linv. cbn [fst snd]. exists st2, h', ra, rc, cpw, cmw, xbw, ybw. split; [reflexivity|].
      split; [unfold tstep, tabs; cbn [fst]; rewrite Hlv, Ec'; exact Hh|]. split; [exact Hst2|].
      split; [exact (run_keep _ _ _ _ _ _ _ _ _ _ Hrun) | exact Hrest].
  Qed.
End Loop.
