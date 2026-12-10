(** * The steps with windows keep the loop's invariant: the five A± steps, and F1, F2
    run_rest's last part is [mo = VPair m1 (encode 8 X)]: X is the scalar whose digits select every window.
    [wleaf_ok k kd l d]: what own step k's leaf and line constants d give, and that its windows in [vwin] are
    the tables at X's digits (proven later, as [leaf_ok]).  [win_step_ok]: such a step keeps [linv], from
    [step_wa_ok]; [step39_ok] .. [step76_ok] are its instances with [WinSteps]' l, fin and R.  [win_step_okF],
    [step86_ok], [step87_ok]: the same for F1, F2, from [step_wf_ok]; F1 also needs m1 to be psi(B) ([m1_ok]). *)
From Stdlib Require Import ZArith List Lia.
From Common Require Import Simplicity.Value Simplicity.Term.
From BN254 Require Import Arith.Constants Arith.Blocks.
From BN254 Require Import Cert.Zp Cert.IR Pairing.Bounds Pairing.Relations Pairing.Bridge.
From BN254 Require Import Generated.Functions Functions.StepD Functions.StepA Generated.MainLoop Generated.MainSteps.
From BN254 Require Import Main.Steps Main.Loop Main.StepOk Main.LoopInv Main.Windows Main.WindowsF Main.WinStep Main.WinStepF Main.WinSteps.
Import ListNotations.
Open Scope Z_scope.

Section WinLoop.
  Variables (w : env) (z r : Z) (v : values) (lines : list (fp2 * fp2)) (cm cp : Z) (m1 : value) (X : Z).

  Definition wleaf_ok (k : nat) (kd : kind) (l : list (list bool * term)) (d : term) : Prop :=
    forall wn b lf, nth k main_loop (LOwn Unit Unit) = LOwn wn b -> eval w wn VUnit = Some lf ->
      nth k (vwin v) [] = wins_of l X /\
      exists lam a1 a2 b0 b1 b2 b3 b4 b5, lf = VPair lam (VPair a1 a2) /\
        nth k (va v) [] = [b0; b1; b2; b3; b4; b5] /\
        forall se so s,
          matches (stepa_val z r se so cm cp kd s v lines k) lf (step_leaf (2 ^ 256 - 1)) /\
          forall y c, eval w d y = Some c -> matches (stepa_val z r se so cm cp kd s v lines k) c (ws (repeat (p - 1) 4) 33).

  Theorem win_step_ok k kd wn l fin R d :
    nth k main_loop (LOwn Unit Unit) = LOwn wn (wbody (qyt kd) (Comp (envA (bqt kd)) (wfac l fin)) d) ->
    nth k STEPS KD = kd -> kd = KAm \/ kd = KAp -> nth k COMMIT false = true ->
    Forall wok l -> acheck fin (fin_in (length l)) = Some R -> fin_ok l R -> 0 <= X < 2 ^ 256 ->
    wleaf_ok k kd l d -> step_ok w z r v lines cm cp (VPair m1 (encode 8 X)) k.
  Proof.
    intros En Ek Hkd Hc Hl Hchk Hfo HX Hleaf [[s rels] [se so]] ht S S' Hinv Hev.
    rewrite En in Hev. cbn [step_eval] in Hev.
    destruct (eval w wn VUnit) as [lf|] eqn:El; [|discriminate Hev].
    assert (Hlv : leafv w k = Some lf) by (unfold leafv; rewrite En; exact El).
    destruct (Hleaf _ _ lf En El) as [Hw (lam & a1 & a2 & b0 & b1 & b2 & b3 & b4 & b5 & -> & Ha & Hlc)].
    unfold linv in Hinv. cbn [fst snd] in Hinv.
    destruct Hinv as (st & h & ra & rc & cpw & cmw & xbw & ybw & -> & -> & Hst & Hrun & Hrest).
    destruct (Hlc se so s) as [Hlf Hd].
    destruct (step_wa_ok w z r v lines COMMIT cm cp k kd s rels se so st h ra rc cpw cmw xbw ybw m1 X
                lam a1 a2 d S' b0 b1 b2 b3 b4 b5 l fin R Hkd Hc Ha Hw Hl Hchk Hfo HX Hst Hrun Hrest Hlf Hd Hev)
      as (slope & crel & st2 & h' & Hrels & Hh & -> & Hlo & Hst2).
    rewrite Ek, (pstep_two _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hrels Hc).
    split; [|intros _; eexists _, _; split; [exact Hlv | exact Hlo]].
    unfold linv. cbn [fst snd]. exists st2, h', ra, rc, cpw, cmw, xbw, ybw. split; [reflexivity|].
    split; [unfold tstep, tabs; cbn [fst]; rewrite Hlv, Hc; exact Hh|]. split; [exact Hst2|].
    split; [exact (run_keep _ _ _ _ _ _ _ _ _ _ Hrun) | exact Hrest].
  Qed.

  Ltac win_tac body ok chk fo :=
    intros; eapply win_step_ok;
    [ rewrite <- body; reflexivity | vm_compute; reflexivity | auto | reflexivity
    | exact ok | exact chk | exact fo | assumption | assumption ].

  Theorem step39_ok : 0 <= X < 2 ^ 256 -> wleaf_ok 39 KAm l39 d39 -> step_ok w z r v lines cm cp (VPair m1 (encode 8 X)) 39.
  Proof. win_tac body39 ok39 chk39 fin39_ok. Qed.
  Theorem step46_ok : 0 <= X < 2 ^ 256 -> wleaf_ok 46 KAm l46 d46 -> step_ok w z r v lines cm cp (VPair m1 (encode 8 X)) 46.
  Proof. win_tac body46 ok46 chk46 fin46_ok. Qed.
  Theorem step52_ok : 0 <= X < 2 ^ 256 -> wleaf_ok 52 KAm l52 d52 -> step_ok w z r v lines cm cp (VPair m1 (encode 8 X)) 52.
  Proof. win_tac body52 ok52 chk52 fin52_ok. Qed.
  Theorem step67_ok : 0 <= X < 2 ^ 256 -> wleaf_ok 67 KAp l67 d67 -> step_ok w z r v lines cm cp (VPair m1 (encode 8 X)) 67.
  Proof. win_tac body67 ok67 chk67 fin67_ok. Qed.
  Theorem step76_ok : 0 <= X < 2 ^ 256 -> wleaf_ok 76 KAm l76 d76 -> step_ok w z r v lines cm cp (VPair m1 (encode 8 X)) 76.
  Proof. win_tac body76 ok76 chk76 fin76_ok. Qed.
  Theorem win_step_okF k kd wn l fin R d :
    nth k main_loop (LOwn Unit Unit) = LOwn wn (wbody (qyF kd) (Comp envF (wfacF l fin)) d) ->
    nth k STEPS KD = kd -> kd = KF1 \/ kd = KF2 -> (kd = KF1 -> m1_ok z v m1) -> nth k COMMIT false = true ->
    Forall wok l -> acheck fin (fin_inF (length l)) = Some R -> fin_okF l R -> 0 <= X < 2 ^ 256 ->
    wleaf_ok k kd l d -> step_ok w z r v lines cm cp (VPair m1 (encode 8 X)) k.
  Proof.
    intros En Ek Hkd Hm1 Hc Hl Hchk Hfo HX Hleaf [[s rels] [se so]] ht S S' Hinv Hev.
    rewrite En in Hev. cbn [step_eval] in Hev.
    destruct (eval w wn VUnit) as [lf|] eqn:El; [|discriminate Hev].
    assert (Hlv : leafv w k = Some lf) by (unfold leafv; rewrite En; exact El).
    destruct (Hleaf _ _ lf En El) as [Hw (lam & a1 & a2 & b0 & b1 & b2 & b3 & b4 & b5 & -> & Ha & Hlc)].
    unfold linv in Hinv. cbn [fst snd] in Hinv.
    destruct Hinv as (st & h & ra & rc & cpw & cmw & xbw & ybw & -> & -> & Hst & Hrun & Hrest).
    destruct (Hlc se so s) as [Hlf Hd].
    destruct (step_wf_ok w z r v lines COMMIT cm cp k kd s rels se so st h ra rc cpw cmw xbw ybw m1 X
                lam a1 a2 d S' b0 b1 b2 b3 b4 b5 l fin R Hkd Hm1 Hc Ha Hw Hl Hchk Hfo HX Hst Hrun Hrest Hlf Hd Hev)
      as (slope & crel & st2 & h' & Hrels & Hh & -> & Hlo & Hst2).
    rewrite Ek, (pstep_two _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hrels Hc).
    split; [|intros _; eexists _, _; split; [exact Hlv | exact Hlo]].
    unfold linv. cbn [fst snd]. exists st2, h', ra, rc, cpw, cmw, xbw, ybw. split; [reflexivity|].
    split; [unfold tstep, tabs; cbn [fst]; rewrite Hlv, Hc; exact Hh|]. split; [exact Hst2|].
    split; [exact (run_keep _ _ _ _ _ _ _ _ _ _ Hrun) | exact Hrest].
  Qed.

  Theorem step86_ok : 0 <= X < 2 ^ 256 -> m1_ok z v m1 -> wleaf_ok 86 KF1 l86 d86 ->
    step_ok w z r v lines cm cp (VPair m1 (encode 8 X)) 86.
  Proof.
    intros HX Hm1 Hleaf. eapply win_step_okF;
      [ rewrite <- body86; reflexivity | vm_compute; reflexivity | auto | intros _; exact Hm1 | reflexivity
      | exact ok86 | exact chk86 | exact fin86_ok | exact HX | exact Hleaf ].
  Qed.
  Theorem step87_ok : 0 <= X < 2 ^ 256 -> wleaf_ok 87 KF2 l87 d87 ->
    step_ok w z r v lines cm cp (VPair m1 (encode 8 X)) 87.
  Proof.
    intros HX Hleaf. eapply win_step_okF;
      [ rewrite <- body87; reflexivity | vm_compute; reflexivity | auto | discriminate | reflexivity
      | exact ok87 | exact chk87 | exact fin87_ok | exact HX | exact Hleaf ].
  Qed.
  (** Every step keeps [linv]: [loop_inv]'s premise, given the leaves and constants. *)
  Lemma own_or_shared n : (n < 88)%nat ->
    n = 39%nat \/ n = 46%nat \/ n = 52%nat \/ n = 67%nat \/ n = 76%nat \/ n = 86%nat \/ n = 87%nat \/
    exists wn d b, nth n main_loop (LOwn Unit Unit) = LShared wn d b.
  Proof.
    intros Hn.
    do 88 (destruct n as [|n];
           [ first [ do 7 right; do 3 eexists; reflexivity
                   | left; reflexivity | right; left; reflexivity | do 2 right; left; reflexivity
                   | do 3 right; left; reflexivity | do 4 right; left; reflexivity
                   | do 5 right; left; reflexivity | do 6 right; left; reflexivity ] |]).
    lia.
  Qed.

  Theorem steps_ok :
    (forall n, (n < 88)%nat -> leaf_ok w z r v lines cm cp n) -> 0 <= X < 2 ^ 256 -> m1_ok z v m1 ->
    wleaf_ok 39 KAm l39 d39 -> wleaf_ok 46 KAm l46 d46 -> wleaf_ok 52 KAm l52 d52 -> wleaf_ok 67 KAp l67 d67 ->
    wleaf_ok 76 KAm l76 d76 -> wleaf_ok 86 KF1 l86 d86 -> wleaf_ok 87 KF2 l87 d87 ->
    forall n, (n < 88)%nat -> step_ok w z r v lines cm cp (VPair m1 (encode 8 X)) n.
  Proof.
    intros Hleaf HX Hm1 W39 W46 W52 W67 W76 W86 W87 n Hn.
    destruct (own_or_shared n Hn) as [-> | [-> | [-> | [-> | [-> | [-> | [-> | (wn & d & b & En)]]]]]]].
    - exact (step39_ok HX W39).
    - exact (step46_ok HX W46).
    - exact (step52_ok HX W52).
    - exact (step67_ok HX W67).
    - exact (step76_ok HX W76).
    - exact (step86_ok HX Hm1 W86).
    - exact (step87_ok HX W87).
    - exact (shared_step_ok w z r v lines cm cp _ n wn d b Hn En (Hleaf n Hn)).
  Qed.
End WinLoop.
