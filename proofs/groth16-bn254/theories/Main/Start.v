(** * The loop's start: setup's (st, run) at z

    [setup_sr_spec] gives setup's (st, run) as field expressions in the input's words (rho: the public input
    0, -A 1-2, B 3-6, C 7-8, a_c 9-14, r 15, z 16).  Here they are the values the loop's invariant [linv]
    wants at its start: N = c_m, D = c_p (from a_c at z), (x, y) = B, se = so = 0, the run values, c_p,
    c_m and B at z, and F1's m1 = psi(B) at z ([m1_ok]); with the transcript h of [n1488], [setup_linv]
    is [linv] at the loop's start.  [pairing.py: PairingCheck.setup]. *)

From Stdlib Require Import List ZArith Lia Setoid.
From Common Require Import Simplicity.Value Simplicity.Term Simplicity.Layout.
From BN254 Require Import Arith.Constants Arith.Blocks Cert.Zp Cert.IR.
From BN254 Require Import Pairing.Bounds Pairing.Relations Pairing.Bridge Functions.StepD Generated.MainSteps Generated.MainSetup.
From BN254 Require Import Main.Bodies Main.StepOk Main.LoopInv Main.WinStepF Main.Values Main.Setup Functions.Words.
Import ListNotations. Open Scope Z_scope.

(** [sr_out]'s parts: st, the run values, (c_p, c_m, x_B, y_B) and (m1, X). *)
Definition sr_st : aval := Eval vm_compute in match sr_out with APair a _ => a | _ => AUnit end.
Definition sr_run : aval := Eval vm_compute in match sr_out with APair _ (APair a _) => a | _ => AUnit end.
Definition sr_rest : aval := Eval vm_compute in match sr_out with APair _ (APair _ (APair a _)) => a | _ => AUnit end.
Definition sr_mo : aval := Eval vm_compute in match sr_out with APair _ (APair _ (APair _ a)) => a | _ => AUnit end.

Lemma sr_out_eq : sr_out = APair sr_st (APair sr_run (APair sr_rest sr_mo)).
Proof. vm_compute. reflexivity. Qed.

(** The loop's start at z: c_p, c_m from a_c (E(c) = c_p / c_m) and Relations' start state (B, c_m, c_p). *)
Definition start_cp (z : Z) (v : values) : Z := radd (num_ring z) (reven (num_ring z) (vac v)) (rX (num_ring z)).
Definition start_cm (z : Z) (v : values) : Z := rsub (num_ring z) (reven (num_ring z) (vac v)) (rX (num_ring z)).
Definition start_s0 (z : Z) (v : values) : lstate (num_ring z) :=
  {| lx := phi (num_ring z) (fst (vB v)); ly := phi (num_ring z) (snd (vB v)); lN := start_cm z v; lD := start_cp z v |}.

Section Start.
  Add Ring Zp : Zp_ring (setoid eqp_equiv Zp_ext, morphism Zp_morph, constants [Zcst]).
  Variables (rho : nat -> Z) (v : values).
  Hypothesis HP : vP v = (rho 1%nat, rho 2%nat).
  Hypothesis HB : vB v = ((rho 3%nat, rho 4%nat), (rho 5%nat, rho 6%nat)).
  Hypothesis HC : vC v = (rho 7%nat, rho 8%nat).
  Hypothesis Hac : vac v = [rho 9%nat; rho 10%nat; rho 11%nat; rho 12%nat; rho 13%nat; rho 14%nat].
  Let z := rho 16%nat. Let r := rho 15%nat.
  Let cp := start_cp z v. Let cm := start_cm z v. Let s0 := start_s0 z v.

  Lemma sr_st_ok : weaken_ok rho (sval z r 0 0 s0 v) sr_st step_state.
  Proof.
    unfold sr_st, step_state.
    cbv [ws balanced bal_fuel combine seq map length firstn skipn Nat.div2 fst snd Nat.add weaken_ok repeat].
    repeat match goal with |- _ /\ _ => split end.
    all: try (apply Z.leb_le; vm_compute; reflexivity).
    all: cbn [pden]; unfold sval; unfold s0, start_s0; cbn [nth app lN lD lx ly]; unfold cm, cp, start_cm, start_cp, z; rewrite ?HB, ?Hac;
         cbn [num_ring radd rsub rmul rk rX reven peval fold_right phi U X3 fst snd].
    all: repeat setoid_rewrite mod_eqp; ring.
  Qed.

  Lemma sr_run_ok : weaken_ok rho (sval z r 0 0 s0 v) sr_run step_run.
  Proof.
    unfold sr_run, step_run.
    cbv [ws balanced bal_fuel combine seq map length firstn skipn Nat.div2 fst snd Nat.add weaken_ok repeat].
    repeat match goal with |- _ /\ _ => split end.
    all: try (apply Z.leb_le; vm_compute; reflexivity).
    all: cbn [pden]; unfold sval; rewrite ?HP, ?HC; unfold run_any, run_commit, z, r; cbn [nth app fst snd].
    all: repeat setoid_rewrite mod_eqp; ring.
  Qed.

  Lemma sr_rest_ok : weaken_ok rho (restv z cm cp v) sr_rest (ws [KB; KB; KB; KB] 0).
  Proof.
    unfold sr_rest.
    cbv [ws balanced bal_fuel combine seq map length firstn skipn Nat.div2 fst snd Nat.add weaken_ok repeat].
    repeat match goal with |- _ /\ _ => split end.
    all: try (apply Z.leb_le; vm_compute; reflexivity).
    all: cbn [pden]; unfold restv; cbn [nth]; unfold cm, cp, start_cm, start_cp, z; rewrite ?HB, ?Hac;
         cbn [num_ring radd rsub rmul rk rX reven peval fold_right fst snd]; unfold at_z; cbn [fst snd].
    all: repeat setoid_rewrite mod_eqp; ring.
  Qed.

  (** F1's point psi(B) at z, and the public input word. *)
  Definition m1_val : nat -> Z :=
    fun j => nth j [at_z z (fst (step_point (vB v) KF1)); at_z z (snd (step_point (vB v) KF1)); rho 0%nat] 0.
  Definition m1_av : aval := APair (APair (AWord KB (PVar 0)) (AWord KB (PVar 1))) (AWord W256 (PVar 2)).

  Lemma sr_mo_ok : weaken_ok rho m1_val sr_mo m1_av.
  Proof.
    unfold sr_mo, m1_av. cbv [weaken_ok].
    repeat match goal with |- _ /\ _ => split end.
    all: try (apply Z.leb_le; vm_compute; reflexivity).
    all: cbn [pden]; unfold m1_val; cbn [nth]; rewrite ?HB; unfold z.
    all: cbn [step_point g2_frobenius fst snd]; unfold at_z, f2mul, f2conj, FROB1_2, FROB1_3; cbv [fst snd].
    all: repeat setoid_rewrite mod_eqp; ring.
  Qed.
End Start.

(** A run of the setup that succeeds, on an input matching [sr_in]: the loop starts in [linv], for any values v
    with the input's -A, B, C and a_c, with Relations' start state at z, se = so = 0, h the transcript of
    [n1488], m1 = psi(B) at z and X the public input's word. *)
Theorem setup_linv rho w x a :
  matches rho x sr_in -> eval w main_setup x = Some a ->
  exists S0 h m1 X,
    eval w (Take (Take Iden)) a = Some S0 /\ eval w n1488 x = Some h /\ 0 <= X < 2 ^ 256 /\ fe X = rho 0%nat mod p /\
    forall v, vP v = (rho 1%nat, rho 2%nat) -> vB v = ((rho 3%nat, rho 4%nat), (rho 5%nat, rho 6%nat)) ->
      vC v = (rho 7%nat, rho 8%nat) -> vac v = [rho 9%nat; rho 10%nat; rho 11%nat; rho 12%nat; rho 13%nat; rho 14%nat] ->
      let z := rho 16%nat in
      m1_ok z v m1 /\
      linv z (rho 15%nat) v (start_cm z v) (start_cp z v) (VPair m1 (encode 8 X)) ((start_s0 z v, []), (0, 0)) (Some h) S0.
Proof.
  intros Hm Ha. destruct (setup_start w x a Ha) as (ac' & st & run & en & h & _ & _ & Hc & Hh & Ht).
  pose proof (setup_sr_spec rho w x _ Hm (setup_sr_ok w x st run en Hc)) as HR.
  rewrite sr_out_eq in HR.
  destruct run as [| | | run1 [| | | rest1 mo]]; cbn [matches] in HR; try tauto.
  destruct HR as [Hst [Hrun [Hrest Hmo]]].
  destruct run1 as [| | | ra rc]; [contradiction Hrun ..|].
  destruct rest1 as [| | | [| | | cpw cmw] [| | | xbw ybw]]; cbv [sr_rest matches] in Hrest; try tauto.
  destruct mo as [| | | [| | | x1 y1] xw]; cbv [sr_mo matches] in Hmo; try tauto.
  destruct Hmo as [[[X1 HX1] [Y1 HY1]] [X HX]].
  destruct HX as [-> [HX [HX' HfX]]].
  exists (VPair (VPair st h) (VPair (VPair ra rc) (rest cpw cmw xbw ybw (VPair (VPair x1 y1) (encode 8 X))))),
    h, (VPair x1 y1), X.
  split; [exact Ht|]. split; [exact Hh|]. split; [lia|]. split; [exact HfX|].
  intros v HP HB HC Hac z.
  assert (Hmo : matches rho (VPair (VPair x1 y1) (encode 8 X)) sr_mo)
    by (cbv [sr_mo matches]; split; [split; [exists X1; exact HX1 | exists Y1; exact HY1] | exists X; split; [reflexivity|]; split; [exact HX|]; split; [exact HX' | exact HfX]]).
  apply (fun H => matches_weaken _ _ _ _ _ H (sr_mo_ok rho v HB)) in Hmo.
  cbv [m1_av matches] in Hmo. destruct Hmo as [[[X1' HX1'] [Y1' HY1']] _].
  destruct HX1' as [-> [HX1' [_ HfX1]]]. destruct HY1' as [-> [HY1' [_ HfY1]]].
  split; [exists X1', Y1'; split; [reflexivity|]; split; [exact HX1'|]; split; [exact HY1'|]; split; [exact HfX1 | exact HfY1]|].
  unfold linv; cbn [fst snd]. exists st, h, ra, rc, cpw, cmw, xbw, ybw.
  split; [reflexivity|]. split; [reflexivity|].
  split; [exact (matches_weaken _ _ _ _ _ Hst (sr_st_ok rho v HB Hac))|].
  split; [exact (matches_weaken _ _ _ _ _ Hrun (sr_run_ok rho v HP HC))|].
  exact (matches_weaken rho _ sr_rest _ (VPair (VPair cpw cmw) (VPair xbw ybw)) Hrest (sr_rest_ok rho v HB Hac)).
Qed.

(** Where a run of setup then the loop ends: [linv] after the 88 steps at z, with se and so the Horner sums
    ([horner_loop]), for the witness's values ([values_of]) with the input's -A, B, C, a_c and X the public
    input's word; h the transcript after the leaves, from [n1488]'s. *)
Definition loop_end (rho : nat -> Z) (tau : list Z) (w : env) (x S : value) : Prop :=
  let P := (rho 1%nat, rho 2%nat) in let B := ((rho 3%nat, rho 4%nat), (rho 5%nat, rho 6%nat)) in
  let C := (rho 7%nat, rho 8%nat) in let ac := [rho 9%nat; rho 10%nat; rho 11%nat; rho 12%nat; rho 13%nat; rho 14%nat] in
  exists h m1 X,
    eval w n1488 x = Some h /\ 0 <= X < 2 ^ 256 /\ fe X = rho 0%nat mod p /\
    let v := values_of P B C ac tau w X in let z := rho 16%nat in
    m1_ok z v m1 /\
    linv z (rho 15%nat) v (start_cm z v) (start_cp z v) (VPair m1 (encode 8 X))
      (fold_left (pstep z (rho 15%nat) v LINES (start_cm z v) (start_cp z v)) ksteps ((start_s0 z v, []), (0, 0)))
      (fold_left (tstep w) ksteps (Some h)) S /\
    (forall n, (n < 88)%nat -> leaf_low w n).

(** A run of setup, then of the loop from setup's output a, that succeeds ends there. *)
Corollary setup_loop_ok rho tau w x a S :
  leaves_typed w -> matches rho x sr_in -> eval w main_setup x = Some a -> eval w main_loop_last a = Some S ->
  loop_end rho tau w x S.
Proof.
  intros Ht Hm Ha HS. unfold loop_end. cbv zeta.
  destruct (setup_linv rho w x a Hm Ha) as (S0 & h & m1 & X & H0 & Hh & HX & HfX & Hv).
  destruct (Hv (values_of _ _ _ _ tau w X) eq_refl eq_refl eq_refl eq_refl) as [Hm1 Hl].
  exists h, m1, X. split; [exact Hh|]. split; [exact HX|]. split; [exact HfX|]. split; [exact Hm1|].
  exact (main_loop_ok w _ _ _ _ _ _ tau X _ _ m1 a S0 _ _ S Ht HX Hm1 H0 Hl HS).
Qed.

(** ** main's input from its words

    x = (public input, ((the 8 point words, a_c's 6), (r, z))), 17 words W 0 .. W 16 packed as [sr_in] reads
    them; each a 256-bit word (the input's type: the model is untyped), and rho i = [fe] (W i). *)
Definition w2 (W : nat -> Z) (i : nat) : value := VPair (encode 8 (W i)) (encode 8 (W (S i))).
Definition input_of (W : nat -> Z) : value :=
  VPair (encode 8 (W 0%nat))
    (VPair (VPair (VPair (VPair (w2 W 1) (w2 W 3)) (VPair (w2 W 5) (w2 W 7)))
                  (VPair (VPair (w2 W 9) (w2 W 11)) (w2 W 13)))
           (w2 W 15)).
Definition words_ok (W : nat -> Z) : Prop := forall i, (i < 17)%nat -> 0 <= W i < 2 ^ 256.

Lemma word_mword W i hi :
  0 <= W i <= hi -> W i < 2 ^ 256 -> mword (fun j => fe (W j)) (encode 8 (W i)) hi (PVar i) (W i).
Proof.
  intros Hb Hw. split; [reflexivity|]. split; [exact Hb|]. split; [exact Hw|].
  cbn [pden]. rewrite Z.mod_small by apply fe_range. reflexivity.
Qed.

(** If a_c's words are below 2^254 (as [TOP2] checks), the input matches [sr_in]. *)
Lemma input_matches W :
  words_ok W -> Forall (fun y => y < 2 ^ 254) [W 9%nat; W 10%nat; W 11%nat; W 12%nat; W 13%nat; W 14%nat] ->
  matches (fun i => fe (W i)) (input_of W) sr_in.
Proof.
  intros HW Hac. repeat rewrite Forall_cons_iff in Hac. destruct Hac as (H9 & H10 & H11 & H12 & H13 & H14 & _).
  assert (Hw : forall i, (i < 17)%nat -> exists X, mword (fun j => fe (W j)) (encode 8 (W i)) W256 (PVar i) X).
  { intros i Hi. exists (W i). specialize (HW i Hi). apply word_mword; unfold W256; lia. }
  assert (Ha : forall i, (9 <= i < 15)%nat -> W i < 2 ^ 254 ->
                 exists X, mword (fun j => fe (W j)) (encode 8 (W i)) F_HI (PVar i) X).
  { intros i Hi Hl. exists (W i). specialize (HW i ltac:(lia)). apply word_mword; unfold F_HI; lia. }
  unfold input_of, w2, sr_in.
  cbv [ws balanced bal_fuel combine seq map length firstn skipn Nat.div2 fst snd Nat.add repeat matches].
  repeat match goal with |- _ /\ _ => split end;
    first [ apply Ha; [lia | assumption] | apply Hw; lia ].
Qed.

(** So a run of main's setup and loop on its words that succeeds ends in [loop_end], a_c checked by [TOP2]. *)
Theorem main_start_ok W tau w a S :
  words_ok W -> leaves_typed w ->
  eval w main_setup (input_of W) = Some a -> eval w main_loop_last a = Some S ->
  loop_end (fun i => fe (W i)) tau w (input_of W) S.
Proof.
  intros HW Ht Ha HS. apply (setup_loop_ok _ tau w _ a S Ht); [|exact Ha|exact HS].
  apply input_matches; [exact HW|].
  destruct (setup_start w _ a Ha) as (ac & _ & _ & _ & _ & Hac & Htop & _).
  cbn [input_of] in Hac. subst ac. unfold w2 in Htop.
  apply (TOP2_correct w); [|exact Htop].
  repeat apply Forall_cons; try apply Forall_nil; apply HW; lia.
Qed.
