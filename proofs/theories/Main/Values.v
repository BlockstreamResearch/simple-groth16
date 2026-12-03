(** * The witness's values and the program's line constants
    [LINES]: each step's line constants, read off the program: its constant (the shared steps' [d], the own steps'
    inside the body) is 4 words below p, the line's (c3, c4) in Montgomery form ([wentry]).  [values_of]: the
    values that [Relations] takes, from the witness: lambda and a are the field elements of the leaves' words, the
    window entries those of the tables at X's bytes; -A, B, C, a_c, tau are parameters (from [setup]).
    [leaves_typed]: each leaf has its declared type, a tree of 256-bit words (Simplicity's type check; the model
    is untyped).  [leaf_ok_all], [wleaf_gen]: so the step lemmas' premises hold; [main_steps_ok]: every step
    keeps the invariant, and [main_loop_ok]: a run of the loop that succeeds ends in [Relations]' state. *)
From Stdlib Require Import ZArith List Bool Lia.
From Groth16 Require Import Simplicity.Value Simplicity.Term Simplicity.Layout Arith.Constants Arith.Blocks.
From Groth16 Require Import Cert.Zp Cert.IR Pairing.Bounds Pairing.Relations Pairing.Bridge.
From Groth16 Require Import Generated.MainLoop Generated.MainSteps Functions.StepD Functions.StepA.
From Groth16 Require Import Main.Steps Main.Loop Main.StepOk Main.LoopInv Main.Windows Main.WinStep Main.WinSteps.
From Groth16 Require Import Main.WinStepF Main.WinLoop.
Import ListNotations.
Open Scope Z_scope.

(** ** The line constants *)

Definition lconst (s : lstep) : term := match s with LShared _ d _ => d | LOwn _ b => win_d b end.
Definition LCONSTS := Eval cbv [map lconst main_loop win_d body_of n2502 n3702 n4900 n6109 n7313 n8799 n10848]
  in map lconst main_loop.
Definition cval (t : term) : Z := match t with Comp Unit (Const 10 x) => x | _ => 0 end.
Definition LINEXS := Eval vm_compute in map cval LCONSTS.
Definition LINES : list (fp2 * fp2) := map wentry LINEXS.

Lemma lconsts_eq : map lconst main_loop = LCONSTS. Proof. reflexivity. Qed.
Lemma lconsts_shape : Forall2 (fun d x => d = Comp Unit (Const 10 x)) LCONSTS LINEXS.
Proof. repeat (constructor; [reflexivity|]). constructor. Qed.
Lemma linexs_ok : forallb (fun x => forallb (fun y => y <=? p - 1) (words4 x)) LINEXS = true.
Proof. vm_compute. reflexivity. Qed.

Lemma length_LCONSTS : length LCONSTS = 88%nat. Proof. reflexivity. Qed.
Lemma length_LINEXS : length LINEXS = 88%nat. Proof. reflexivity. Qed.

Lemma step_const n : (n < 88)%nat -> lconst (nth n main_loop (LOwn Unit Unit)) = Comp Unit (Const 10 (nth n LINEXS 0)).
Proof.
  intros Hn. rewrite <- map_nth, lconsts_eq.
  rewrite nth_indep with (d' := Unit) by (rewrite length_LCONSTS; exact Hn).
  exact (Forall2_nth' _ _ _ Unit 0 lconsts_shape n ltac:(rewrite length_LCONSTS; exact Hn)).
Qed.

Lemma line_words_le n : (n < 88)%nat -> forall i, nth i (words4 (nth n LINEXS 0)) 0 <= p - 1.
Proof.
  intros Hn i. pose proof linexs_ok as H. rewrite forallb_forall in H.
  specialize (H _ (nth_In LINEXS 0 ltac:(rewrite length_LINEXS; exact Hn))). rewrite forallb_forall in H.
  destruct (nth_in_or_default i (words4 (nth n LINEXS 0)) 0) as [Hin | ->].
  - apply Z.leb_le, H, Hin.
  - vm_compute. congruence.
Qed.

Lemma nth_lines n d : (n < 88)%nat -> nth n LINES d = wentry (nth n LINEXS 0).
Proof.
  intros Hn. rewrite nth_indep with (d' := wentry 0) by (unfold LINES; rewrite length_map, length_LINEXS; exact Hn).
  apply map_nth.
Qed.

Lemma nth_map_fe l i : nth i (map fe l) 0 = fe (nth i l 0).
Proof. exact (map_nth fe l 0 i). Qed.

(** A step's constant, read under a valuation that has its line's words at o .. o + 3. *)
Lemma line_matches rho o x L :
  (forall i, nth i (words4 x) 0 <= p - 1) ->
  (forall i, (i < 4)%nat -> rho (o + i)%nat = nth i (line_words L) 0) -> L = wentry x ->
  matches rho (encode 10 x) (ws (repeat (p - 1) 4) o).
Proof.
  intros Hx Hr ->. rewrite encode10.
  pose proof (Hx 0%nat). pose proof (Hx 1%nat). pose proof (Hx 2%nat). pose proof (Hx 3%nat).
  pose proof (words4_range x 0). pose proof (words4_range x 1). pose proof (words4_range x 2).
  pose proof (words4_range x 3).
  pose proof (Hr 0%nat ltac:(lia)). pose proof (Hr 1%nat ltac:(lia)). pose proof (Hr 2%nat ltac:(lia)).
  pose proof (Hr 3%nat ltac:(lia)).
  cbv [ws balanced bal_fuel combine seq map length firstn skipn Nat.div2 fst snd repeat matches mword].
  cbn [pden line_words wentry nth fst snd] in *.
  repeat match goal with |- _ /\ _ => split end;
    match goal with |- exists X, encode 8 ?Y = _ /\ _ => exists Y end;
    (split; [reflexivity|]); (split; [lia|]); (split; [lia|]);
    match goal with H : rho ?j = _ |- context [rho ?j] => rewrite H end;
    rewrite nth_map_fe, Z.mod_small by apply fe_range; reflexivity.
Qed.

(** ** The values *)

Definition lwit (s : lstep) : term := match s with LShared wn _ _ => wn | LOwn wn _ => wn end.
Definition leafv (w : env) (n : nat) : option value := eval w (lwit (nth n main_loop (LOwn Unit Unit))) VUnit.
Definition dec (x : value) : Z := match decode 8 x with Some y => y | None => 0 end.

Definition lam_of (c : bool) (o : option value) : fp2 :=
  if c then match o with Some (VPair (VPair x0 x1) _) => (fe (dec x0), fe (dec x1)) | _ => (0, 0) end
  else match o with Some (VPair x0 x1) => (fe (dec x0), fe (dec x1)) | _ => (0, 0) end.
Definition a_of (c : bool) (o : option value) : list Z :=
  if c then
    match o with
    | Some (VPair _ (VPair (VPair (VPair a0 a1) (VPair a2 a3)) (VPair a4 a5))) => map (fun x => fe (dec x)) [a0; a1; a2; a3; a4; a5]
    | _ => []
    end
  else [].

Definition wins_at (X : Z) (n : nat) : list (fp2 * fp2) :=
  match n with
  | 39 => wins_of l39 X | 46 => wins_of l46 X | 52 => wins_of l52 X | 67 => wins_of l67 X
  | 76 => wins_of l76 X | 86 => wins_of l86 X | 87 => wins_of l87 X | _ => []
  end%nat.
Definition win_of (X : Z) (n : nat) : list (fp2 * fp2) :=
  match nth n main_loop (LOwn Unit Unit) with LOwn _ _ => wins_at X n | LShared _ _ _ => [] end.

Definition values_of (P : Z * Z) (B : g2pt) (C : Z * Z) (ac tau : list Z) (w : env) (X : Z) : values := {|
  vP := P; vB := B; vC := C; vac := ac;
  vlam := map (fun n => lam_of (nth n COMMIT false) (leafv w n)) (seq 0 88);
  va := map (fun n => a_of (nth n COMMIT false) (leafv w n)) (seq 0 88);
  vwin := map (win_of X) (seq 0 88);
  vtau := tau |}.

Lemma nth_seq_map {A} (f : nat -> A) d n : (n < 88)%nat -> nth n (map f (seq 0 88)) d = f n.
Proof.
  intros Hn. rewrite nth_indep with (d' := f 0%nat) by (rewrite length_map, length_seq; lia).
  rewrite map_nth, seq_nth by lia. reflexivity.
Qed.

(** The witness's leaves have their declared types: (lambda, a) or lambda, as words. *)
Definition wb (y : Z) : Prop := 0 <= y < 2 ^ 256.
Definition leaf_typed (c : bool) (l : value) : Prop :=
  if c then
    exists L0 L1 A0 A1 A2 A3 A4 A5, wb L0 /\ wb L1 /\ wb A0 /\ wb A1 /\ wb A2 /\ wb A3 /\ wb A4 /\ wb A5 /\
      l = VPair (VPair (encode 8 L0) (encode 8 L1))
                (VPair (VPair (VPair (encode 8 A0) (encode 8 A1)) (VPair (encode 8 A2) (encode 8 A3)))
                       (VPair (encode 8 A4) (encode 8 A5)))
  else exists L0 L1, wb L0 /\ wb L1 /\ l = VPair (encode 8 L0) (encode 8 L1).
Definition leaves_typed (w : env) : Prop :=
  forall n, (n < 88)%nat -> exists l, leafv w n = Some l /\ leaf_typed (nth n COMMIT false) l.

Lemma dec_encode y : wb y -> dec (encode 8 y) = y.
Proof. intros H. unfold dec. rewrite decode_encode_small; [reflexivity | exact H]. Qed.

(** A committed leaf, read under a valuation with lambda at o, o + 1 and a at o + 2 .. o + 7. *)
Lemma leafc_matches rho o L0 L1 A0 A1 A2 A3 A4 A5 :
  wb L0 -> wb L1 -> wb A0 -> wb A1 -> wb A2 -> wb A3 -> wb A4 -> wb A5 ->
  rho o = fe L0 -> rho (o + 1)%nat = fe L1 ->
  rho (o + 2)%nat = fe A0 -> rho (o + 3)%nat = fe A1 -> rho (o + 4)%nat = fe A2 -> rho (o + 5)%nat = fe A3 ->
  rho (o + 6)%nat = fe A4 -> rho (o + 7)%nat = fe A5 ->
  matches rho (VPair (VPair (encode 8 L0) (encode 8 L1))
                     (VPair (VPair (VPair (encode 8 A0) (encode 8 A1)) (VPair (encode 8 A2) (encode 8 A3)))
                            (VPair (encode 8 A4) (encode 8 A5))))
          (APair (ws [2 ^ 256 - 1; 2 ^ 256 - 1] o) (APair (ws (repeat (2 ^ 256 - 1) 4) (o + 2)) (ws (repeat (2 ^ 256 - 1) 2) (o + 6)))).
Proof.
  unfold wb. intros. cbv [ws balanced bal_fuel combine seq map length firstn skipn Nat.div2 fst snd repeat matches mword].
  cbn [pden]. rewrite !Nat.add_0_r, <- !Nat.add_assoc. cbn [Nat.add].
  repeat match goal with |- _ /\ _ => split end;
    match goal with |- exists X, encode 8 ?Y = _ /\ _ => exists Y end;
    (split; [reflexivity|]); (split; [lia|]); (split; [lia|]);
    match goal with H : rho ?j = _ |- context [rho ?j] => rewrite H end;
    rewrite Z.mod_small by apply fe_range; reflexivity.
Qed.

Lemma leafd_matches rho o L0 L1 :
  wb L0 -> wb L1 -> rho o = fe L0 -> rho (o + 1)%nat = fe L1 ->
  matches rho (VPair (encode 8 L0) (encode 8 L1)) (ws [2 ^ 256 - 1; 2 ^ 256 - 1] o).
Proof.
  unfold wb. intros. cbv [ws balanced bal_fuel combine seq map length firstn skipn Nat.div2 fst snd matches mword].
  cbn [pden]. rewrite !Nat.add_0_r.
  repeat match goal with |- _ /\ _ => split end;
    match goal with |- exists X, encode 8 ?Y = _ /\ _ => exists Y end;
    (split; [reflexivity|]); (split; [lia|]); (split; [lia|]);
    match goal with H : rho ?j = _ |- context [rho ?j] => rewrite H end;
    rewrite Z.mod_small by apply fe_range; reflexivity.
Qed.

(** ** The shared steps' leaves and constants *)

Section Leaves.
  Variables (w : env) (z r : Z) (P : Z * Z) (B : g2pt) (C : Z * Z) (ac tau : list Z) (X cm cp : Z).
  Let v := values_of P B C ac tau w X.

  Lemma leaf_vals n l :
    (n < 88)%nat -> leafv w n = Some l -> leaf_typed (nth n COMMIT false) l ->
    if nth n COMMIT false then
      exists L0 L1 A0 A1 A2 A3 A4 A5, wb L0 /\ wb L1 /\ wb A0 /\ wb A1 /\ wb A2 /\ wb A3 /\ wb A4 /\ wb A5 /\
        l = VPair (VPair (encode 8 L0) (encode 8 L1))
                  (VPair (VPair (VPair (encode 8 A0) (encode 8 A1)) (VPair (encode 8 A2) (encode 8 A3)))
                         (VPair (encode 8 A4) (encode 8 A5))) /\
        nth n (vlam v) (0, 0) = (fe L0, fe L1) /\ nth n (va v) [] = [fe A0; fe A1; fe A2; fe A3; fe A4; fe A5]
    else exists L0 L1, wb L0 /\ wb L1 /\ l = VPair (encode 8 L0) (encode 8 L1) /\ nth n (vlam v) (0, 0) = (fe L0, fe L1).
  Proof.
    intros Hn Hl Hty. unfold v, values_of. cbn [vlam va]. rewrite !nth_seq_map by exact Hn. rewrite Hl.
    destruct (nth n COMMIT false); cbn [leaf_typed] in Hty.
    - destruct Hty as (L0 & L1 & A0 & A1 & A2 & A3 & A4 & A5 & H0 & H1 & H2 & H3 & H4 & H5 & H6 & H7 & ->).
      exists L0, L1, A0, A1, A2, A3, A4, A5. repeat (split; [assumption|]). split; [reflexivity|].
      cbn [lam_of a_of map]. rewrite !dec_encode by assumption. split; reflexivity.
    - destruct Hty as (L0 & L1 & H0 & H1 & ->). exists L0, L1. repeat (split; [assumption|]). split; [reflexivity|].
      cbn [lam_of]. rewrite !dec_encode by assumption. reflexivity.
  Qed.

  Theorem leaf_ok_all : leaves_typed w -> forall n, (n < 88)%nat -> leaf_ok w z r v LINES cm cp n.
  Proof.
    intros Ht n Hn wn d b l c En El Ec.
    assert (Hl : leafv w n = Some l) by (unfold leafv; rewrite En; exact El).
    destruct (Ht n Hn) as [l' [Hl' Hty]]. rewrite Hl in Hl'. injection Hl' as <-.
    pose proof (step_const n Hn) as Ed. rewrite En in Ed. cbn [lconst] in Ed. subst d.
    cbn [eval] in Ec. injection Ec as <-.
    pose proof (line_words_le n Hn) as Hx. pose proof (nth_lines n ((0, 0), (0, 0)) Hn) as HL.
    split.
    { unfold v, values_of. cbn [vwin]. rewrite nth_seq_map by exact Hn. unfold win_of. rewrite En. reflexivity. }
    pose proof (leaf_vals n l Hn Hl Hty) as Hv.
    destruct (nth n COMMIT false).
    - destruct Hv as (L0 & L1 & A0 & A1 & A2 & A3 & A4 & A5 & H0 & H1 & H2 & H3 & H4 & H5 & H6 & H7 & -> & Hlam & Ha).
      exists (VPair (encode 8 L0) (encode 8 L1)), (VPair (VPair (encode 8 A0) (encode 8 A1)) (VPair (encode 8 A2) (encode 8 A3))),
        (VPair (encode 8 A4) (encode 8 A5)), (fe A0), (fe A1), (fe A2), (fe A3), (fe A4), (fe A5).
      split; [reflexivity|]. split; [exact Ha|]. intros se so s.
      destruct (nth n STEPS KD);
        (split;
         [ apply (leafc_matches _ 21); try assumption; unfold stepdc_val, stepa_val; rewrite Hlam, Ha; reflexivity
         | apply (line_matches _ _ _ (nth n LINES ((0, 0), (0, 0)))); [exact Hx| |exact HL]; intros i Hi;
           unfold stepdc_val, stepa_val; rewrite Hlam, Ha; generalize (nth n LINES ((0, 0), (0, 0))); intros L;
           do 4 (destruct i as [|i]; [reflexivity|]); lia ]).
    - destruct Hv as (L0 & L1 & H0 & H1 & -> & Hlam). intros se s. split.
      + apply (leafd_matches _ 14); try assumption; unfold stepd_val; rewrite Hlam; reflexivity.
      + apply (line_matches _ _ _ (nth n LINES ((0, 0), (0, 0)))); [exact Hx| |exact HL]. intros i Hi.
        unfold stepd_val. rewrite Hlam. generalize (nth n LINES ((0, 0), (0, 0))). intros L.
        do 4 (destruct i as [|i]; [reflexivity|]). lia.
  Qed.
  (** An own step's leaf and constant (inside its body), as [wleaf_ok] needs them. *)
  Lemma wleaf_gen k kd l d :
    (k < 88)%nat -> nth k COMMIT false = true -> d = Comp Unit (Const 10 (nth k LINEXS 0)) ->
    win_of X k = wins_of l X -> leaves_typed w -> wleaf_ok w z r v LINES cm cp X k kd l d.
  Proof.
    intros Hk Hc -> Hwin Ht wn b lf En El.
    assert (Hl : leafv w k = Some lf) by (unfold leafv; rewrite En; exact El).
    destruct (Ht k Hk) as [l' [Hl' Hty]]. rewrite Hl in Hl'. injection Hl' as <-.
    pose proof (line_words_le k Hk) as Hx. pose proof (nth_lines k ((0, 0), (0, 0)) Hk) as HL.
    split.
    { unfold v, values_of. cbn [vwin]. rewrite nth_seq_map by exact Hk. exact Hwin. }
    pose proof (leaf_vals k lf Hk Hl Hty) as Hv. rewrite Hc in Hv.
    destruct Hv as (L0 & L1 & A0 & A1 & A2 & A3 & A4 & A5 & H0 & H1 & H2 & H3 & H4 & H5 & H6 & H7 & -> & Hlam & Ha).
    exists (VPair (encode 8 L0) (encode 8 L1)), (VPair (VPair (encode 8 A0) (encode 8 A1)) (VPair (encode 8 A2) (encode 8 A3))),
      (VPair (encode 8 A4) (encode 8 A5)), (fe A0), (fe A1), (fe A2), (fe A3), (fe A4), (fe A5).
    split; [reflexivity|]. split; [exact Ha|]. intros se so s. split.
    - apply (leafc_matches _ 21); try assumption; unfold stepa_val; rewrite Hlam, Ha; reflexivity.
    - intros y c Ec. cbn [eval] in Ec. injection Ec as <-.
      apply (line_matches _ _ _ (nth k LINES ((0, 0), (0, 0)))); [exact Hx| |exact HL]. intros i Hi.
      unfold stepa_val. rewrite Hlam, Ha. generalize (nth k LINES ((0, 0), (0, 0))). intros L.
      do 4 (destruct i as [|i]; [reflexivity|]). lia.
  Qed.

  Ltac wl_tac := apply wleaf_gen; [lia | reflexivity | vm_compute; reflexivity | reflexivity | assumption].

  (** Every step keeps the invariant, with the witness's values and the program's lines. *)
  Theorem main_steps_ok m1 :
    leaves_typed w -> 0 <= X < 2 ^ 256 -> m1_ok z v m1 ->
    forall n, (n < 88)%nat -> step_ok w z r v LINES cm cp (VPair m1 (encode 8 X)) n.
  Proof.
    intros Ht HX Hm1. apply steps_ok; [exact (leaf_ok_all Ht) | exact HX | exact Hm1 | wl_tac ..].
  Qed.

  (** So a run of the loop that succeeds ends in [Relations]' state at z, with se and so its Horner sums. *)
  Theorem main_loop_ok m1 a S0 acc0 S :
    leaves_typed w -> 0 <= X < 2 ^ 256 -> m1_ok z v m1 ->
    eval w (Take (Take Iden)) a = Some S0 -> linv z r v cm cp (VPair m1 (encode 8 X)) acc0 S0 ->
    eval w main_loop_last a = Some S -> linv z r v cm cp (VPair m1 (encode 8 X)) (fold_left (pstep z r v LINES cm cp) ksteps acc0) S.
  Proof. intros Ht HX Hm1. apply loop_inv, (main_steps_ok m1 Ht HX Hm1). Qed.
End Leaves.
