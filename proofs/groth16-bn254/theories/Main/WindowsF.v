(** * The window factors of [main]'s Frobenius steps F1, F2

    As [Windows] for the A± steps, but F1 and F2 add no E(c^-+1): their environment is ((X, z), (z^2, zeta)),
    one level less deep.  So the byte's path, T6's arguments, kappa's operand and [fin]'s input move; the
    tables, [T6], [wok], [t6pair], [gabs] and [t6_wf] are [Windows]'. *)

From Stdlib Require Import ZArith List Lia.
From Common Require Import Simplicity.Value Simplicity.Term Simplicity.Layout.
From BN254 Require Import Arith.Constants Arith.Montgomery Arith.Blocks.
From Common Require Import Simplicity.Jets.
From BN254 Require Import Cert.Zp Cert.IR Cert.Decompile Pairing.Bounds Pairing.Relations Pairing.Bridge Functions.Words Functions.T6 Generated.Functions.
From BN254 Require Import Main.Windows.
Import ListNotations.
Open Scope Z_scope.

Definition wargsF : term :=
  Pair (Pair (at_path [true; false; true] Iden) (at_path [true; true; false] Iden))
       (Pair (at_path [true; true; true] Iden) (at_path [false] Iden)).

Definition wcallF (qi : list bool) (tbl : term) : term :=
  Comp (Pair (Comp (Comp (at_path ([true; false; false] ++ qi) Iden) DIGIT8) tbl) wargsF) T6.

Definition wenvF (X Z1 Z2 ZT : Z) : value :=
  VPair (VPair (encode 8 X) (encode 8 Z1)) (VPair (encode 8 Z2) (encode 8 ZT)).

Lemma wselF w qi tbl X K Z1 Z2 ZT :
  length qi = 5%nat -> tab_ok 8 tbl = true ->
  eval w (Comp (Comp (at_path ([true; false; false] ++ qi) Iden) DIGIT8) tbl)
       (VPair (encode 8 K) (wenvF X Z1 Z2 ZT)) = Some (encode 10 (tleaf 8 tbl (wdig X qi))).
Proof.
  intros Hq Ht.
  assert (Hg : get_path ([true; false; false] ++ qi) (VPair (encode 8 K) (wenvF X Z1 Z2 ZT))
               = Some (encode 3 (wdig X qi))).
  { rewrite get_path_app. cbn [get_path wenvF].
    replace (encode 8 X) with (encode (length qi + 3) X) by (rewrite Hq; reflexivity). apply get_path_word. }
  cbn [eval]. rewrite eval_at_path, Hg. cbn [eval]. rewrite DIGIT8_eval. apply tab_eval, Ht.
Qed.

Lemma wcallF_ok w qi tbl X Z1 Z2 ZT K :
  length qi = 5%nat -> tab_ok 8 tbl = true -> 0 <= X < 2 ^ 256 ->
  0 <= Z1 <= KB -> 0 <= Z2 <= KB -> 0 <= ZT <= KB -> 0 <= K <= KB ->
  exists g, eval w (wcallF qi tbl) (VPair (encode 8 K) (wenvF X Z1 Z2 ZT)) = Some g /\
    matches (fun i => nth i (t6_spec (t6v (tleaf 8 tbl (wdig X qi)) Z1 Z2 ZT K)) 0) g t6_res.
Proof.
  intros Hq Ht HX H1 H2 H3 HK.
  pose proof (fun i => tab_words 8 tbl (wdig X qi) i Ht) as Hx.
  destruct (T6_spec w _ _ (wentry_matches _ Z1 Z2 ZT K Hx H1 H2 H3 HK)) as [g [Hev HR]].
  exists g. split; [|exact HR].
  pose proof (wselF w qi tbl X K Z1 Z2 ZT Hq Ht) as Hs.
  unfold wcallF. set (sel := Comp (Comp _ DIGIT8) _) in *. cbn [eval]. rewrite Hs.
  cbn [wargsF at_path eval wenvF get_path]. exact Hev.
Qed.

(** kappa at zeta, zeta now at [true; true]. *)
Definition kappa_tF : term := lin_const_t [(kw ONE, KC0); (at_path [true; true] Iden, KC1)].
Definition ktsF (ZT : Z) : list (term * Z * Z) := [(kw ONE, KC0, ONE); (at_path [true; true] Iden, KC1, ZT)].

Lemma kappaF_args w X Z1 Z2 ZT :
  0 <= ZT <= KB ->
  Forall (fun t => ew w (fst (fst t)) (wenvF X Z1 Z2 ZT) (snd t) /\ 0 <= snd (fst t)) (ktsF ZT).
Proof.
  intros HZ. assert (HKB : KB < 2 ^ 256) by (vm_compute; reflexivity). unfold ktsF. cbn [fst snd].
  assert (0 <= KC0) by (vm_compute; congruence). assert (0 <= KC1) by (vm_compute; congruence).
  constructor; [split; [apply ew_kw; vm_compute; split; congruence | assumption]|].
  constructor; [split; [split; [cbn [fst snd]; lia | cbn [fst snd]; rewrite eval_at_path; reflexivity] | assumption]
               | constructor].
Qed.

Lemma kappaF_ok w X Z1 Z2 ZT :
  0 <= ZT <= KB ->
  exists K, eval w kappa_tF (wenvF X Z1 Z2 ZT) = Some (encode 8 K) /\ 0 <= K <= KB /\
    fe K = (fst KAPPA + snd KAPPA * fe ZT) mod p.
Proof.
  intros HZ.
  destruct (lin_const_spec w (wenvF X Z1 Z2 ZT) (ktsF ZT) (ONE * KC0 + KB * KC1)) as [[HK0 HK] [Hb Hfe]].
  - discriminate.
  - exact (kappaF_args w X Z1 Z2 ZT HZ).
  - exact (kappa_sum ZT HZ).
  - vm_compute. reflexivity.
  - exists (reduce (lin_sum (ktsF ZT))). split; [exact HK|]. split.
    + assert (red_hi (ONE * KC0 + KB * KC1) <= KB) by (vm_compute; congruence).
      lia.
    + rewrite Hfe. apply kappa_fe.
Qed.

Definition wcallF' (qx : list bool * term) : term := wcallF (fst qx) (snd qx).
Definition wgsF (l : list (list bool * term)) : term := balanced Pair Unit (map wcallF' l).

Lemma wgsF_list w l X Z1 Z2 ZT K rho :
  Forall wok l -> 0 <= X < 2 ^ 256 ->
  0 <= Z1 <= KB -> 0 <= Z2 <= KB -> 0 <= ZT <= KB -> 0 <= K <= KB ->
  forall o, (forall j, rho (o + j)%nat = nth j (flat_map (t6pair X Z1 Z2 ZT K) l) 0) ->
  exists gs, Forall2 (fun t g => eval w t (VPair (encode 8 K) (wenvF X Z1 Z2 ZT)) = Some g) (map wcallF' l) gs /\
    Forall2 (matches rho) gs (gabs (length l) o).
Proof.
  intros Hl HX H1 H2 H3 HK. induction Hl as [|qx l [Hq Ht] _ IH]; intros o Ho.
  - exists []. split; constructor.
  - destruct (wcallF_ok w (fst qx) (snd qx) X Z1 Z2 ZT K Hq Ht HX H1 H2 H3 HK) as [g [Hg HR]].
    destruct (IH (S (S o))) as [gs [Hev Hm]].
    { intros j. replace (S (S o) + j)%nat with (o + S (S j))%nat by lia. rewrite Ho. cbn [flat_map].
      rewrite t6pair_eq. reflexivity. }
    exists (g :: gs). split; constructor; [exact Hg | exact Hev | | exact Hm].
    eapply matches_weaken; [exact HR|]. unfold t6_res, t6_hi, ws.
    cbv [balanced bal_fuel combine seq map length firstn skipn Nat.div2 fst snd Nat.add weaken_ok nth].
    split; (split; [lia|]); cbn [pden];
      [specialize (Ho 0%nat) | specialize (Ho 1%nat)]; rewrite ?Nat.add_0_r, ?Nat.add_1_r in Ho; rewrite Ho;
      cbn [flat_map]; rewrite t6pair_eq; cbn [app nth]; reflexivity.
Qed.

Lemma wgsF_ok w l X Z1 Z2 ZT K rho :
  Forall wok l -> 0 <= X < 2 ^ 256 ->
  0 <= Z1 <= KB -> 0 <= Z2 <= KB -> 0 <= ZT <= KB -> 0 <= K <= KB ->
  forall o, (forall j, rho (o + j)%nat = nth j (flat_map (t6pair X Z1 Z2 ZT K) l) 0) ->
  exists G, eval w (wgsF l) (VPair (encode 8 K) (wenvF X Z1 Z2 ZT)) = Some G /\
    matches rho G (balanced APair AUnit (gabs (length l) o)).
Proof.
  intros Hl HX H1 H2 H3 HK o Ho.
  destruct (wgsF_list w l X Z1 Z2 ZT K rho Hl HX H1 H2 H3 HK o Ho) as [gs [Hev Hm]].
  exists (bal_fuel VPair VUnit (length (map wcallF' l)) gs). split.
  - apply eval_bal, Hev.
  - unfold balanced. rewrite gabs_length, length_map. apply matches_bal, Hm.
Qed.

(** [fin]'s variables: X, z, z^2, zeta, kappa (0 to 4), then the windows' results (5 on). *)
Definition env_absF : aval :=
  APair (APair (AWord (2 ^ 256 - 1) (PVar 0)) (AWord KB (PVar 1))) (APair (AWord KB (PVar 2)) (AWord KB (PVar 3))).

Definition fin_inF (n : nat) : aval :=
  APair (balanced APair AUnit (gabs n 5)) (APair (AWord KB (PVar 4)) env_absF).

Definition frhoF (l : list (list bool * term)) (X Z1 Z2 ZT K : Z) : nat -> Z :=
  fun j => nth j (map fe [X; Z1; Z2; ZT; K] ++ flat_map (t6pair X Z1 Z2 ZT K) l) 0.

Definition wfacF (l : list (list bool * term)) (fin : blk) : term :=
  Comp (Pair kappa_tF Iden) (Comp (Pair (wgsF l) Iden) (compile fin)).

Lemma wfacF_ok w l fin R X Z1 Z2 ZT :
  Forall wok l -> acheck fin (fin_inF (length l)) = Some R -> 0 <= X < 2 ^ 256 ->
  0 <= Z1 <= KB -> 0 <= Z2 <= KB -> 0 <= ZT <= KB ->
  exists K r, fe K = (fst KAPPA + snd KAPPA * fe ZT) mod p /\
    eval w (wfacF l fin) (wenvF X Z1 Z2 ZT) = Some r /\
    matches (frhoF l X Z1 Z2 ZT K) r R.
Proof.
  intros Hl Hc HX H1 H2 H3. assert (HKB : KB < 2 ^ 256) by (vm_compute; reflexivity).
  destruct (kappaF_ok w X Z1 Z2 ZT H3) as [K [EK [HK HKf]]].
  destruct (wgsF_ok w l X Z1 Z2 ZT K (frhoF l X Z1 Z2 ZT K) Hl HX H1 H2 H3 HK 5) as [G [EG HG]].
  { intros j. reflexivity. }
  set (y := VPair G (VPair (encode 8 K) (wenvF X Z1 Z2 ZT))).
  assert (Hm : matches (frhoF l X Z1 Z2 ZT K) y (fin_inF (length l))).
  { unfold y, fin_inF, env_absF, wenvF. cbn [matches]. split; [exact HG|].
    repeat match goal with |- _ /\ _ => split end;
      match goal with |- exists X, mword _ (encode 8 ?Y) _ _ _ => exists Y end;
      (split; [reflexivity|]); cbn [pden frhoF map app nth]; rewrite Z.mod_small by apply fe_range;
      repeat split; try reflexivity; lia. }
  destruct (acheck_sound _ w _ _ _ _ Hc Hm) as [r [Er HR]].
  exists K, r. split; [exact HKf|]. split; [|exact HR].
  unfold wfacF. cbn [eval]. rewrite EK. cbn [eval]. rewrite EG. exact Er.
Qed.
