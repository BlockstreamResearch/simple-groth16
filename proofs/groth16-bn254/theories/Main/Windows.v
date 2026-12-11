(** * The window factors of [main]'s addition steps

    An addition step with windows computes g_N, g_D before it calls [STEP_A] ([pairing.py: win_factors]):
    in an environment of its own (the input word, z, z^2, zeta and E(c^-+1), if the step adds +-B), it
    computes kappa at zeta ([lin_const]), then for each window [T6] on the table entry (b1, b2) that a
    byte of the input selects ([select_const]), and multiplies the results.  Here: the pieces that every
    such step shares.  A table is a case tree of depth 8 over 256 constants of 4 words each. *)

From Stdlib Require Import ZArith List Lia.
From Common Require Import Simplicity.Value Simplicity.Term Simplicity.Layout.
From BN254 Require Import Arith.Constants Arith.Montgomery Arith.Blocks.
From Common Require Import Simplicity.Jets.
From BN254 Require Import Cert.Zp Cert.IR Cert.Decompile Pairing.Bounds Pairing.Relations Pairing.Bridge Functions.Words Functions.T6 Generated.Functions.
Import ListNotations.
Open Scope Z_scope.

(** ** Wide constants: a constant of 1024 bits is 4 words, most significant first *)

(** Shifts and masks: the VM divides numbers of 1024 bits slowly. *)
Definition words4 (x : Z) : list Z :=
  map (fun y => Z.land y (Z.ones 256)) [Z.shiftr x 768; Z.shiftr x 512; Z.shiftr x 256; x].

Lemma encode10 x :
  encode 10 x = VPair (VPair (encode 8 (nth 0 (words4 x) 0)) (encode 8 (nth 1 (words4 x) 0)))
                      (VPair (encode 8 (nth 2 (words4 x) 0)) (encode 8 (nth 3 (words4 x) 0))).
Proof.
  cbn [words4 map nth]. rewrite !Z.land_ones, !Z.shiftr_div_pow2 by lia.
  change (2 ^ 256) with (modulus 8). rewrite !encode_mod, (encode_S 9), !(encode_S 8).
  rewrite Z.div_div by (vm_compute; congruence).
  replace (modulus 9 * modulus 8) with (2 ^ 768) by reflexivity.
  replace (modulus 9) with (2 ^ 512) by reflexivity. reflexivity.
Qed.

Lemma words4_range x i : 0 <= nth i (words4 x) 0 < 2 ^ 256.
Proof.
  destruct i as [|[|[|[|i]]]]; cbn [words4 map nth]; try (rewrite Z.land_ones by lia; apply Z.mod_pos_bound; lia).
  destruct i; lia.
Qed.

(** ** A table: a case tree of depth 8 over 256 constants of 4 words

    [tleaf] is the entry that the digit x reaches, as [DIGIT8]'s nested sum picks the side. *)

Fixpoint tleaf (k : nat) (t : term) (x : Z) : Z :=
  match k, t with
  | O, Comp Unit (Comp Unit (Const _ c)) => c
  | S k', Case a b => if Z.odd (x / 2 ^ Z.of_nat k') then tleaf k' b x else tleaf k' a x
  | _, _ => 0
  end.

(** Every entry is 4 words below p. *)
Fixpoint tab_ok (k : nat) (t : term) : bool :=
  match k, t with
  | O, Comp Unit (Comp Unit (Const 10 c)) => forallb (fun y => y <=? p - 1) (words4 c)
  | S k', Case a b => tab_ok k' a && tab_ok k' b
  | _, _ => false
  end.

Lemma tab_eval w k t x c :
  tab_ok k t = true -> eval w t (VPair (nsum k x) c) = Some (encode 10 (tleaf k t x)).
Proof.
  revert t; induction k as [|k IH]; intros t Ht.
  - destruct t; try discriminate; cbn [tab_ok] in Ht.
    all: repeat match type of Ht with
         | match ?u with _ => _ end = true => destruct u; try discriminate
         end.
    all: try reflexivity.
  - destruct t; try discriminate. cbn [tab_ok] in Ht. apply andb_prop in Ht. destruct Ht as [Ha Hb].
    cbn [nsum tleaf]. destruct (Z.odd (x / 2 ^ Z.of_nat k)); cbn [eval]; [apply IH, Hb | apply IH, Ha].
Qed.

Lemma tab_words k t x i : tab_ok k t = true -> nth i (words4 (tleaf k t x)) 0 <= p - 1.
Proof.
  revert t; induction k as [|k IH]; intros t Ht.
  - destruct t; try discriminate. cbn [tab_ok] in Ht.
    repeat match type of Ht with
           | match ?u with _ => _ end = true => destruct u; try discriminate
           end.
    cbn [tleaf]. rewrite forallb_forall in Ht.
    destruct (Nat.lt_ge_cases i 4) as [Hi|Hi].
    + apply Z.leb_le, Ht, nth_In. exact Hi.
    + rewrite nth_overflow by exact Hi. pose proof p_bounds. lia.
  - destruct t; try discriminate. cbn [tab_ok] in Ht. apply andb_prop in Ht. destruct Ht as [Ha Hb].
    cbn [tleaf]. destruct (Z.odd (x / 2 ^ Z.of_nat k)); [apply IH, Hb | apply IH, Ha].
Qed.

(** The entry as (b1, b2) in F_p2, b1 = b_0 + b_1 zeta and b2 = b_2 + b_3 zeta. *)
Definition wentry (x : Z) : (Z * Z) * (Z * Z) :=
  let b := map fe (words4 x) in ((nth 0 b 0, nth 1 b 0), (nth 2 b 0, nth 3 b 0)).

(** The input word X from the byte at the path q (5 steps into the word) down; its low 8 bits are the
    digit. *)
Definition wdig (X : Z) (q : list bool) : Z := X / modulus 3 ^ low q.

(** ** One window: [T6] on the selected entry and (z, z^2, zeta, kappa)

    It runs on (kappa, env), env = (((X, z), z^2), (zeta, base)); [qi] is the byte's path in X. *)

Definition wargs : term :=
  Pair (Pair (at_path [true; false; false; true] Iden) (at_path [true; false; true] Iden))
       (Pair (at_path [true; true; false] Iden) (at_path [false] Iden)).

Definition wcall (qi : list bool) (tbl : term) : term :=
  Comp (Pair (Comp (Comp (at_path ([true; false; false; false] ++ qi) Iden) DIGIT8) tbl) wargs) T6.

Definition wenv (X Z1 Z2 ZT : Z) (base : value) : value :=
  VPair (VPair (VPair (encode 8 X) (encode 8 Z1)) (encode 8 Z2)) (VPair (encode 8 ZT) base).

(** T6's variables: the entry's 4 words, then z, z^2, zeta, kappa. *)
Definition t6v (x Z1 Z2 ZT K : Z) : nat -> Z :=
  fun i => nth i (map fe (words4 x ++ [Z1; Z2; ZT; K])) 0.

(** The table lookup: the case tree on the byte reaches its entry, 4 words. *)
Lemma wsel w qi tbl X K Z1 Z2 ZT base :
  length qi = 5%nat -> tab_ok 8 tbl = true ->
  eval w (Comp (Comp (at_path ([true; false; false; false] ++ qi) Iden) DIGIT8) tbl)
       (VPair (encode 8 K) (wenv X Z1 Z2 ZT base)) = Some (encode 10 (tleaf 8 tbl (wdig X qi))).
Proof.
  intros Hq Ht.
  assert (Hg : get_path ([true; false; false; false] ++ qi) (VPair (encode 8 K) (wenv X Z1 Z2 ZT base))
               = Some (encode 3 (wdig X qi))).
  { rewrite get_path_app. cbn [get_path wenv].
    replace (encode 8 X) with (encode (length qi + 3) X) by (rewrite Hq; reflexivity). apply get_path_word. }
  cbn [eval]. rewrite eval_at_path, Hg. cbn [eval]. rewrite DIGIT8_eval. apply tab_eval, Ht.
Qed.

(** T6's input: the entry (4 words below p) and (z, z^2, zeta, kappa). *)
Lemma wentry_matches x Z1 Z2 ZT K :
  (forall i, nth i (words4 x) 0 <= p - 1) ->
  0 <= Z1 <= KB -> 0 <= Z2 <= KB -> 0 <= ZT <= KB -> 0 <= K <= KB ->
  matches (t6v x Z1 Z2 ZT K) (VPair (encode 10 x)
     (VPair (VPair (encode 8 Z1) (encode 8 Z2)) (VPair (encode 8 ZT) (encode 8 K)))) t6_in.
Proof.
  intros Hx H1 H2 H3 HK. assert (HKB : KB < 2 ^ 256) by (vm_compute; reflexivity).
  rewrite encode10.
  set (w0 := nth 0 (words4 x) 0). set (w1 := nth 1 (words4 x) 0).
  set (w2 := nth 2 (words4 x) 0). set (w3 := nth 3 (words4 x) 0).
  assert (Hw : words4 x = [w0; w1; w2; w3]) by reflexivity.
  pose proof (Hx 0%nat). pose proof (Hx 1%nat). pose proof (Hx 2%nat). pose proof (Hx 3%nat).
  pose proof (words4_range x 0). pose proof (words4_range x 1). pose proof (words4_range x 2).
  pose proof (words4_range x 3).
  unfold t6_in, t6v. rewrite Hw.
  cbv [ws balanced bal_fuel combine seq map length firstn skipn Nat.div2 fst snd Nat.add repeat matches].
  cbn [pden nth app].
  repeat match goal with |- _ /\ _ => split end;
    match goal with |- exists X, mword _ (encode 8 ?Y) _ _ _ => exists Y end;
    (split; [reflexivity|]); rewrite Z.mod_small by apply fe_range;
    repeat split; try reflexivity; lia.
Qed.

Lemma wcall_ok w qi tbl X Z1 Z2 ZT K base :
  length qi = 5%nat -> tab_ok 8 tbl = true -> 0 <= X < 2 ^ 256 ->
  0 <= Z1 <= KB -> 0 <= Z2 <= KB -> 0 <= ZT <= KB -> 0 <= K <= KB ->
  exists g, eval w (wcall qi tbl) (VPair (encode 8 K) (wenv X Z1 Z2 ZT base)) = Some g /\
    matches (fun i => nth i (t6_spec (t6v (tleaf 8 tbl (wdig X qi)) Z1 Z2 ZT K)) 0) g t6_res.
Proof.
  intros Hq Ht HX H1 H2 H3 HK.
  pose proof (fun i => tab_words 8 tbl (wdig X qi) i Ht) as Hx.
  destruct (T6_spec w _ _ (wentry_matches _ Z1 Z2 ZT K Hx H1 H2 H3 HK)) as [g [Hev HR]].
  exists g. split; [|exact HR].
  pose proof (wsel w qi tbl X K Z1 Z2 ZT base Hq Ht) as Hs.
  unfold wcall. set (sel := Comp (Comp _ DIGIT8) _) in *. cbn [eval]. rewrite Hs.
  cbn [wargs at_path eval wenv get_path]. exact Hev.
Qed.

(** ** kappa at zeta: [lin_const] of (1, kappa_0) and (zeta, kappa_1), on env *)

Definition ONE : Z := 0x0e0a77c19a07df2f666ea36f7879462c0a78eb28f5c70b3dd35d438cc58f09cc.
Definition KC0 : Z := (114379990588080632064746948606142933367254497047766898624342247617568483029325 * C1_inv) mod p_s.
Definition KC1 : Z := (25888475235985328245107334046657865576950606327683865943781167156239780109518 * C1_inv) mod p_s.

Definition kappa_t : term := lin_const_t [(kw ONE, KC0); (at_path [true; false] Iden, KC1)].

(** Its operands, with the words they take. *)
Definition kts (ZT : Z) : list (term * Z * Z) := [(kw ONE, KC0, ONE); (at_path [true; false] Iden, KC1, ZT)].

Lemma kappa_ops ZT : kappa_t = lin_const_t (lin_ops (kts ZT)).
Proof. reflexivity. Qed.

Lemma kappa_sum ZT : 0 <= ZT <= KB -> lin_sum (kts ZT) <= ONE * KC0 + KB * KC1.
Proof.
  intros HZ. unfold lin_sum, kts, zsum. cbn [map fold_right fst snd].
  assert (0 <= KC1) by (vm_compute; congruence). nia.
Qed.

Lemma kappa_args w X Z1 Z2 ZT base :
  0 <= ZT <= KB ->
  Forall (fun t => ew w (fst (fst t)) (wenv X Z1 Z2 ZT base) (snd t) /\ 0 <= snd (fst t)) (kts ZT).
Proof.
  intros HZ. assert (HKB : KB < 2 ^ 256) by (vm_compute; reflexivity). unfold kts. cbn [fst snd].
  assert (0 <= KC0) by (vm_compute; congruence). assert (0 <= KC1) by (vm_compute; congruence).
  constructor; [split; [apply ew_kw; vm_compute; split; congruence | assumption]|].
  constructor; [split; [split; [cbn [fst snd]; lia | cbn [fst snd]; rewrite eval_at_path; reflexivity] | assumption]
               | constructor].
Qed.

Lemma kappa_fe ZT : lin_fe (kts ZT) mod p = (fst KAPPA + snd KAPPA * fe ZT) mod p.
Proof.
  unfold lin_fe, kts, zsum. cbn [map fold_right fst snd].
  replace (fe ONE) with 1 by (vm_compute; reflexivity).
  replace (fe KC0) with (fst KAPPA) by (vm_compute; reflexivity).
  replace (fe KC1) with (snd KAPPA) by (vm_compute; reflexivity).
  f_equal. ring.
Qed.

Lemma kappa_ok w X Z1 Z2 ZT base :
  0 <= ZT <= KB ->
  exists K, eval w kappa_t (wenv X Z1 Z2 ZT base) = Some (encode 8 K) /\ 0 <= K <= KB /\
    fe K = (fst KAPPA + snd KAPPA * fe ZT) mod p.
Proof.
  intros HZ.
  destruct (lin_const_spec w (wenv X Z1 Z2 ZT base) (kts ZT) (ONE * KC0 + KB * KC1)) as [[HK0 HK] [Hb Hfe]].
  - discriminate.
  - exact (kappa_args w X Z1 Z2 ZT base HZ).
  - exact (kappa_sum ZT HZ).
  - vm_compute. reflexivity.
  - exists (reduce (lin_sum (kts ZT))). split; [rewrite (kappa_ops ZT); exact HK|]. split.
    + assert (red_hi (ONE * KC0 + KB * KC1) <= KB) by (vm_compute; congruence). lia.
    + rewrite Hfe. apply kappa_fe.
Qed.

(** ** All the windows of a step: a balanced tree of [wcall]s

    A window is its byte's path in X and its table's entries. *)

Definition wcall' (qx : list bool * term) : term := wcall (fst qx) (snd qx).
Definition wgs (l : list (list bool * term)) : term := balanced Pair Unit (map wcall' l).
Definition wok (qx : list bool * term) : Prop := length (fst qx) = 5%nat /\ tab_ok 8 (snd qx) = true.

(** T6's two results for a window. *)
Definition t6pair (X Z1 Z2 ZT K : Z) (qx : list bool * term) : list Z :=
  t6_spec (t6v (tleaf 8 (snd qx) (wdig X (fst qx))) Z1 Z2 ZT K).

Lemma t6pair_eq X Z1 Z2 ZT K qx :
  t6pair X Z1 Z2 ZT K qx = [nth 0 (t6_spec (t6v (tleaf 8 (snd qx) (wdig X (fst qx))) Z1 Z2 ZT K)) 0;
                            nth 1 (t6_spec (t6v (tleaf 8 (snd qx) (wdig X (fst qx))) Z1 Z2 ZT K)) 0].
Proof. reflexivity. Qed.

(** The results' abstract values: window i's two words are the variables o + 2i and o + 2i + 1. *)
Fixpoint gabs (n o : nat) : list aval :=
  match n with
  | O => []
  | S n' => APair (AWord (nth 0 t6_hi 0) (PVar o)) (AWord (nth 1 t6_hi 0) (PVar (S o))) :: gabs n' (S (S o))
  end.

Lemma gabs_length n o : length (gabs n o) = n.
Proof. revert o; induction n as [|n IH]; intros o; cbn; [reflexivity | rewrite IH; reflexivity]. Qed.

Lemma matches_bal rho fuel xs As :
  Forall2 (matches rho) xs As -> matches rho (bal_fuel VPair VUnit fuel xs) (bal_fuel APair AUnit fuel As).
Proof.
  revert xs As; induction fuel as [|f IH]; intros xs As H; [reflexivity|].
  pose proof (Forall2_length H) as Hl.
  destruct H as [|x A xs As Hx H]; [reflexivity|].
  destruct H as [|x' A' xs As Hx' H]; [exact Hx|].
  cbn [bal_fuel length] in *. injection Hl as Hl. rewrite Hl.
  assert (H2 : Forall2 (matches rho) (x :: x' :: xs) (A :: A' :: As)) by (repeat constructor; assumption).
  cbn [matches]. split; apply IH; [apply Forall2_firstn | apply Forall2_skipn]; exact H2.
Qed.

Lemma wgs_list w l X Z1 Z2 ZT K base rho :
  Forall wok l -> 0 <= X < 2 ^ 256 ->
  0 <= Z1 <= KB -> 0 <= Z2 <= KB -> 0 <= ZT <= KB -> 0 <= K <= KB ->
  forall o, (forall j, rho (o + j)%nat = nth j (flat_map (t6pair X Z1 Z2 ZT K) l) 0) ->
  exists gs, Forall2 (fun t g => eval w t (VPair (encode 8 K) (wenv X Z1 Z2 ZT base)) = Some g) (map wcall' l) gs /\
    Forall2 (matches rho) gs (gabs (length l) o).
Proof.
  intros Hl HX H1 H2 H3 HK. induction Hl as [|qx l [Hq Ht] _ IH]; intros o Ho.
  - exists []. split; constructor.
  - destruct (wcall_ok w (fst qx) (snd qx) X Z1 Z2 ZT K base Hq Ht HX H1 H2 H3 HK) as [g [Hg HR]].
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

Lemma wgs_ok w l X Z1 Z2 ZT K base rho :
  Forall wok l -> 0 <= X < 2 ^ 256 ->
  0 <= Z1 <= KB -> 0 <= Z2 <= KB -> 0 <= ZT <= KB -> 0 <= K <= KB ->
  forall o, (forall j, rho (o + j)%nat = nth j (flat_map (t6pair X Z1 Z2 ZT K) l) 0) ->
  exists G, eval w (wgs l) (VPair (encode 8 K) (wenv X Z1 Z2 ZT base)) = Some G /\
    matches rho G (balanced APair AUnit (gabs (length l) o)).
Proof.
  intros Hl HX H1 H2 H3 HK o Ho.
  destruct (wgs_list w l X Z1 Z2 ZT K base rho Hl HX H1 H2 H3 HK o Ho) as [gs [Hev Hm]].
  exists (bal_fuel VPair VUnit (length (map wcall' l)) gs). split.
  - apply eval_bal, Hev.
  - unfold balanced. rewrite gabs_length, length_map. apply matches_bal, Hm.
Qed.

(** ** The window factors: kappa, the windows, then the products ([fin], checked by [acheck])

    [fin] runs on (results, (kappa, env)).  Its variables: X, z, z^2, zeta, the base (2 words), kappa
    (0 to 6, the words' field elements), then the windows' results (7 on). *)

Definition env_abs : aval :=
  APair (APair (APair (AWord (2 ^ 256 - 1) (PVar 0)) (AWord KB (PVar 1))) (AWord KB (PVar 2)))
        (APair (AWord KB (PVar 3)) (APair (AWord KB (PVar 4)) (AWord KB (PVar 5)))).

Definition fin_in (n : nat) : aval :=
  APair (balanced APair AUnit (gabs n 7)) (APair (AWord KB (PVar 6)) env_abs).

Definition frho (l : list (list bool * term)) (X Z1 Z2 ZT B0 B1 K : Z) : nat -> Z :=
  fun j => nth j (map fe [X; Z1; Z2; ZT; B0; B1; K] ++ flat_map (t6pair X Z1 Z2 ZT K) l) 0.

Definition wfac (l : list (list bool * term)) (fin : blk) : term :=
  Comp (Pair kappa_t Iden) (Comp (Pair (wgs l) Iden) (compile fin)).

Lemma wfac_ok w l fin R X Z1 Z2 ZT B0 B1 :
  Forall wok l -> acheck fin (fin_in (length l)) = Some R -> 0 <= X < 2 ^ 256 ->
  0 <= Z1 <= KB -> 0 <= Z2 <= KB -> 0 <= ZT <= KB -> 0 <= B0 <= KB -> 0 <= B1 <= KB ->
  exists K r, fe K = (fst KAPPA + snd KAPPA * fe ZT) mod p /\
    eval w (wfac l fin) (wenv X Z1 Z2 ZT (VPair (encode 8 B0) (encode 8 B1))) = Some r /\
    matches (frho l X Z1 Z2 ZT B0 B1 K) r R.
Proof.
  intros Hl Hc HX H1 H2 H3 H4 H5. assert (HKB : KB < 2 ^ 256) by (vm_compute; reflexivity).
  set (base := VPair (encode 8 B0) (encode 8 B1)).
  destruct (kappa_ok w X Z1 Z2 ZT base H3) as [K [EK [HK HKf]]].
  destruct (wgs_ok w l X Z1 Z2 ZT K base (frho l X Z1 Z2 ZT B0 B1 K) Hl HX H1 H2 H3 HK 7) as [G [EG HG]].
  { intros j. reflexivity. }
  set (y := VPair G (VPair (encode 8 K) (wenv X Z1 Z2 ZT base))).
  assert (Hm : matches (frho l X Z1 Z2 ZT B0 B1 K) y (fin_in (length l))).
  { unfold y, fin_in, env_abs, wenv, base. cbn [matches]. split; [exact HG|].
    repeat match goal with |- _ /\ _ => split end;
      match goal with |- exists X, mword _ (encode 8 ?Y) _ _ _ => exists Y end;
      (split; [reflexivity|]); cbn [pden frho map app nth]; rewrite Z.mod_small by apply fe_range;
      repeat split; try reflexivity; lia. }
  destruct (acheck_sound _ w _ _ _ _ Hc Hm) as [r [Er HR]].
  exists K, r. split; [exact HKf|]. split; [|exact HR].
  unfold wfac. cbn [eval]. rewrite EK. cbn [eval]. rewrite EG. exact Er.
Qed.

(** ** A window's two results are [Relations.step]'s factors sigma +- b2 at z

    when z, z^2, zeta and kappa are the words' field elements. *)

Section Factors.
  Add Ring Zp : Zp_ring (setoid eqp_equiv Zp_ext, morphism Zp_morph, constants [Zcst]).

  Lemma t6_wf z x Z1 Z2 ZT K :
    fe Z1 = z mod p -> fe Z2 = (z * z) mod p -> fe ZT = (z * z * z * (z * z * z) - 9) mod p ->
    fe K = (fst KAPPA + snd KAPPA * fe ZT) mod p ->
    eqp (nth 0 (t6_spec (t6v x Z1 Z2 ZT K)) 0) (wf1 z (wentry x)) /\
    eqp (nth 1 (t6_spec (t6v x Z1 Z2 ZT K)) 0) (wf2 z (wentry x)).
  Proof.
    intros H1 H2 H3 HK. unfold t6_spec, t6v, wentry.
    set (b := map fe (words4 x)).
    assert (Hb : map fe (words4 x ++ [Z1; Z2; ZT; K]) = b ++ [fe Z1; fe Z2; fe ZT; fe K])
      by (rewrite map_app; reflexivity).
    assert (Hl : length b = 4%nat) by (unfold b; rewrite length_map; reflexivity).
    rewrite Hb. destruct b as [|b0 [|b1 [|b2 [|b3 [|]]]]]; try discriminate. clear Hl Hb.
    cbn [nth app fst snd sigma phi U X3 X5 num_ring radd rsub rmul rk rX].
    rewrite HK, H3, H2, H1.
    split; repeat setoid_rewrite mod_eqp; ring.
  Qed.
End Factors.
