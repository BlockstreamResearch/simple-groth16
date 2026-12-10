(** * [main]'s setup: the END values

    [setup_core]'s [final] layer computes, besides (st, run), the END values that only [final] needs
    ([pairing.py: END = pn, npd, r4, zr, z12, z14, z16]).  pn and npd use τ, a constant of 6 words that
    [select_const] picks from a table of 64 by bits 248 .. 253 of the public input.  The checker has no
    table lookup, so τ's select is taken out first ([sh2]: on (τ, y), each occurrence reads τ instead), τ's
    words become the input variables 17 .. 22 ([tau_in]), and [tau_sel] says which entry τ is.
    [pairing.py: PairingCheck.setup (final, tau), curve.py: select_const]. *)

From Stdlib Require Import String List ZArith Lia Setoid.
From Common Require Import Simplicity.Value Simplicity.Jets Simplicity.Term Simplicity.Layout.
From BN254 Require Import Arith.Constants Arith.Blocks Cert.Zp Cert.IR Cert.Decompile.
From BN254 Require Import Pairing.Relations Pairing.Bridge Generated.MainSetup Functions.Words Main.Bodies Main.Setup Main.Windows Main.Start.
Import ListNotations. Open Scope Z_scope.

(** ** Taking a subterm out

    [sh2 s t] runs on (τ, y) as t on y, where τ is s's value on y: each occurrence of s that t evaluates on
    its own input (through the left of a [Comp], or either side of a [Pair]) becomes [Take Iden]. *)
Definition jet_eq_dec : forall a b : jet, {a = b} + {a <> b}.
Proof. decide equality; apply Nat.eq_dec. Defined.
Definition term_eq_dec : forall a b : term, {a = b} + {a <> b}.
Proof. decide equality; first [apply jet_eq_dec | apply Z.eq_dec | apply Nat.eq_dec | apply string_dec]. Defined.

Fixpoint sh2 (s t : term) : term :=
  if term_eq_dec t s then Take Iden else
  match t with
  | Unit => Unit
  | Comp a b => Comp (sh2 s a) b
  | Pair a b => Pair (sh2 s a) (sh2 s b)
  | _ => Drop t
  end.

Lemma eval_sh2 w s y tau : eval w s y = Some tau -> forall t, eval w (sh2 s t) (VPair tau y) = eval w t y.
Proof.
  intros Hs t. induction t; cbn [sh2]; (destruct (term_eq_dec _ s) as [E|_]; [subst s; rewrite Hs; reflexivity|]);
    try reflexivity.
  - cbn [eval]. rewrite IHt1. reflexivity.
  - cbn [eval]. rewrite IHt1, IHt2. reflexivity.
Qed.

(** ** Where the END values are computed: [en_t], on the env y after the core's 8 lets *)

Definition en_t : term := match setup_final with Comp (Pair _ (Pair _ en)) _ => en | _ => Unit end.

Lemma setup_final_en : exists checks, setup_final = Comp (Pair (Comp checks Unit) (Pair setup_sr_t en_t)) (Drop Iden).
Proof. eexists. reflexivity. Qed.

Lemma setup_en_run w x st run en :
  eval w setup_core x = Some (VPair (VPair st run) en) ->
  exists y, pre_eval w 8 setup_core x = Some y /\ eval w en_t y = Some en.
Proof.
  rewrite (eval_spine w 8). fold setup_final. destruct (pre_eval w 8 setup_core x) as [y|]; [|discriminate].
  intros H. exists y. split; [reflexivity|].
  destruct setup_final_en as [checks Hf]. rewrite Hf in H. cbn [eval] in H.
  destruct (eval w checks y); [|discriminate]. destruct (eval w setup_sr_t y); [|discriminate].
  destruct (eval w en_t y); [|discriminate]. cbn in H. injection H as _ <-. reflexivity.
Qed.

(** The core's spine: a first layer that repacks the input (its first part keeps the public input word
    [Take Iden]), then 7 lets. *)
Lemma setup_core_spine :
  exists M R L1 L2 L3 L4 L5 L6 L7 F,
    setup_core =
    Comp (Pair (Pair (Pair (Drop (Take (Drop Iden))) (Take Iden)) M) R)
      (Comp (Pair L1 Iden) (Comp (Pair L2 Iden) (Comp (Pair L3 Iden) (Comp (Pair L4 Iden)
        (Comp (Pair L5 Iden) (Comp (Pair L6 Iden) (Comp (Pair L7 Iden) F))))))).
Proof. do 10 eexists. reflexivity. Qed.

Definition ypre : list bool := repeat true 7 ++ [false; false; true].

Lemma y_word w x y X0 :
  pre_eval w 8 setup_core x = Some y -> get_path [false] x = Some (encode 8 X0) ->
  get_path ypre y = Some (encode 8 X0).
Proof.
  destruct setup_core_spine as (M & R & L1 & L2 & L3 & L4 & L5 & L6 & L7 & F & ->). intros H Hx.
  destruct x as [| | | x0 x1]; try discriminate Hx. cbn in Hx. injection Hx as ->.
  cbn [pre_eval] in H. split_runs H.
  injection H as <-.
  repeat match goal with E : eval _ (Pair _ Iden) _ = Some _ |- _ => cbn [eval] in E; split_runs E; injection E as <- end.
  apply eval_pair_some in E as (a1 & r1 & E & _ & ->).
  apply eval_pair_some in E as (a2 & m1 & E & _ & ->).
  apply eval_pair_some in E as (a3 & b3 & _ & E & ->).
  cbn [eval] in E. injection E as <-. reflexivity.
Qed.


(** ** τ's select: the bits 253 .. 248 of the public input word, then a case tree on them

    [select_const] for a width that is not a power of 2 reads the bits one by one: (b, rest), each branch
    sees (1, rest) and the next level reads rest with [Drop] ([curve.py: select_const], not aligned). *)
Definition bwrap (k : nat) (t : term) : term := match k with O => t | S _ => Drop t end.

Fixpoint btree (k : nat) (leaf : Z -> term) (pre : Z) : term :=
  match k with
  | O => leaf pre
  | S k' => Case (bwrap k' (btree k' leaf (2 * pre))) (bwrap k' (btree k' leaf (2 * pre + 1)))
  end.

Lemma eval_btree w leaf (Hl : forall d v, eval w (leaf d) v = eval w (leaf d) VUnit) k pre x :
  eval w (btree k leaf pre) (bitlist k x) = eval w (leaf (pre * 2 ^ Z.of_nat k + x mod 2 ^ Z.of_nat k)) VUnit.
Proof.
  revert pre; induction k as [|k IH]; intros pre.
  - cbn. rewrite Z.mod_1_r, Z.mul_1_r, Z.add_0_r. reflexivity.
  - assert (Hk : 0 < 2 ^ Z.of_nat k) by (apply Z.pow_pos_nonneg; lia).
    assert (Hm : x mod 2 ^ Z.of_nat (S k) =
                 x mod 2 ^ Z.of_nat k + 2 ^ Z.of_nat k * ((x / 2 ^ Z.of_nat k) mod 2)).
    { rewrite Nat2Z.inj_succ, Z.pow_succ_r, Z.mul_comm by lia. apply Z.rem_mul_r; lia. }
    rewrite Hm, Zmod_odd. cbn [btree bitlist].
    destruct (Z.odd (x / 2 ^ Z.of_nat k)); cbn [bit eval];
      (destruct k as [|k']; cbn [bwrap eval]; [rewrite Hl | rewrite IH]); f_equal; f_equal.
  all: rewrite ?Nat2Z.inj_succ, ?Z.pow_succ_r by lia; cbn [Z.of_nat]; rewrite ?Z.pow_0_r, ?Z.mod_1_r; ring.
Qed.

(** The table, read off the program: entry d is (its first 4 words, its last 2) as two wide constants. *)
Fixpoint sel (q : list nat) (t : term) : term :=
  match q, t with
  | [], _ => t
  | 0%nat :: q', Comp x _ | 0%nat :: q', Pair x _ => sel q' x
  | 1%nat :: q', Comp _ y | 1%nat :: q', Pair _ y => sel q' y
  | _, _ => Unit
  end.

Fixpoint case_leaves (t : term) : list (Z * Z) :=
  match t with
  | Case a b => case_leaves a ++ case_leaves b
  | Drop a => case_leaves a
  | Comp Unit (Pair (Comp Unit (Const 10 a)) (Comp Unit (Const 9 b))) => [(a, b)]
  | _ => []
  end.

Definition tau_tab : list (Z * Z) :=
  Eval vm_compute in match sel [0;0;0;0;0;1;0;0;0;0]%nat en_t with Comp _ c => case_leaves c | _ => [] end.

Definition tau_leaf (d : Z) : term :=
  let e := nth (Z.to_nat d) tau_tab (0, 0) in
  Comp Unit (Pair (Comp Unit (Const 10 (fst e))) (Comp Unit (Const 9 (snd e)))).

(** The 8-bit path to bit b of a word ([low (bpath b) = b]). *)
Definition bpath (b : Z) : list bool := map (fun k => negb (Z.testbit b (7 - k))) [0; 1; 2; 3; 4; 5; 6; 7].

Definition tsel : term :=
  Comp (pairs (map (fun b => at_path (ypre ++ bpath b) Iden) [253; 252; 251; 250; 249; 248] ++ [Unit]))
       (btree 6 tau_leaf 0).

Definition tau_digit (X0 : Z) : Z := (X0 / 2 ^ 248) mod 64.
Definition tau_val (d : Z) : value :=
  let e := nth (Z.to_nat d) tau_tab (0, 0) in VPair (encode 10 (fst e)) (encode 9 (snd e)).

Lemma bits6 X0 :
  bitlist 6 (X0 / 2 ^ 248) =
  VPair (bit (Z.odd (X0 / 2 ^ low (bpath 253)))) (VPair (bit (Z.odd (X0 / 2 ^ low (bpath 252))))
  (VPair (bit (Z.odd (X0 / 2 ^ low (bpath 251)))) (VPair (bit (Z.odd (X0 / 2 ^ low (bpath 250))))
  (VPair (bit (Z.odd (X0 / 2 ^ low (bpath 249)))) (VPair (bit (Z.odd (X0 / 2 ^ low (bpath 248)))) VUnit))))).
Proof. cbn [bitlist]. rewrite !Z.div_div by (first [apply Z.pow_nonzero | apply Z.pow_pos_nonneg]; lia). reflexivity. Qed.

Lemma tsel_eval w y X0 :
  get_path ypre y = Some (encode 8 X0) -> eval w tsel y = Some (tau_val (tau_digit X0)).
Proof.
  intros Hy. unfold tsel. cbn [map app pairs eval]. rewrite !eval_at_path, !get_path_app, Hy.
  rewrite !(get_path_bit _ 8) by reflexivity.
  cbn [eval]. rewrite <- bits6, eval_btree by reflexivity. reflexivity.
Qed.

(** τ's words: the first entry's 4 words then its last 2, each below p ([tau_tab_ok], by computation). *)
Definition words2 (x : Z) : list Z := map (fun y => Z.land y (Z.ones 256)) [Z.shiftr x 256; x].

Lemma encode9 x : encode 9 x = VPair (encode 8 (nth 0 (words2 x) 0)) (encode 8 (nth 1 (words2 x) 0)).
Proof.
  cbn [words2 map nth]. rewrite !Z.land_ones, !Z.shiftr_div_pow2 by lia.
  change (2 ^ 256) with (modulus 8). rewrite !encode_mod, (encode_S 8). reflexivity.
Qed.

Lemma words2_range x i : 0 <= nth i (words2 x) 0 < 2 ^ 256.
Proof.
  destruct i as [|[|i]]; cbn [words2 map nth]; try (rewrite Z.land_ones by lia; apply Z.mod_pos_bound; lia).
  destruct i; lia.
Qed.

Definition tau_words (d : Z) : list Z :=
  let e := nth (Z.to_nat d) tau_tab (0, 0) in words4 (fst e) ++ words2 (snd e).

Definition tau_tab_ok : Prop := Forall (fun e => Forall (fun y => y <= p - 1) (words4 (fst e) ++ words2 (snd e))) tau_tab.

Lemma tau_tab_ok_true : length tau_tab = 64%nat /\ tau_tab_ok.
Proof.
  split; [reflexivity|]. unfold tau_tab_ok. apply Forall_forall. intros e He.
  assert (Hb : forallb (fun e => forallb (fun y => y <=? p - 1) (words4 (fst e) ++ words2 (snd e))) tau_tab = true)
    by (vm_compute; reflexivity).
  rewrite forallb_forall in Hb. specialize (Hb e He). rewrite forallb_forall in Hb.
  apply Forall_forall. intros y Hy. apply Z.leb_le, Hb, Hy.
Qed.

Definition tau_in : aval := APair (ws (repeat (p - 1) 4) 17) (ws (repeat (p - 1) 2) 21).

Ltac word_tac j :=
  match goal with Hw : forall j, _ -> _ /\ _, Hr : forall j, _ -> ?rho _ = _ |- exists X, mword _ (encode 8 ?W) _ _ X =>
    exists W; unfold mword; split; [reflexivity|];
    destruct (Hw j ltac:(lia)) as [H1 H2]; split; [exact H1|]; split; [exact H2|];
    cbn [pden]; pose proof (Hr j ltac:(lia)) as Hrj; cbn [Nat.add] in Hrj; rewrite Hrj; unfold fe;
    rewrite Z.mod_mod by (vm_compute; congruence); reflexivity
  end.

Lemma tau_matches rho d :
  0 <= d < 64 -> (forall j, (j < 6)%nat -> rho (17 + j)%nat = fe (nth j (tau_words d) 0)) ->
  matches rho (tau_val d) tau_in.
Proof.
  intros Hd Hr. destruct tau_tab_ok_true as [Hlen Hok]. unfold tau_tab_ok in Hok.
  assert (Hin : In (nth (Z.to_nat d) tau_tab (0, 0)) tau_tab) by (apply nth_In; lia).
  rewrite Forall_forall in Hok. specialize (Hok _ Hin).
  unfold tau_val, tau_words in *. destruct (nth (Z.to_nat d) tau_tab (0, 0)) as [a b]. cbn [fst snd] in *.
  rewrite encode10, encode9.
  assert (Hw : forall j, (j < 6)%nat -> 0 <= nth j (words4 a ++ words2 b) 0 <= p - 1 /\ nth j (words4 a ++ words2 b) 0 < 2 ^ 256).
  { intros j Hj. rewrite Forall_forall in Hok.
    assert (Hp : nth j (words4 a ++ words2 b) 0 <= p - 1)
      by (apply Hok, nth_In; cbn [Datatypes.length app words4 words2 map]; lia).
    assert (Hr' : 0 <= nth j (words4 a ++ words2 b) 0 < 2 ^ 256).
    { destruct j as [|[|[|[|[|[|j]]]]]]; try lia;
        first [exact (words4_range a 0) | exact (words4_range a 1) | exact (words4_range a 2) | exact (words4_range a 3)
              | exact (words2_range b 0) | exact (words2_range b 1)]. }
    lia. }
  cbv [tau_in ws balanced bal_fuel combine seq map length firstn skipn Nat.div2 fst snd Nat.add repeat matches].
  repeat split.
  all: match goal with
       | |- exists X, mword _ (encode 8 (nth ?i (words4 _) 0)) _ _ X => word_tac i
       | |- exists X, mword _ (encode 8 (nth ?i (words2 _) 0)) _ _ X => word_tac (4 + i)%nat
       end.
Qed.

(** ** The checker on the 8 lets, then on END with τ taken out *)
Definition y_t : term := with_tail 8 setup_core Iden.
Definition y_ir : blk := Eval vm_compute in match decompile y_t with Some b => b | None => BUnit end.
Lemma y_ir_ok : compile y_ir = y_t.
Proof. reflexivity. Qed.
Definition y_out : aval := Eval vm_compute in match acheck y_ir sr_in with Some R => R | None => AUnit end.
Lemma y_check : acheck y_ir sr_in = Some y_out.
Proof. vm_compute. reflexivity. Qed.

Definition en2 : term := Eval vm_compute in sh2 tsel en_t.
Lemma en2_eq : sh2 tsel en_t = en2.
Proof. vm_compute. reflexivity. Qed.
Definition en_ir : blk := Eval vm_compute in match decompile en2 with Some b => b | None => BUnit end.
Lemma en_ir_ok : compile en_ir = en2.
Proof. reflexivity. Qed.
Definition en_out : aval := Eval vm_compute in match acheck en_ir (APair tau_in y_out) with Some R => R | None => AUnit end.
Lemma en_check : acheck en_ir (APair tau_in y_out) = Some en_out.
Proof. vm_compute. reflexivity. Qed.

(** A run of the core that succeeds, on an input matching [sr_in] whose public input word is X0, with
    the variables 17 .. 22 set to τ's words for X0's digit: its END values match [en_out]. *)
Theorem setup_end_spec rho w x st run en X0 :
  matches rho x sr_in -> eval w setup_core x = Some (VPair (VPair st run) en) ->
  get_path [false] x = Some (encode 8 X0) ->
  (forall j, (j < 6)%nat -> rho (17 + j)%nat = fe (nth j (tau_words (tau_digit X0)) 0)) ->
  matches rho en en_out.
Proof.
  intros Hm Hc Hx Hr. destruct (setup_en_run w x st run en Hc) as (y & Hy & He).
  pose proof (tsel_eval w y X0 (y_word w x y X0 Hy Hx)) as Hs.
  rewrite <- (eval_sh2 w _ _ _ Hs), en2_eq in He.
  destruct (cert_sound rho w y_ir y_t sr_in y_out x y_ir_ok y_check Hm) as (y' & Hy' & HY).
  unfold y_t in Hy'. rewrite eval_with_tail, Hy in Hy'. cbn [eval] in Hy'. injection Hy' as <-.
  assert (Ht : matches rho (VPair (tau_val (tau_digit X0)) y) (APair tau_in y_out)).
  { split; [|exact HY]. apply tau_matches; [unfold tau_digit; apply Z.mod_pos_bound; lia | exact Hr]. }
  destruct (cert_sound rho w en_ir en2 _ en_out _ en_ir_ok en_check Ht) as (r & Hr' & HR).
  rewrite He in Hr'. injection Hr' as <-. exact HR.
Qed.

(** ** The END values in F_p

    At z (variable 16) with r (15), a_c (9 .. 14) and τ (17 .. 22): pn and −pd are the numerator's and the
    denominator's factors of [last_relation] (without N, D): (a1 − t1)(a2 + t2)(a3 − t3)(aτ − z) and
    −(a1 + t1)(a2 − t2)(a3 + t3)(aτ + z), a_n = π^n(a_c) at z ([frob_even]), t_n = π^n(w) at z ([frob_w]),
    aτ = τ at z^2; then r^4, z r, z^12, z^14, z^16. *)
Definition end_pn (z : Z) (ac tau : list Z) : Z :=
  let R := num_ring z in
  rmul R (rmul R (rmul R (rsub R (frob_even R ac 1) (frob_w R 1)) (radd R (frob_even R ac 2) (frob_w R 2)))
                 (rsub R (frob_even R ac 3) (frob_w R 3))) (rsub R (reven R tau) (rX R)).
Definition end_pd (z : Z) (ac tau : list Z) : Z :=
  let R := num_ring z in
  rmul R (rmul R (rmul R (radd R (frob_even R ac 1) (frob_w R 1)) (rsub R (frob_even R ac 2) (frob_w R 2)))
                 (radd R (frob_even R ac 3) (frob_w R 3))) (radd R (reven R tau) (rX R)).

Definition end_val (rho : nat -> Z) : nat -> Z :=
  let z := rho 16%nat in let r := rho 15%nat in
  let ac := [rho 9%nat; rho 10%nat; rho 11%nat; rho 12%nat; rho 13%nat; rho 14%nat] in
  let tau := [rho 17%nat; rho 18%nat; rho 19%nat; rho 20%nat; rho 21%nat; rho 22%nat] in
  fun j => nth j [end_pn z ac tau; (- end_pd z ac tau) mod p; r ^ 4 mod p; z * r mod p;
                  z ^ 12 mod p; z ^ 14 mod p; z ^ 16 mod p] 0.

Definition END_HI : list Z := Eval vm_compute in his en_out.

Lemma eqp_prod4 a1 a2 a3 a4 b1 b2 b3 b4 :
  eqp a1 b1 -> eqp a2 b2 -> eqp a3 b3 -> eqp a4 b4 ->
  eqp (((a1 * a2 + 0) * a3 + 0) * a4 + 0) ((((b1 * b2) mod p * b3) mod p * b4) mod p).
Proof.
  intros H1 H2 H3 H4. rewrite !Z.add_0_r, !mod_eqp, H1, H2, H3, H4. reflexivity.
Qed.

Lemma eqp_prod4_neg a1 a2 a3 a4 b1 b2 b3 b4 :
  eqp a1 b1 -> eqp a2 b2 -> eqp a3 b3 -> eqp a4 b4 ->
  eqp ((((a1 * a2 + 0) * a3 + 0) * a4 + 0) * (p - 1)) ((- ((((b1 * b2) mod p * b3) mod p * b4) mod p)) mod p).
Proof.
  intros H1 H2 H3 H4. assert (Hm : eqp (p - 1) (-1)) by (vm_compute; reflexivity).
  transitivity (((((b1 * b2) mod p * b3) mod p * b4) mod p) * (-1)).
  - apply eqp_mul; [apply eqp_prod4; assumption | exact Hm].
  - unfold eqp. rewrite Z.mod_mod by exact p_nz. f_equal. ring.
Qed.

Section EndSpec.
  Add Ring Zp : Zp_ring (setoid eqp_equiv Zp_ext, morphism Zp_morph, constants [Zcst]).

  Lemma en_out_ok rho : weaken_ok rho (end_val rho) en_out (ws END_HI 0).
  Proof.
    unfold en_out, END_HI.
    cbv [ws balanced bal_fuel combine seq map length firstn skipn Nat.div2 fst snd Nat.add weaken_ok his app].
    repeat match goal with |- _ /\ _ => split end.
    all: try (apply Z.leb_le; vm_compute; reflexivity).
    all: cbn [pden]; unfold end_val; cbn [nth].
    3-7: cbn [Z.pow Z.pow_pos Pos.iter]; repeat setoid_rewrite mod_eqp; ring.
    (* pn *)
    - unfold end_pn. cbn [num_ring rmul radd rsub rX reven]. apply eqp_prod4.
      all: cbv [frob_even frob_w fold_left tl rev app last xpow FROB_W num_ring radd rsub rmul rk rX reven peval fold_right fst snd].
      all: repeat setoid_rewrite mod_eqp; ring.
    - unfold end_pd. cbn [num_ring rmul radd rsub rX reven]. apply eqp_prod4_neg.
      all: cbv [frob_even frob_w fold_left tl rev app last xpow FROB_W num_ring radd rsub rmul rk rX reven peval fold_right fst snd].
      all: repeat setoid_rewrite mod_eqp; ring.
  Qed.
End EndSpec.

(** ** A run of setup that succeeds: its END values in F_p *)
Theorem setup_end_core rho w x st run en X0 :
  matches rho x sr_in -> eval w setup_core x = Some (VPair (VPair st run) en) ->
  get_path [false] x = Some (encode 8 X0) ->
  (forall j, (j < 6)%nat -> rho (17 + j)%nat = fe (nth j (tau_words (tau_digit X0)) 0)) ->
  matches (end_val rho) en (ws END_HI 0).
Proof.
  intros Hm Hc Hx Hr. exact (matches_weaken _ _ _ _ _ (setup_end_spec rho w x st run en X0 Hm Hc Hx Hr) (en_out_ok rho)).
Qed.

(** [main_setup]'s output is ((((st, h), run), end), (r, z)): the END values are at [false; true]. *)
Theorem setup_end_ok rho w x a X0 :
  matches rho x sr_in -> eval w main_setup x = Some a -> get_path [false] x = Some (encode 8 X0) ->
  (forall j, (j < 6)%nat -> rho (17 + j)%nat = fe (nth j (tau_words (tau_digit X0)) 0)) ->
  exists en, get_path [false; true] a = Some en /\ matches (end_val rho) en (ws END_HI 0).
Proof.
  intros Hm Ha Hx Hr. revert Ha. rewrite main_setup_eq. intros H. cbn [eval] in H.
  destruct x as [| | | x1 [| | | [| | | pts ac] rz]]; try discriminate H.
  split_runs H.
  destruct v0 as [| | | [| | | st run] en]; try discriminate H.
  cbn in H. injection H as <-.
  exists en. split; [reflexivity|]. eapply setup_end_core; eassumption.
Qed.

(** For [main]'s input words: the variables 17 .. 22 are τ's words for the public input's digit. *)
Definition wtau (W : nat -> Z) : nat -> Z :=
  fun i => if (i <? 17)%nat then W i else nth (i - 17) (tau_words (tau_digit (W 0%nat))) 0.

Corollary main_end W w a :
  words_ok W -> eval w main_setup (input_of W) = Some a ->
  exists en, get_path [false; true] a = Some en /\ matches (end_val (fun i => fe (wtau W i))) en (ws END_HI 0).
Proof.
  intros HW Ha. apply (setup_end_ok (fun i => fe (wtau W i)) w (input_of W) a (W 0%nat)); [| exact Ha | reflexivity |].
  - assert (HW' : words_ok (wtau W)).
    { intros i Hi. unfold wtau. replace (i <? 17)%nat with true by (symmetry; apply Nat.ltb_lt; exact Hi). apply HW, Hi. }
    replace (input_of W) with (input_of (wtau W)) by reflexivity.
    apply input_matches; [exact HW'|].
    destruct (setup_start w _ a Ha) as (ac & _ & _ & _ & _ & Hac & Htop & _).
    cbn [input_of] in Hac. subst ac. unfold w2 in Htop.
    apply (TOP2_correct w); [|exact Htop].
    repeat apply Forall_cons; try apply Forall_nil; apply HW; lia.
  - intros j Hj. unfold wtau. replace (17 + j <? 17)%nat with false by (symmetry; apply Nat.ltb_ge; lia).
    replace (17 + j - 17)%nat with j by lia. reflexivity.
Qed.
