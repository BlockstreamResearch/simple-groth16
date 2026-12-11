(** * Level 1: a sum of products's operands, tree and lanes ([Fp._dot], A5)

    The part of [Fp._dot]'s text that depends on the products, after BN254's [crt_dot] ([Arith/Blocks.v] of
    groth16-bn254, commit a0290b7): the operands' words, packed into a balanced tree of pairs ([tree_t]); then
    each column's two lanes, its sum mod ρ and mod n_s ([lane_t]): the products of the column ([jet_at] on the
    tree), summed level by level, minus the negative ones' sum, plus an offset; then the lanes of the values added
    after the products ([zl_t]).  The rest of the text is fixed ([Arith/Blocks.v]).

    Each lemma holds for any operands: given the words the operands are, the tree is the products' words
    ([tree_eval]), and a lane is the column's sum modulo its modulus ([lane_eval], [zl_eval]). *)

From Stdlib Require Import ZArith Bool List Lia.
From Common Require Import Simplicity.Value Simplicity.Jets Simplicity.Term Simplicity.Layout.
From BLS12381 Require Import Arith.Constants Arith.Montgomery Generated.Cores Arith.Blocks.
Import ListNotations.
Open Scope Z_scope.

(** ** Operands *)

(** The four words [Fp._part] reads of an element: X0, X1, and X0's halves as words. *)
Inductive part := PLo | PHi | PL | PH.

Definition part_val (X0 X1 : Z) (pt : part) : Z :=
  match pt with PLo => X0 | PHi => X1 | PL => X0 mod 2 ^ 128 | PH => X0 / 2 ^ 128 end.

(** An operand: an element of the environment at a path, or a constant element ([Fp.konst]). *)
Inductive opnd := OPath (q : list bool) | OKonst (k0 k1 : Z).

Definition kw (X : Z) : term := Comp Unit (Const 8 X).
Definition k7z : term := Comp Unit (Const 7 0).

Definition part_t (o : opnd) (pt : part) : term :=
  match o with
  | OPath q =>
      match pt with
      | PLo => at_path (q ++ [false]) Iden
      | PHi => at_path (q ++ [true]) Iden
      | PL => Pair k7z (at_path (q ++ [false; true]) Iden)
      | PH => Pair k7z (at_path (q ++ [false; false]) Iden)
      end
  | OKonst k0 k1 => kw (part_val k0 k1 pt)
  end.

(** The 256-bit word (0, x) of two 128-bit halves, as [pair k (...)] builds it. *)
Lemma join7 x : VPair (encode 7 0) (encode 7 x) = encode 8 (x mod 2 ^ 128).
Proof.
  rewrite (encode_S 7 (x mod 2 ^ 128)). change (modulus 7) with (2 ^ 128). f_equal.
  - f_equal. rewrite Z.div_small; [reflexivity|]. apply Z.mod_pos_bound. lia.
  - rewrite <- (encode_mod 7 x). reflexivity.
Qed.

Definition elem (X0 X1 : Z) : value := VPair (encode 8 X0) (encode 8 X1).

(** The operand o is the element (X0, X1), two words, in the environment V. *)
Definition ow (V : value) (o : opnd) (X : Z * Z) : Prop :=
  0 <= fst X < 2 ^ 256 /\ 0 <= snd X < 2 ^ 256 /\
  match o with OPath q => get_path q V = Some (elem (fst X) (snd X)) | OKonst k0 k1 => X = (k0, k1) end.

Lemma part_word X0 X1 pt : 0 <= X0 < 2 ^ 256 -> 0 <= X1 < 2 ^ 256 -> 0 <= part_val X0 X1 pt < 2 ^ 256.
Proof.
  intros H0 H1. destruct pt; cbn [part_val].
  - exact H0.
  - exact H1.
  - apply w_mod128.
  - split; [apply Z.div_pos; lia |]. apply Z.div_lt_upper_bound; [lia |].
    change (2 ^ 128 * 2 ^ 256) with (2 ^ 384). lia.
Qed.

Lemma part_eval w V o X pt :
  ow V o X -> eval w (part_t o pt) V = Some (encode 8 (part_val (fst X) (snd X) pt)).
Proof.
  destruct X as [X0 X1]. intros (H0 & H1 & Ho). cbn [fst snd] in *. destruct o as [q | k0 k1].
  - assert (Hg : forall r, get_path (q ++ r) V = get_path r (elem X0 X1))
      by (intros r; rewrite get_path_app, Ho; reflexivity).
    destruct pt; cbn [part_t part_val].
    + rewrite eval_at_path, Hg. reflexivity.
    + rewrite eval_at_path, Hg. reflexivity.
    + cbn [eval]. rewrite eval_at_path, Hg. cbn [get_path elem]. rewrite encode_S. cbn [get_path eval].
      unfold k7z. cbn [eval]. rewrite join7. reflexivity.
    + cbn [eval]. rewrite eval_at_path, Hg. cbn [get_path elem]. rewrite encode_S. cbn [get_path eval].
      unfold k7z. cbn [eval]. rewrite join7. change (modulus 7) with (2 ^ 128).
      rewrite (Z.mod_small (X0 / 2 ^ 128)); [reflexivity |].
      split; [apply Z.div_pos; lia |]. apply Z.div_lt_upper_bound; [lia |].
      change (2 ^ 128 * 2 ^ 128) with (2 ^ 256). lia.
  - injection Ho as -> ->. reflexivity.
Qed.

(** ** Products and their tree *)

(** A product of [Fp._plan]: its column (0 = c0, 1 = h, 2 = c1, 3 = c2), its sign, and its two parts. *)
Record prod := { pc : nat; pneg : bool; px : opnd; ppx : part; py : opnd; ppy : part }.

Definition leaf_t (p : prod) : term := Pair (part_t (px p) (ppx p)) (part_t (py p) (ppy p)).
Definition tree_t (ps : list prod) : term := balanced Pair Unit (map leaf_t ps).

Section Tree.
  Variable w : env.
  Variable V : value.
  Variable val : opnd -> Z * Z.

  Definition pv (o : opnd) (pt : part) : Z := part_val (fst (val o)) (snd (val o)) pt.
  Definition leaf_val (p : prod) : value := VPair (encode 8 (pv (px p) (ppx p))) (encode 8 (pv (py p) (ppy p))).
  Definition prod_val (p : prod) : Z := pv (px p) (ppx p) * pv (py p) (ppy p).

  Definition ops_ok (ps : list prod) : Prop := Forall (fun p => ow V (px p) (val (px p)) /\ ow V (py p) (val (py p))) ps.

  Lemma tree_eval ps : ops_ok ps -> eval w (tree_t ps) V = Some (balanced VPair VUnit (map leaf_val ps)).
  Proof.
    intros Hok. unfold tree_t, balanced. rewrite !length_map. apply eval_bal.
    induction Hok as [|p ps [Hx Hy] _ IH]; constructor; [|exact IH].
    unfold leaf_t, leaf_val. cbn [eval]. rewrite (part_eval w V _ _ _ Hx), (part_eval w V _ _ _ Hy). reflexivity.
  Qed.

  Lemma pv_word o pt : ow V o (val o) -> 0 <= pv o pt < 2 ^ 256.
  Proof. intros (H0 & H1 & _). apply part_word; assumption. Qed.
End Tree.

(** ** Sums modulo ρ or n_s *)

Definition zsum (xs : list Z) : Z := fold_right Z.add 0 xs.

Lemma zsum_pair_up xs : zsum (pair_up Z.add xs) = zsum xs.
Proof.
  unfold zsum. revert xs. fix IH 1. intros [|x [|y r]]; cbn [pair_up fold_right]; try reflexivity.
  rewrite IH. ring.
Qed.

Lemma psum_zsum fuel xs : (1 <= length xs <= fuel)%nat -> psum_fuel Z.add 0 fuel xs = zsum xs.
Proof.
  revert xs; induction fuel as [|f IH]; intros xs Hl; [lia|].
  destruct xs as [|x [|y r]]; cbn [length] in Hl; [lia | cbn; ring |].
  cbn [psum_fuel]. rewrite IH, zsum_pair_up; [reflexivity|].
  pose proof (pair_up_length Z.add (x :: y :: r) ltac:(cbn; lia)). cbn [length] in *. lia.
Qed.

Lemma zsum_nonneg xs : Forall (fun x => 0 <= x) xs -> 0 <= zsum xs.
Proof. unfold zsum. induction 1; cbn; lia. Qed.

(** The two families of jets: [false] the field's (mod ρ), [true] the scalars' (mod n_s). *)
Definition modm (m : bool) : Z := if m then n_s else p_s.
Definition add_t (m : bool) (a b : term) : term := Comp (Pair a b) (Jet (if m then ScalarAdd else FeAdd)).
Definition neg_t (m : bool) (a : term) : term := Comp a (Jet (if m then ScalarNegate else FeNegate)).
Definition mul_j (m : bool) : jet := if m then ScalarMultiply else FeMultiply.

Lemma modm_pos m : 0 < modm m.
Proof. destruct m; [apply n_s_bounds | apply p_s_bounds]. Qed.

Lemma mod_modm_word m x : 0 <= x mod modm m < 2 ^ 256.
Proof. destruct m; [apply mod_n_s_word | apply mod_p_s_word]. Qed.

(** [t] computes Y mod M, for an integer Y: a sum's terms, before the sum is reduced. *)
Definition ewm (w : env) (v : value) (M : Z) (t : term) (Y : Z) : Prop := ew w t v (Y mod M).

Lemma opp_mod A M : 0 < M -> (- (A mod M)) mod M = (- A) mod M.
Proof.
  intros HM. rewrite (Z.div_mod A M) at 2 by lia.
  replace (- (M * (A / M) + A mod M)) with (- (A mod M) + (- (A / M)) * M) by ring.
  rewrite Z.mod_add by lia. reflexivity.
Qed.

Section Ewm.
  Variable w : env.
  Variable v : value.
  Variable m : bool.

  Lemma ewm_add a b A B : ewm w v (modm m) a A -> ewm w v (modm m) b B -> ewm w v (modm m) (add_t m a b) (A + B).
  Proof.
    intros [HA1 HA2] [HB1 HB2]. pose proof (modm_pos m). split; [apply mod_modm_word|].
    unfold add_t. cbn [eval]. rewrite HA2, HB2. destruct m; cbn [modm] in *.
    - rewrite scalar_add_words by lia. rewrite <- Z.add_mod by lia. reflexivity.
    - rewrite fe_add_words by lia. rewrite <- Z.add_mod by lia. reflexivity.
  Qed.

  Lemma ewm_neg a A : ewm w v (modm m) a A -> ewm w v (modm m) (neg_t m a) (- A).
  Proof.
    intros [HA1 HA2]. pose proof (modm_pos m). split; [apply mod_modm_word|].
    unfold neg_t. cbn [eval]. rewrite HA2. destruct m; cbn [modm] in *.
    - rewrite scalar_negate_word by lia. rewrite opp_mod by lia. reflexivity.
    - rewrite fe_negate_word by lia. rewrite opp_mod by lia. reflexivity.
  Qed.

  Lemma ewm_kw k : ewm w v (modm m) (kw (k mod modm m)) k.
  Proof. split; [apply mod_modm_word | reflexivity]. Qed.

  Lemma ewm_psum ts Ys :
    Forall2 (ewm w v (modm m)) ts Ys -> ts <> [] -> ewm w v (modm m) (pairwise_sum (add_t m) Unit ts) (zsum Ys).
  Proof.
    intros H Hne. pose proof (Forall2_length H) as Hl.
    assert (Hlen : (1 <= length ts)%nat) by (destruct ts; [congruence | cbn; lia]).
    rewrite <- (psum_zsum (length ts) Ys) by lia. unfold pairwise_sum.
    apply (psum_forall2 (ewm w v (modm m)) (add_t m) Z.add Unit 0 (length ts) ewm_add); [exact H | lia].
  Qed.

  Lemma ewm_ext t A B : A mod modm m = B mod modm m -> ewm w v (modm m) t A -> ewm w v (modm m) t B.
  Proof. unfold ewm. intros E. rewrite E. auto. Qed.
End Ewm.

(** ** A column's lanes *)

Definition sel_c (c : nat) (s : bool) (p : prod) : bool := Nat.eqb (pc p) c && Bool.eqb (pneg p) s.

(** [Fp._dot]: the column's positive products summed, then, with negative ones, [add(neg(their sum), off)],
    or, with none, the offset alone if it is not 0; [0] for an empty lane. *)
Definition lane_t (m : bool) (c : nat) (off : Z) (ps : list prod) : term :=
  let ls := combine (balanced_paths (length ps)) ps in
  let jt (pp : list bool * prod) := at_path (fst pp) (Jet (mul_j m)) in
  let pos := map jt (filter (fun pp => sel_c c false (snd pp)) ls) in
  let neg := map jt (filter (fun pp => sel_c c true (snd pp)) ls) in
  let k := kw (off mod modm m) in
  let e := match pos with [] => None | _ => Some (pairwise_sum (add_t m) Unit pos) end in
  let e := match neg with
           | [] => if off =? 0 then e else Some (match e with None => k | Some e' => add_t m e' k end)
           | _ => let n := add_t m (neg_t m (pairwise_sum (add_t m) Unit neg)) k in
                  Some (match e with None => n | Some e' => add_t m e' n end)
           end in
  match e with None => kw 0 | Some e' => e' end.

Lemma filter_combine_snd {A B} (f : B -> bool) (xs : list A) (ys : list B) :
  length xs = length ys -> map snd (filter (fun xy => f (snd xy)) (combine xs ys)) = filter f ys.
Proof.
  revert ys; induction xs as [|x xs IH]; intros [|y ys] Hl; cbn in *; try (reflexivity || lia).
  destruct (f y); cbn; rewrite IH by lia; reflexivity.
Qed.

Lemma forall2_map_in {A B C} (R : B -> C -> Prop) (l : list A) (f : A -> B) (g : A -> C) :
  (forall a, In a l -> R (f a) (g a)) -> Forall2 R (map f l) (map g l).
Proof. induction l as [|a l IH]; intros H; constructor; [apply H; left; reflexivity | apply IH; intros; apply H; right; assumption]. Qed.

(** The lane's text from its two lists of product terms, and what it computes. *)
Definition lane_from (m : bool) (off : Z) (pos neg : list term) : term :=
  let k := kw (off mod modm m) in
  let e := match pos with [] => None | _ => Some (pairwise_sum (add_t m) Unit pos) end in
  let e := match neg with
           | [] => if off =? 0 then e else Some (match e with None => k | Some e' => add_t m e' k end)
           | _ => let n := add_t m (neg_t m (pairwise_sum (add_t m) Unit neg)) k in
                  Some (match e with None => n | Some e' => add_t m e' n end)
           end in
  match e with None => kw 0 | Some e' => e' end.

Lemma lane_combine w v m off P N YP YN :
  Forall2 (ewm w v (modm m)) P YP -> Forall2 (ewm w v (modm m)) N YN ->
  ewm w v (modm m) (lane_from m off P N) (zsum YP - zsum YN + off).
Proof.
  intros HP HN. pose proof (modm_pos m) as Hm.
  unfold lane_from.
  destruct P as [|p P']; destruct N as [|n N'].
  - inversion HP; inversion HN; subst. cbv beta iota zeta. cbn [zsum fold_right].
    destruct (off =? 0) eqn:Eo.
    + apply Z.eqb_eq in Eo; subst. unfold ewm, ew. replace (0 - 0 + 0) with 0 by ring.
      rewrite Z.mod_0_l by lia. split; [lia | reflexivity].
    + apply (ewm_ext w v m _ off); [f_equal; ring | apply ewm_kw].
  - inversion HP; subst. cbv beta iota zeta. cbn [zsum fold_right].
    apply (ewm_ext w v m _ (- zsum YN + off)); [f_equal; ring |].
    apply ewm_add; [apply ewm_neg, ewm_psum; [exact HN | discriminate] | apply ewm_kw].
  - inversion HN; subst. cbv beta iota zeta. cbn [zsum fold_right].
    destruct (off =? 0) eqn:Eo.
    + apply Z.eqb_eq in Eo; subst. apply (ewm_ext w v m _ (zsum YP)); [f_equal; ring |].
      apply ewm_psum; [exact HP | discriminate].
    + apply (ewm_ext w v m _ (zsum YP + off)); [f_equal; ring |].
      apply ewm_add; [apply ewm_psum; [exact HP | discriminate] | apply ewm_kw].
  - cbv beta iota zeta. apply (ewm_ext w v m _ (zsum YP + (- zsum YN + off))); [f_equal; ring |].
    apply ewm_add; [apply ewm_psum; [exact HP | discriminate] |].
    apply ewm_add; [apply ewm_neg, ewm_psum; [exact HN | discriminate] | apply ewm_kw].
Qed.

Lemma forall2_in_combine {A B} (R : A -> B -> Prop) xs ys x y :
  Forall2 R xs ys -> In (x, y) (combine xs ys) -> R x y /\ In y ys.
Proof.
  intros H. induction H as [|a b xs' ys' Hab H IH]; cbn [combine In]; [intros [] |].
  intros [E | Hin]; [injection E as <- <-; split; [exact Hab | left; reflexivity] |].
  destruct (IH Hin) as [G I]. split; [exact G | right; exact I].
Qed.

Section Lanes.
  Variable w : env.
  Variable V : value.
  Variable val : opnd -> Z * Z.
  Variable ps : list prod.
  Hypothesis Hok : ops_ok V val ps.
  Hypothesis Hne : ps <> [].

  Definition tree_val : value := balanced VPair VUnit (map (leaf_val val) ps).

  Definition col_sum (c : nat) (s : bool) : Z := zsum (map (prod_val val) (filter (sel_c c s) ps)).

  Lemma leaf_get : Forall2 (fun pth p => get_path pth tree_val = Some (leaf_val val p)) (balanced_paths (length ps)) ps.
  Proof.
    pose proof (balanced_paths_get (map (leaf_val val) ps)) as H.
    rewrite length_map in H. specialize (H ltac:(destruct ps; [congruence | discriminate])).
    unfold tree_val. generalize dependent (balanced VPair VUnit (map (leaf_val val) ps)). intros T H.
    clear -H. revert H. generalize (balanced_paths (length ps)). induction ps as [|p ps' IH]; intros pths H.
    - inversion H; constructor.
    - inversion H; subst. constructor; [assumption | apply IH; assumption].
  Qed.

  Lemma jet_leaf m pp :
    In pp (combine (balanced_paths (length ps)) ps) ->
    ewm w tree_val (modm m) (at_path (fst pp) (Jet (mul_j m))) (prod_val val (snd pp)).
  Proof.
    intros Hin. destruct pp as [pth p]. cbn [fst snd].
    pose proof leaf_get as LG.
    destruct (forall2_in_combine _ _ _ _ _ LG Hin) as [Hg Hin'].
    assert (Hw : ow V (px p) (val (px p)) /\ ow V (py p) (val (py p))) by (unfold ops_ok in Hok; rewrite Forall_forall in Hok; auto).
    destruct Hw as [Hx Hy]. pose proof (pv_word V val _ (ppx p) Hx). pose proof (pv_word V val _ (ppy p) Hy).
    split; [apply mod_modm_word|]. rewrite eval_at_path, Hg. unfold leaf_val, prod_val. cbn [eval]. destruct m.
    - rewrite scalar_multiply_words by lia. reflexivity.
    - rewrite fe_multiply_words by lia. reflexivity.
  Qed.

  Lemma jets_sel m c s :
    Forall2 (ewm w tree_val (modm m))
      (map (fun pp => at_path (fst pp) (Jet (mul_j m)))
           (filter (fun pp => sel_c c s (snd pp)) (combine (balanced_paths (length ps)) ps)))
      (map (prod_val val) (filter (sel_c c s) ps)).
  Proof.
    rewrite <- (filter_combine_snd (sel_c c s) (balanced_paths (length ps)) ps)
      by (exact (Forall2_length leaf_get)).
    rewrite map_map. apply forall2_map_in. intros pp Hin.
    apply filter_In in Hin. apply jet_leaf. exact (proj1 Hin).
  Qed.

  Theorem lane_eval m c off :
    ewm w tree_val (modm m) (lane_t m c off ps) (col_sum c false - col_sum c true + off).
  Proof. apply lane_combine; apply jets_sel. Qed.
End Lanes.

(** ** The values added after the products: the z lanes ([Fp._zlanes]) *)

(** A value added (or subtracted): its operand, and whether its first and second words have a non-zero bound
    ([Fp._zlanes] leaves out the parts whose bound is 0). *)
Record zop := { zo : opnd; zlo : bool; zhi : bool }.

(** [_zlanes.lane]: the positive parts summed, then minus the negative ones' sum, then the constant k. *)
Definition zlane_from (m : bool) (k : Z) (pos neg : list term) : option term :=
  let e := match pos with [] => None | _ => Some (pairwise_sum (add_t m) Unit pos) end in
  let e := match neg with
           | [] => e
           | _ => let n := neg_t m (pairwise_sum (add_t m) Unit neg) in
                  Some (match e with None => n | Some e' => add_t m e' n end)
           end in
  if k =? 0 then e
  else Some (match e with None => kw (k mod modm m) | Some e' => add_t m e' (kw (k mod modm m)) end).

Definition RHO_N : Z := p_s mod n_s.

Definition zparts (pt : part) (sel : zop -> bool) (l : list zop) : list term :=
  map (fun z => part_t (zo z) pt) (filter sel l).

Definition zl_t (plus minus : list zop) (nz : Z) : term :=
  let zp := zlane_from false nz (zparts PLo zlo plus) (zparts PLo zlo minus) in
  let zn := zlane_from true nz (zparts PLo zlo plus) (zparts PLo zlo minus) in
  let hn := zlane_from true 0 (zparts PHi zhi plus) (zparts PHi zhi minus) in
  let zn := match hn with
            | None => zn
            | Some h => let h' := Comp (Pair h (kw RHO_N)) (Jet ScalarMultiply) in
                        Some (match zn with None => h' | Some z' => add_t true z' h' end)
            end in
  Pair (match zp with Some e => e | None => kw 0 end) (match zn with Some e => e | None => kw 0 end).

(** [t] computes a word congruent to Y: a raw part of an operand, which the jets read reduced. *)
Definition ewr (w : env) (v : value) (M : Z) (t : term) (Y : Z) : Prop :=
  exists X, 0 <= X < 2 ^ 256 /\ eval w t v = Some (encode 8 X) /\ X mod M = Y mod M.

Section Ewr.
  Variable w : env.
  Variable v : value.
  Variable m : bool.

  Lemma ewm_ewr t Y : ewm w v (modm m) t Y -> ewr w v (modm m) t Y.
  Proof. intros [H1 H2]. exists (Y mod modm m). split; [exact H1|]. split; [exact H2|]. apply Z.mod_mod. pose proof (modm_pos m). lia. Qed.

  Lemma ewr_add a b A B : ewr w v (modm m) a A -> ewr w v (modm m) b B -> ewm w v (modm m) (add_t m a b) (A + B).
  Proof.
    intros (X & HX & Ea & EX) (Y & HY & Eb & EY). pose proof (modm_pos m). split; [apply mod_modm_word|].
    unfold add_t. cbn [eval]. rewrite Ea, Eb. replace ((A + B) mod modm m) with ((X + Y) mod modm m)
      by (rewrite Z.add_mod, EX, EY, <- Z.add_mod by lia; reflexivity).
    destruct m; cbn [modm]; [apply scalar_add_words | apply fe_add_words]; assumption.
  Qed.

  Lemma ewr_neg a A : ewr w v (modm m) a A -> ewm w v (modm m) (neg_t m a) (- A).
  Proof.
    intros (X & HX & Ea & EX). pose proof (modm_pos m). split; [apply mod_modm_word|].
    unfold neg_t. cbn [eval]. rewrite Ea.
    replace ((- A) mod modm m) with ((- X) mod modm m)
      by (rewrite <- (opp_mod A (modm m)), <- (opp_mod X (modm m)), EX by lia; reflexivity).
    destruct m; cbn [modm]; [apply scalar_negate_word | apply fe_negate_word]; assumption.
  Qed.

  Lemma ewr_kw k : ewr w v (modm m) (kw (k mod modm m)) k.
  Proof. apply ewm_ewr, ewm_kw. Qed.

  Lemma ewr_psum ts Ys :
    Forall2 (ewr w v (modm m)) ts Ys -> ts <> [] -> ewr w v (modm m) (pairwise_sum (add_t m) Unit ts) (zsum Ys).
  Proof.
    intros H Hne. pose proof (Forall2_length H) as Hl.
    assert (Hlen : (1 <= length ts)%nat) by (destruct ts; [congruence | cbn; lia]).
    rewrite <- (psum_zsum (length ts) Ys) by lia. unfold pairwise_sum.
    apply (psum_forall2 (ewr w v (modm m)) (add_t m) Z.add Unit 0 (length ts)); [| exact H | lia].
    intros a b A B Ha Hb. apply ewm_ewr, ewr_add; assumption.
  Qed.

  Lemma ewr_ext t A B : A mod modm m = B mod modm m -> ewr w v (modm m) t A -> ewr w v (modm m) t B.
  Proof. intros E (X & HX & Et & EX). exists X. rewrite <- E. auto. Qed.
End Ewr.

Lemma eval_pair_eq w a b v x y : eval w a v = Some x -> eval w b v = Some y -> eval w (Pair a b) v = Some (VPair x y).
Proof. intros Ha Hb. cbn [eval]. rewrite Ha, Hb. reflexivity. Qed.

Section ZLanes.
  Variable w : env.
  Variable V : value.
  Variable val : opnd -> Z * Z.

  (** The operands are elements, and a part left out is 0. *)
  Definition zops_ok (l : list zop) : Prop :=
    Forall (fun z => ow V (zo z) (val (zo z)) /\ (zlo z = false -> fst (val (zo z)) = 0) /\
                     (zhi z = false -> snd (val (zo z)) = 0)) l.

  Definition zsum_lo (l : list zop) : Z := zsum (map (fun z => fst (val (zo z))) l).
  Definition zsum_hi (l : list zop) : Z := zsum (map (fun z => snd (val (zo z))) l).

  (** The integer the z lanes stand for. *)
  Definition zexact (plus minus : list zop) (nz : Z) : Z :=
    zsum_lo plus + p_s * zsum_hi plus - (zsum_lo minus + p_s * zsum_hi minus) + nz.

  Lemma zlane_combine m k P N YP YN :
    Forall2 (ewr w V (modm m)) P YP -> Forall2 (ewr w V (modm m)) N YN ->
    match zlane_from m k P N with
    | Some e => ewr w V (modm m) e (zsum YP - zsum YN + k)
    | None => (zsum YP - zsum YN + k) mod modm m = 0
    end.
  Proof.
    intros HP HN. pose proof (modm_pos m) as Hm. unfold zlane_from.
    destruct P as [|p P']; destruct N as [|n N'];
      [inversion HP; inversion HN; subst | inversion HP; subst | inversion HN; subst | ];
      cbv beta iota zeta; cbn [zsum fold_right] in *;
      destruct (k =? 0) eqn:Ek; try (apply Z.eqb_eq in Ek; subst k).
    - rewrite Z.mod_0_l by lia. reflexivity.
    - apply (ewr_ext w V m _ k); [f_equal; ring | apply ewr_kw].
    - apply (ewr_ext w V m _ (- zsum YN)); [f_equal; ring |]. apply ewm_ewr, ewr_neg, ewr_psum; [exact HN | discriminate].
    - apply (ewr_ext w V m _ (- zsum YN + k)); [f_equal; ring |].
      apply ewm_ewr, ewr_add; [apply ewm_ewr, ewr_neg, ewr_psum; [exact HN | discriminate] | apply ewr_kw].
    - apply (ewr_ext w V m _ (zsum YP)); [f_equal; ring |]. apply ewr_psum; [exact HP | discriminate].
    - apply (ewr_ext w V m _ (zsum YP + k)); [f_equal; ring |].
      apply ewm_ewr, ewr_add; [apply ewr_psum; [exact HP | discriminate] | apply ewr_kw].
    - apply (ewr_ext w V m _ (zsum YP + - zsum YN)); [f_equal; ring |].
      apply ewm_ewr, ewr_add; [apply ewr_psum; [exact HP | discriminate] | apply ewm_ewr, ewr_neg, ewr_psum; [exact HN | discriminate]].
    - apply (ewr_ext w V m _ (zsum YP + - zsum YN + k)); [f_equal; ring |].
      apply ewm_ewr, ewr_add; [apply ewm_ewr, ewr_add; [apply ewr_psum; [exact HP | discriminate] | apply ewm_ewr, ewr_neg, ewr_psum; [exact HN | discriminate]] | apply ewr_kw].
  Qed.

  Lemma zparts_ewr m pt sel l :
    Forall (fun z => ow V (zo z) (val (zo z))) l ->
    Forall2 (ewr w V (modm m)) (zparts pt sel l)
            (map (fun z => part_val (fst (val (zo z))) (snd (val (zo z))) pt) (filter sel l)).
  Proof.
    intros H. unfold zparts. apply forall2_map_in. intros z Hin. apply filter_In in Hin. destruct Hin as [Hin _].
    rewrite Forall_forall in H. specialize (H z Hin).
    exists (part_val (fst (val (zo z))) (snd (val (zo z))) pt).
    split; [destruct H as (H0 & H1 & _); apply part_word; assumption |].
    split; [apply part_eval; exact H | reflexivity].
  Qed.

  (** A sum over the filtered parts is the sum over all, the left-out parts being 0. *)
  Lemma zsum_filter (sel : zop -> bool) (g : zop -> Z) l :
    Forall (fun z => sel z = false -> g z = 0) l -> zsum (map g (filter sel l)) = zsum (map g l).
  Proof.
    induction 1 as [|z l Hz Hl IH]; [reflexivity|]. cbn [filter].
    unfold zsum in *. destruct (sel z) eqn:E; cbn [map fold_right]; rewrite IH; [reflexivity|].
    rewrite (Hz eq_refl). ring.
  Qed.

  Lemma opt_ewr m (eo : option term) Y :
    match eo with Some e => ewr w V (modm m) e Y | None => Y mod modm m = 0 end ->
    ewr w V (modm m) (match eo with Some e => e | None => kw 0 end) Y.
  Proof.
    pose proof (modm_pos m). destruct eo as [e|]; [exact (fun H => H)|].
    intros H0. exists 0. split; [lia|]. split; [reflexivity|]. rewrite Z.mod_0_l by lia. symmetry. exact H0.
  Qed.

  Lemma ewr_rho_n h H : ewr w V (modm true) h H ->
    ewm w V (modm true) (Comp (Pair h (kw RHO_N)) (Jet ScalarMultiply)) (H * p_s).
  Proof.
    intros (X & HX & Eh & EX). pose proof n_s_bounds. cbn [modm] in *. split; [apply mod_n_s_word|].
    cbn [eval]. rewrite Eh. unfold kw. cbn [eval]. rewrite scalar_multiply_words by (unfold RHO_N; try apply mod_n_s_word; lia).
    f_equal. f_equal. unfold RHO_N. rewrite Z.mul_mod_idemp_r, Z.mul_mod, EX, <- Z.mul_mod by lia. reflexivity.
  Qed.

  Theorem zl_eval plus minus nz :
    zops_ok plus -> zops_ok minus ->
    exists ZP ZN, eval w (zl_t plus minus nz) V = Some (VPair (encode 8 ZP) (encode 8 ZN)) /\
      0 <= ZP < 2 ^ 256 /\ 0 <= ZN < 2 ^ 256 /\
      ZP mod p_s = zexact plus minus nz mod p_s /\ ZN mod n_s = zexact plus minus nz mod n_s.
  Proof.
    intros Hp Hm. pose proof p_s_bounds as Hps. pose proof n_s_bounds as Hns.
    assert (Op : Forall (fun z => ow V (zo z) (val (zo z))) plus) by (eapply Forall_impl; [|exact Hp]; intros z Hz; apply Hz).
    assert (Om : Forall (fun z => ow V (zo z) (val (zo z))) minus) by (eapply Forall_impl; [|exact Hm]; intros z Hz; apply Hz).
    assert (Llo : forall l, zops_ok l -> zsum (map (fun z => part_val (fst (val (zo z))) (snd (val (zo z))) PLo) (filter zlo l)) = zsum_lo l).
    { intros l Hl. cbn [part_val]. apply zsum_filter. eapply Forall_impl; [|exact Hl]. intros z (_ & Hz & _). exact Hz. }
    assert (Lhi : forall l, zops_ok l -> zsum (map (fun z => part_val (fst (val (zo z))) (snd (val (zo z))) PHi) (filter zhi l)) = zsum_hi l).
    { intros l Hl. cbn [part_val]. apply zsum_filter. eapply Forall_impl; [|exact Hl]. intros z (_ & _ & Hz). exact Hz. }
    pose proof (zlane_combine false nz _ _ _ _ (zparts_ewr false PLo zlo plus Op) (zparts_ewr false PLo zlo minus Om)) as Zp.
    pose proof (zlane_combine true nz _ _ _ _ (zparts_ewr true PLo zlo plus Op) (zparts_ewr true PLo zlo minus Om)) as Zn.
    pose proof (zlane_combine true 0 _ _ _ _ (zparts_ewr true PHi zhi plus Op) (zparts_ewr true PHi zhi minus Om)) as Hn.
    rewrite (Llo plus Hp), (Llo minus Hm) in Zp, Zn. rewrite (Lhi plus Hp), (Lhi minus Hm) in Hn.
    set (LO := zsum_lo plus - zsum_lo minus) in *. set (HI := zsum_hi plus - zsum_hi minus) in *.
    assert (Ez : zexact plus minus nz = LO + nz + HI * p_s) by (unfold zexact, LO, HI; ring).
    replace (HI + 0) with HI in Hn by ring.
    apply (opt_ewr false) in Zp. destruct Zp as (ZP & HZP & EZP & MZP). cbn [modm] in MZP.
    unfold zl_t.
    destruct (zlane_from true 0 (zparts PHi zhi plus) (zparts PHi zhi minus)) as [h|] eqn:Eh.
    - pose proof (ewr_rho_n h HI Hn) as Hh.
      destruct (zlane_from true nz (zparts PLo zlo plus) (zparts PLo zlo minus)) as [z'|] eqn:Ez'.
      + pose proof (ewr_add w V true z' _ (LO + nz) (HI * p_s) Zn (ewm_ewr w V true _ _ Hh)) as [HZ EZ].
        exists ZP, ((LO + nz + HI * p_s) mod n_s). cbn [modm] in EZ. rewrite (eval_pair_eq w _ _ V _ _ EZP EZ).
        split; [reflexivity|]. split; [exact HZP|]. split; [exact HZ|]. rewrite MZP, Ez.
        split; [rewrite Z.mod_add by lia; reflexivity | apply Z.mod_mod; lia].
      + cbn [modm] in Zn. destruct Hh as [HZ EZ]. exists ZP, ((HI * p_s) mod n_s). cbn [modm] in EZ. rewrite (eval_pair_eq w _ _ V _ _ EZP EZ).
        split; [reflexivity|]. split; [exact HZP|]. split; [exact HZ|]. rewrite MZP, Ez.
        split.
        * rewrite Z.mod_add by lia. reflexivity.
        * rewrite Z.mod_mod by lia. rewrite Z.add_mod, Zn, Z.add_0_l, Z.mod_mod by lia. reflexivity.
    - apply (opt_ewr true) in Zn. destruct Zn as (ZN & HZN & EZN & MZN). cbn [modm] in MZN, Hn.
      exists ZP, ZN. rewrite (eval_pair_eq w _ _ V _ _ EZP EZN). split; [reflexivity|]. split; [exact HZP|]. split; [exact HZN|].
      rewrite MZP, MZN, Ez. split.
      * rewrite Z.mod_add by lia. reflexivity.
      * rewrite (Z.add_mod (LO + nz) (HI * p_s) n_s), (Z.mul_mod HI p_s n_s), Hn, Z.mul_0_l, Z.mod_0_l, Z.add_0_r, Z.mod_mod by lia.
        reflexivity.
  Qed.
End ZLanes.

(** ** A sum of products: its parameters and its text ([Fp._dot]) *)

(** A term s x y of [Fp._plan]: the two operands, the sign, whether the first word of y is cut in halves, and
    which of its products are there (a product whose bound is 0 is left out). *)
Record dterm := { tx : opnd; ty : opnd; tneg : bool; tcut : bool; tmask : list bool }.

(** A term's products: (column, part of x, part of y). *)
Definition tparts (cut : bool) : list (nat * part * part) :=
  if cut then [(0, PLo, PL); (1, PLo, PH); (2, PLo, PHi); (2, PHi, PLo); (3, PHi, PHi)]%nat
  else [(0, PLo, PLo); (2, PLo, PHi); (2, PHi, PLo); (3, PHi, PHi)]%nat.

Definition expand (t : dterm) : list prod :=
  map (fun cab => {| pc := fst (fst cab); pneg := tneg t; px := tx t; ppx := snd (fst cab);
                     py := ty t; ppy := snd cab |})
      (map fst (filter snd (combine (tparts (tcut t)) (tmask t)))).

(** A dot: its terms, the column offsets (a multiple of q in total, with the z offset), the values added and
    subtracted after the products with the z offset nz, and whether it folds. *)
Record dotp := { dterms : list dterm; doff : Z * Z * Z * Z; dz : option (list zop * list zop * Z); dfold : bool }.

Definition prods_of (d : dotp) : list prod := flat_map expand (dterms d).
Definition has_h (d : dotp) : bool := existsb (fun p => Nat.eqb (pc p) 1) (prods_of d).
Definition off_c (d : dotp) (c : nat) : Z :=
  let '(o0, o1, o2, o3) := doff d in match c with 0%nat => o0 | 1%nat => o1 | 2%nat => o2 | _ => o3 end.
Definition has_z (d : dotp) : bool := match dz d with Some _ => true | None => false end.

Definition lanes2 (d : dotp) (c : nat) : list term :=
  [lane_t false c (off_c d c) (prods_of d); lane_t true c (off_c d c) (prods_of d)].

Definition groups_t (d : dotp) : term :=
  Pair (Pair (balanced Pair Unit (lanes2 d 0 ++ (if has_h d then lanes2 d 1 else [])))
             (balanced Pair Unit (lanes2 d 2)))
       (balanced Pair Unit (lanes2 d 3)).

Definition cols_t (d : dotp) : term :=
  let cols := Comp (tree_t (prods_of d)) (groups_t d) in
  match dz d with Some (pl, mi, nz) => Pair cols (zl_t pl mi nz) | None => cols end.

Definition red_t (d : dotp) : term :=
  Comp (Comp (Comp (cols_t d) (A_t (has_h d) (has_z d))) (D_t (has_h d) (has_z d))) (E_t (has_h d) (has_z d)).

Definition dot_t (d : dotp) : term :=
  if dfold d then Comp (Comp (Comp (red_t d) FOLD1) FOLD2) FOLD3 else Comp (red_t d) F.

(** ** What a dot computes *)

(** A column's weight in [Fp._dot]'s value c0 + 2^128 h + ρ c1 + ρ^2 c2. *)
Definition colw (c : nat) : Z :=
  match c with 0%nat => 1 | 1%nat => K128 | 2%nat => p_s | _ => p_s * p_s end.

Definition sgn (b : bool) : Z := if b then -1 else 1.

Section Value.
  Variable val : opnd -> Z * Z.

  Definition xval (o : opnd) : Z := fst (val o) + snd (val o) * p_s.

  (** The products of a term are its whole product, when the ones left out are 0. *)
  Definition mask_ok (t : dterm) : Prop :=
    length (tmask t) = length (tparts (tcut t)) /\
    Forall (fun cm => snd cm = false ->
              part_val (fst (val (tx t))) (snd (val (tx t))) (snd (fst (fst cm))) *
              part_val (fst (val (ty t))) (snd (val (ty t))) (snd (fst cm)) = 0)
           (combine (tparts (tcut t)) (tmask t)).

  Definition wsum (ps : list prod) : Z :=
    zsum (map (fun p => sgn (pneg p) * colw (pc p) * prod_val val p) ps).

  Lemma zsum_mask {A} (g : A -> Z) (l : list (A * bool)) :
    Forall (fun am => snd am = false -> g (fst am) = 0) l ->
    zsum (map g (map fst (filter snd l))) = zsum (map g (map fst l)).
  Proof.
    induction 1 as [|[a m] l Ha Hl IH]; [reflexivity|]. cbn [filter fst snd] in *.
    unfold zsum in *. destruct m; cbn [map fold_right fst]; rewrite IH; [reflexivity|].
    rewrite (Ha eq_refl). ring.
  Qed.

  Lemma map_fst_combine {A B} (xs : list A) (ys : list B) : length xs = length ys -> map fst (combine xs ys) = xs.
  Proof. revert ys; induction xs as [|x xs IH]; intros [|y ys] H; cbn in *; try (reflexivity || lia). f_equal. apply IH. lia. Qed.

  Lemma term_value t :
    0 <= fst (val (ty t)) < 2 ^ 256 -> mask_ok t ->
    wsum (expand t) = sgn (tneg t) * (xval (tx t) * xval (ty t)).
  Proof.
    intros Hy [Hl Hm]. unfold wsum, expand. rewrite map_map.
    set (g := fun cab : nat * part * part =>
                sgn (tneg t) * colw (fst (fst cab)) *
                (part_val (fst (val (tx t))) (snd (val (tx t))) (snd (fst cab)) *
                 part_val (fst (val (ty t))) (snd (val (ty t))) (snd cab))).
    transitivity (zsum (map g (map fst (filter snd (combine (tparts (tcut t)) (tmask t)))))).
    { unfold g, prod_val, pv. rewrite !map_map. reflexivity. }
    rewrite zsum_mask.
    2: { eapply Forall_impl; [|exact Hm]. intros cm H E. unfold g. cbn beta. rewrite (H E). ring. }
    rewrite map_fst_combine by (symmetry; exact Hl).
    unfold xval, g, K128. set (X0 := fst (val (tx t))). set (X1 := snd (val (tx t))).
    set (Y0 := fst (val (ty t))) in *. set (Y1 := snd (val (ty t))).
    assert (HY : Y0 = Y0 mod 2 ^ 128 + 2 ^ 128 * (Y0 / 2 ^ 128)) by (pose proof (Z.div_mod Y0 (2 ^ 128) ltac:(lia)); lia).
    destruct (tcut t); cbn [tparts map zsum fold_right fst snd part_val colw]; [| ring].
    set (YL := Y0 mod 2 ^ 128) in *. set (YH := Y0 / 2 ^ 128) in *. rewrite HY. unfold K128. ring.
  Qed.
End Value.

(** ** Helpers for the theorem *)

Section Sums.
  Variable val : opnd -> Z * Z.

  Lemma zsum_app xs ys : zsum (xs ++ ys) = zsum xs + zsum ys.
  Proof. unfold zsum. induction xs as [|x xs IH]; cbn; [ring | rewrite IH; ring]. Qed.

  Lemma wsum_flat ts : wsum val (flat_map expand ts) = zsum (map (fun t => wsum val (expand t)) ts).
  Proof. induction ts as [|t ts IH]; [reflexivity|]. cbn [flat_map map]. unfold wsum in *. rewrite map_app, zsum_app, IH. reflexivity. Qed.

  Definition cols_ok (ps : list prod) : Prop := Forall (fun p => (pc p < 4)%nat) ps.

  Lemma col_sum_cons c sg p ps :
    col_sum val (p :: ps) c sg = (if sel_c c sg p then prod_val val p else 0) + col_sum val ps c sg.
  Proof. unfold col_sum. cbn [filter]. destruct (sel_c c sg p); cbn [map zsum fold_right]; unfold zsum; cbn; ring. Qed.

  Lemma wsum_cons p ps : wsum val (p :: ps) = sgn (pneg p) * colw (pc p) * prod_val val p + wsum val ps.
  Proof. reflexivity. Qed.

  Lemma wsum_cols ps : cols_ok ps ->
    wsum val ps = colw 0 * (col_sum val ps 0 false - col_sum val ps 0 true) +
                  colw 1 * (col_sum val ps 1 false - col_sum val ps 1 true) +
                  colw 2 * (col_sum val ps 2 false - col_sum val ps 2 true) +
                  colw 3 * (col_sum val ps 3 false - col_sum val ps 3 true).
  Proof.
    induction 1 as [|p ps Hp Hps IH]; [reflexivity|].
    rewrite wsum_cons, !col_sum_cons, IH.
    destruct p as [c neg x a y b]; cbn [pc pneg] in *. unfold sel_c; cbn [pc pneg].
    assert (c = 0 \/ c = 1 \/ c = 2 \/ c = 3)%nat as Hc by lia.
    destruct Hc as [-> | [-> | [-> | ->]]]; destruct neg; cbn [Nat.eqb Bool.eqb andb sgn colw]; ring.
  Qed.

  Lemma expand_cols t : cols_ok (expand t).
  Proof.
    unfold cols_ok, expand. apply Forall_forall. intros p Hin. rewrite in_map_iff in Hin.
    destruct Hin as (cab & <- & Hin). cbn [pc]. rewrite in_map_iff in Hin. destruct Hin as (cm & <- & Hin).
    apply filter_In in Hin. destruct Hin as [Hin _]. destruct cm as [cab0 mb]. apply in_combine_l in Hin. cbn [fst].
    destruct (tcut t); cbn [tparts In] in Hin; repeat destruct Hin as [<- | Hin]; cbn; try lia; destruct Hin.
  Qed.

  Lemma prods_cols d : cols_ok (prods_of d).
  Proof. unfold cols_ok, prods_of. apply Forall_forall. intros p Hin. apply in_flat_map in Hin.
    destruct Hin as (t & _ & Hin). pose proof (expand_cols t) as H. unfold cols_ok in H. rewrite Forall_forall in H.
    exact (H p Hin). Qed.

  Lemma col_sum_noh d s : has_h d = false -> col_sum val (prods_of d) 1 s = 0.
  Proof.
    unfold has_h, col_sum. generalize (prods_of d). intros ps H. induction ps as [|p ps IH]; [reflexivity|].
    cbn [existsb] in H. apply orb_false_iff in H as [H1 H2]. cbn [filter]. unfold sel_c. rewrite H1. cbn [andb].
    apply IH; exact H2.
  Qed.
End Sums.

Lemma fadd_cong_r x a b : a mod p_s = b mod p_s -> fadd x a = fadd x b.
Proof. intros H. pose proof ps_pos. unfold fadd. rewrite (Z.add_mod x a), H, <- Z.add_mod by lia. reflexivity. Qed.

Lemma sadd_cong_r x a b : a mod n_s = b mod n_s -> sadd x a = sadd x b.
Proof. intros H. pose proof ns_pos. unfold sadd. rewrite (Z.add_mod x a), H, <- Z.add_mod by lia. reflexivity. Qed.

(** The reduction reads the z lanes modulo their moduli. *)
Lemma reduce2_lanes_zcong c0p c0n hp hn c1p c1n c2p c2n zp zn zp' zn' :
  zp mod p_s = zp' mod p_s -> zn mod n_s = zn' mod n_s ->
  reduce2_lanes c0p c0n hp hn c1p c1n c2p c2n zp zn = reduce2_lanes c0p c0n hp hn c1p c1n c2p c2n zp' zn'.
Proof.
  intros Hp Hn. unfold reduce2_lanes. cbv zeta.
  rewrite (fadd_cong_r _ zp zp' Hp), (sadd_cong_r _ zn zn' Hn). reflexivity.
Qed.

(** ** The theorem *)

Lemma toff_shift W T nz Z : (T + p_s * p_s * nz) mod q = 0 ->
  ((W + T) * R_inv + Z) mod q = (W * R_inv + (Z - nz)) mod q.
Proof.
  intros H. pose proof q_pos. apply Z.mod_divide in H; [|lia]. destruct H as [k Hk].
  replace ((W + T) * R_inv + Z) with (W * R_inv + Z - nz * (p_s * p_s * R_inv) + (k * R_inv) * q) by nia.
  rewrite Z.mod_add by lia.
  rewrite Zminus_mod, (Z.mul_mod nz), R_inv_spec, Z.mul_1_r, Z.mod_mod, <- Zminus_mod by lia.
  f_equal. ring.
Qed.

Section DotSpec.
  Variable w : env.
  Variable V : value.
  Variable val : opnd -> Z * Z.
  Variable d : dotp.

  Hypothesis Hops : ops_ok V val (prods_of d).
  Hypothesis Hne : prods_of d <> [].
  Hypothesis Hmask : Forall (mask_ok val) (dterms d).
  Hypothesis Hty : Forall (fun t => 0 <= fst (val (ty t)) < 2 ^ 256) (dterms d).
  Hypothesis Hzops : match dz d with Some (pl, mi, _) => zops_ok V val pl /\ zops_ok V val mi | None => True end.
  Hypothesis Hoff1 : has_h d = false -> off_c d 1 = 0.

  Definition Ccol (c : nat) : Z := col_sum val (prods_of d) c false - col_sum val (prods_of d) c true + off_c d c.
  Definition zval : Z := match dz d with Some (pl, mi, nz) => zexact val pl mi nz | None => 0 end.
  Definition znz : Z := match dz d with Some (_, _, nz) => nz | None => 0 end.

  Definition cols_lanes (zp zn : Z) : value :=
    lanes_val (has_h d) (has_z d) (Ccol 0 mod p_s) (Ccol 0 mod n_s) (Ccol 1 mod p_s) (Ccol 1 mod n_s)
              (Ccol 2 mod p_s) (Ccol 2 mod n_s) (Ccol 3 mod p_s) (Ccol 3 mod n_s) zp zn.

  Let lane m c : eval w (lane_t m c (off_c d c) (prods_of d)) (tree_val val (prods_of d)) = Some (encode 8 (Ccol c mod modm m)).
  Proof. exact (proj2 (lane_eval w V val (prods_of d) Hops Hne m c (off_c d c))). Qed.

  Lemma cols_eval : exists zp zn,
    0 <= zp < 2 ^ 256 /\ 0 <= zn < 2 ^ 256 /\
    (has_z d = true -> zp mod p_s = zval mod p_s /\ zn mod n_s = zval mod n_s) /\
    eval w (cols_t d) V = Some (cols_lanes zp zn).
  Proof.
    assert (HG : eval w (groups_t d) (tree_val val (prods_of d)) =
                 Some (lanes_val (has_h d) false (Ccol 0 mod p_s) (Ccol 0 mod n_s) (Ccol 1 mod p_s) (Ccol 1 mod n_s)
                         (Ccol 2 mod p_s) (Ccol 2 mod n_s) (Ccol 3 mod p_s) (Ccol 3 mod n_s) 0 0)).
    { unfold groups_t, lanes2, lanes_val.
      destruct (has_h d); cbn [app balanced length bal_fuel firstn skipn Nat.div2];
        repeat (apply eval_pair_eq); try (apply lane).
      all: cbn [modm]; reflexivity. }
    assert (HC : eval w (Comp (tree_t (prods_of d)) (groups_t d)) V =
                 Some (lanes_val (has_h d) false (Ccol 0 mod p_s) (Ccol 0 mod n_s) (Ccol 1 mod p_s) (Ccol 1 mod n_s)
                         (Ccol 2 mod p_s) (Ccol 2 mod n_s) (Ccol 3 mod p_s) (Ccol 3 mod n_s) 0 0))
      by (rewrite (eval_comp_eq w _ _ V _ (tree_eval w V val (prods_of d) Hops)); exact HG).
    unfold cols_t, cols_lanes, has_z, zval in *.
    destruct (dz d) as [[[pl mi] nz]|].
    - destruct Hzops as [Hp Hm]. destruct (zl_eval w V val pl mi nz Hp Hm) as (ZP & ZN & EZ & HP & HN & MP & MN).
      exists ZP, ZN. split; [exact HP|]. split; [exact HN|]. split; [intros _; split; assumption|].
      rewrite (eval_pair_eq w _ _ V _ _ HC EZ). reflexivity.
    - exists 0, 0. split; [lia|]. split; [lia|]. split; [discriminate|]. exact HC.
  Qed.

  Hypotheses (HC0 : 0 <= Ccol 0) (HCh : 0 <= Ccol 1 < CRT_RANGE) (HC1 : 0 <= Ccol 2) (HC2 : 0 <= Ccol 3)
             (Hz : 0 <= zval).
  Hypotheses (HT : red_tmax (Ccol 0) (Ccol 1) < n_s) (HT2 : red_t2max (Ccol 0) (Ccol 1) (Ccol 2) < n_s)
             (HZ : red_zmax (Ccol 0) (Ccol 1) (Ccol 2) (Ccol 3) zval < CRT_RANGE).
  Hypothesis Hoff : (off_c d 0 + K128 * off_c d 1 + p_s * off_c d 2 + p_s * p_s * off_c d 3 + p_s * p_s * znz) mod q = 0.
  Hypothesis Hfold : dfold d = true -> snd (reduce2 (Ccol 0) (Ccol 1) (Ccol 2) (Ccol 3) zval) + Constants.FOLD1 < n_s.

  Definition dot_value : Z := zsum (map (fun t => sgn (tneg t) * (xval val (tx t) * xval val (ty t))) (dterms d)).
  Definition RZ : Z := red_zmax (Ccol 0) (Ccol 1) (Ccol 2) (Ccol 3) zval.

  Lemma value_eq :
    Ccol 0 + K128 * Ccol 1 + p_s * Ccol 2 + p_s * p_s * Ccol 3 =
    dot_value + (off_c d 0 + K128 * off_c d 1 + p_s * off_c d 2 + p_s * p_s * off_c d 3).
  Proof.
    pose proof (wsum_cols val (prods_of d) (prods_cols d)) as W.
    unfold prods_of in W at 1. rewrite wsum_flat in W.
    assert (Et : map (fun t => wsum val (expand t)) (dterms d) =
                 map (fun t => sgn (tneg t) * (xval val (tx t) * xval val (ty t))) (dterms d)).
    { apply map_ext_in. intros t Hin. apply term_value.
      - rewrite Forall_forall in Hty. apply Hty, Hin.
      - rewrite Forall_forall in Hmask. apply Hmask, Hin. }
    rewrite Et in W. fold dot_value in W. unfold Ccol, colw in *. lia.
  Qed.

  Theorem dot_spec :
    exists Z0 Z1, eval w (dot_t d) V = Some (elem Z0 Z1) /\ 0 <= Z0 < 2 ^ 256 /\ 0 <= Z1 < 2 ^ 256 /\
      (if dfold d then Z0 <= FOLD0 /\ Z1 <= RZ / p_s + Constants.FOLD1 else Z0 < p_s /\ Z0 + Z1 * p_s <= RZ) /\
      (Z0 + Z1 * p_s) mod q = (dot_value * R_inv + (zval - znz)) mod q.
  Proof.
    pose proof ps_pos as Hps. pose proof ns_pos as Hns. pose proof q_pos as Hq. pose proof p_s_bounds as Hpsb.
    destruct cols_eval as (zp & zn & Hzp & Hzn & Hzc & Hcols).
    pose proof (core_eval w (has_h d) (has_z d) (cols_t d) V (Ccol 0 mod p_s) (Ccol 0 mod n_s) (Ccol 1 mod p_s)
                  (Ccol 1 mod n_s) (Ccol 2 mod p_s) (Ccol 2 mod n_s) (Ccol 3 mod p_s) (Ccol 3 mod n_s) zp zn
                  (mod_p_s_word _) (mod_n_s_word _) (mod_p_s_word _) (mod_n_s_word _) (mod_p_s_word _)
                  (mod_n_s_word _) (mod_p_s_word _) (mod_n_s_word _) Hzp Hzn Hcols) as Hcore.
    cbv zeta in Hcore.
    set (L := red_lanes (has_h d) (has_z d) (Ccol 0 mod p_s) (Ccol 0 mod n_s) (Ccol 1 mod p_s) (Ccol 1 mod n_s)
                (Ccol 2 mod p_s) (Ccol 2 mod n_s) (Ccol 3 mod p_s) (Ccol 3 mod n_s) zp zn) in Hcore.
    set (R := reduce2 (Ccol 0) (Ccol 1) (Ccol 2) (Ccol 3) zval).
    assert (ER : fin L = R).
    { unfold L, R. change (fin (red_lanes ?h ?z ?a ?b ?c ?e ?f ?g ?i ?j ?k ?l)) with (reduce2_var h z a b c e f g i j k l).
      pose proof (Z.mod_pos_bound (Ccol 0) p_s Hps). pose proof (Z.mod_pos_bound (Ccol 0) n_s Hns).
      pose proof (Z.mod_pos_bound (Ccol 2) p_s Hps). pose proof (Z.mod_pos_bound (Ccol 2) n_s Hns).
      rewrite reduce2_var_eq by lia. unfold reduce2.
      assert (Hh : has_h d = false -> Ccol 1 = 0).
      { intros E. unfold Ccol. rewrite !(col_sum_noh val d _ E), (Hoff1 E). reflexivity. }
      destruct (has_h d) eqn:Eh; [| rewrite (Hh eq_refl), Z.mod_0_l, Z.mod_0_l by lia];
        (destruct (has_z d) eqn:Ez;
         [ apply reduce2_lanes_zcong; rewrite Z.mod_mod by lia; [exact (proj1 (Hzc eq_refl)) | exact (proj2 (Hzc eq_refl))]
         | unfold zval, has_z in *; destruct (dz d); [discriminate Ez | rewrite Z.mod_0_l, Z.mod_0_l by lia; reflexivity]]). }
    pose proof (reduce2_words (Ccol 0) (Ccol 1) (Ccol 2) (Ccol 3) zval HC0 HCh HC1 HC2 Hz HT HT2 HZ) as Hw.
    pose proof (reduce2_mod_q (Ccol 0) (Ccol 1) (Ccol 2) (Ccol 3) zval HC0 HCh HC1 HC2 Hz HT HT2 HZ) as Hm.
    cbv zeta in Hw, Hm. fold R in Hw, Hm. destruct Hw as (HR0 & HR1 & HRb).
    rewrite value_eq in Hm. rewrite (toff_shift _ _ _ _ Hoff) in Hm.
    assert (HL : 0 <= fst L < p_s) by (unfold L, red_lanes; cbn [fst]; unfold fadd; apply Z.mod_pos_bound; lia).
    assert (HLn : 0 <= snd L < 2 ^ 256) by (unfold L, red_lanes; cbn [snd]; unfold sadd; apply mod_n_s_word).
    assert (EL0 : fst R = fst L) by (rewrite <- ER; reflexivity).
    assert (EL1 : snd R = snd (fin L)) by (rewrite <- ER; reflexivity).
    pose proof (proj1 (Z.mod_pos_bound _ _ Hns) : 0 <= snd (fin L) mod n_s) as _.
    assert (HR1w : snd R < 2 ^ 256) by (rewrite EL1; unfold fin, smul; cbn [snd]; apply mod_n_s_word).
    unfold dot_t, red_t.
    destruct (dfold d) eqn:Ef.
    - pose proof (fold_eval w _ V (fst L) (snd L) HL HLn Hcore) as Hf.
      cbv zeta in Hf.
      replace (snd (fin (fst L, snd L))) with (snd R) in Hf by (rewrite EL1, <- surjective_pairing; reflexivity).
      rewrite <- EL0 in Hf.
      destruct (fold2_spec (fst R) (snd R) ltac:(lia) ltac:(lia) ltac:(pose proof (Hfold eq_refl) as HFo; fold R in HFo; exact HFo)) as (Ef2 & HF0 & HFB & HFq).
      rewrite Ef2 in Hf. cbv zeta in Hf. cbn [fst snd] in Hf.
      set (t := fst R / FOLD_UNIT) in *.
      set (ab := nth (Z.to_nat t) FOLD (0, 0)) in *.
      do 2 eexists. split; [unfold elem; exact Hf|]. pose proof FOLD0_bounds. pose proof FOLD1_bounds. pose proof n_s_bounds.
      pose proof (Hfold eq_refl) as HFo. fold R in HFo.
      split; [lia|]. split; [lia|]. split.
      + split; [lia|]. assert (snd R <= RZ / p_s) by (apply Z.div_le_lower_bound; [lia | unfold RZ; nia]). lia.
      + rewrite HFq. exact Hm.
    - pose proof (fin_eval w _ V (fst L) (snd L) (ltac:(pose proof p_s_bounds; lia)) HLn Hcore) as Hf.
      replace (fin (fst L, snd L)) with R in Hf by (rewrite <- ER, <- surjective_pairing; reflexivity).
      do 2 eexists. split; [unfold elem; exact Hf|]. split; [lia|]. split; [lia|]. split.
      + split; [lia | unfold RZ; lia].
      + exact Hm.
  Qed.
End DotSpec.

(** ** A sum without products ([Fp._lin], its word-by-word path) *)

(** [t] computes a word congruent to Y that is either below the modulus (a jet's output) or Y itself (one raw part). *)
Definition ewe (w : env) (v : value) (M : Z) (t : term) (Y : Z) : Prop :=
  exists X, 0 <= X < 2 ^ 256 /\ eval w t v = Some (encode 8 X) /\ X mod M = Y mod M /\ (X < M \/ X = Y).

Section Ewe.
  Variable w : env.
  Variable v : value.
  Variable m : bool.

  Lemma ewe_ewr t Y : ewe w v (modm m) t Y -> ewr w v (modm m) t Y.
  Proof. intros (X & H1 & H2 & H3 & _). exists X. auto. Qed.

  Lemma ewm_ewe t Y : ewm w v (modm m) t Y -> ewe w v (modm m) t Y.
  Proof.
    intros [H1 H2]. pose proof (modm_pos m). exists (Y mod modm m). split; [exact H1|]. split; [exact H2|].
    split; [apply Z.mod_mod; lia | left; apply Z.mod_pos_bound; lia].
  Qed.

  Lemma ewe_add a b A B : ewe w v (modm m) a A -> ewe w v (modm m) b B -> ewe w v (modm m) (add_t m a b) (A + B).
  Proof. intros Ha Hb. apply ewm_ewe, ewr_add; apply ewe_ewr; assumption. Qed.

  Lemma ewe_psum ts Ys :
    Forall2 (ewe w v (modm m)) ts Ys -> ts <> [] -> ewe w v (modm m) (pairwise_sum (add_t m) Unit ts) (zsum Ys).
  Proof.
    intros H Hne. pose proof (Forall2_length H) as Hl.
    assert (Hlen : (1 <= length ts)%nat) by (destruct ts; [congruence | cbn; lia]).
    rewrite <- (psum_zsum (length ts) Ys) by lia. unfold pairwise_sum.
    apply (psum_forall2 (ewe w v (modm m)) (add_t m) Z.add Unit 0 (length ts)); [| exact H | lia].
    intros a b A B Ha Hb. apply ewe_add; assumption.
  Qed.

  Lemma ewe_ext t A B : A = B -> ewe w v (modm m) t A -> ewe w v (modm m) t B.
  Proof. intros ->. auto. Qed.

  Lemma ewe_neg a A : ewe w v (modm m) a A -> ewe w v (modm m) (neg_t m a) (- A).
  Proof. intros Ha. apply ewm_ewe, ewr_neg, ewe_ewr, Ha. Qed.

  Lemma ewe_kw k : ewe w v (modm m) (kw (k mod modm m)) k.
  Proof. apply ewm_ewe, ewm_kw. Qed.

  Lemma zlane_combine_e k P N YP YN :
    Forall2 (ewe w v (modm m)) P YP -> Forall2 (ewe w v (modm m)) N YN ->
    match zlane_from m k P N with
    | Some e => ewe w v (modm m) e (zsum YP - zsum YN + k)
    | None => zsum YP - zsum YN + k = 0
    end.
  Proof.
    intros HP HN. pose proof (modm_pos m) as Hm. unfold zlane_from.
    destruct P as [|p P']; destruct N as [|n N'];
      [inversion HP; inversion HN; subst | inversion HP; subst | inversion HN; subst | ];
      cbv beta iota zeta; cbn [zsum fold_right] in *;
      destruct (k =? 0) eqn:Ek; try (apply Z.eqb_eq in Ek; subst k).
    - reflexivity.
    - apply (ewe_ext _ k); [ring | apply ewe_kw].
    - apply (ewe_ext _ (- zsum YN)); [ring |]. apply ewe_neg, ewe_psum; [exact HN | discriminate].
    - apply (ewe_ext _ (- zsum YN + k)); [ring |].
      apply ewe_add; [apply ewe_neg, ewe_psum; [exact HN | discriminate] | apply ewe_kw].
    - apply (ewe_ext _ (zsum YP)); [ring |]. apply ewe_psum; [exact HP | discriminate].
    - apply (ewe_ext _ (zsum YP + k)); [ring |].
      apply ewe_add; [apply ewe_psum; [exact HP | discriminate] | apply ewe_kw].
    - apply (ewe_ext _ (zsum YP + - zsum YN)); [ring |].
      apply ewe_add; [apply ewe_psum; [exact HP | discriminate] | apply ewe_neg, ewe_psum; [exact HN | discriminate]].
    - apply (ewe_ext _ (zsum YP + - zsum YN + k)); [ring |].
      apply ewe_add; [apply ewe_add; [apply ewe_psum; [exact HP | discriminate] | apply ewe_neg, ewe_psum; [exact HN | discriminate]] | apply ewe_kw].
  Qed.
End Ewe.

(** [Fp._lin]'s text: the first words summed with the field's jets, the second words with the scalars', each with
    the subtracted ones' sum negated and the offset (k0, k1), a multiple of q. *)
Definition lane_or0 (eo : option term) : term := match eo with Some e => e | None => kw 0 end.

Definition lin_t (plus minus : list zop) (k0 k1 : Z) : term :=
  Pair (lane_or0 (zlane_from false k0 (zparts PLo zlo plus) (zparts PLo zlo minus)))
       (lane_or0 (zlane_from true k1 (zparts PHi zhi plus) (zparts PHi zhi minus))).

Section LinSpec.
  Variable w : env.
  Variable V : value.
  Variable val : opnd -> Z * Z.
  Variables (plus minus : list zop) (k0 k1 : Z).
  Hypotheses (Hp : zops_ok V val plus) (Hm : zops_ok V val minus).

  Definition lin_lo : Z := zsum_lo val plus - zsum_lo val minus + k0.
  Definition lin_hi : Z := zsum_hi val plus - zsum_hi val minus + k1.

  Hypotheses (HL : 0 <= lin_lo < p_s) (HH : 0 <= lin_hi < n_s).

  Lemma zparts_ewe m pt sel l :
    Forall (fun z => ow V (zo z) (val (zo z))) l ->
    Forall2 (ewe w V (modm m)) (zparts pt sel l)
            (map (fun z => part_val (fst (val (zo z))) (snd (val (zo z))) pt) (filter sel l)).
  Proof.
    intros H. unfold zparts. apply forall2_map_in. intros z Hin. apply filter_In in Hin. destruct Hin as [Hin _].
    rewrite Forall_forall in H. specialize (H z Hin).
    exists (part_val (fst (val (zo z))) (snd (val (zo z))) pt).
    split; [destruct H as (H0 & H1 & _); apply part_word; assumption |].
    split; [apply part_eval; exact H | split; [reflexivity | right; reflexivity]].
  Qed.

  Lemma lane_exact m eo Y :
    0 <= Y < modm m ->
    match eo with Some e => ewe w V (modm m) e Y | None => Y = 0 end ->
    eval w (lane_or0 eo) V = Some (encode 8 Y).
  Proof.
    intros HY H. pose proof (modm_pos m). destruct eo as [e|]; cbn [lane_or0].
    - destruct H as (X & HX & Ee & EX & [Hlt | ->]); [| exact Ee].
      rewrite Ee. rewrite (Z.mod_small X), (Z.mod_small Y) in EX by lia. subst. reflexivity.
    - subst. reflexivity.
  Qed.

  Theorem lin_spec : eval w (lin_t plus minus k0 k1) V = Some (elem lin_lo lin_hi).
  Proof.
    assert (Op : Forall (fun z => ow V (zo z) (val (zo z))) plus) by (eapply Forall_impl; [|exact Hp]; intros z Hz; apply Hz).
    assert (Om : Forall (fun z => ow V (zo z) (val (zo z))) minus) by (eapply Forall_impl; [|exact Hm]; intros z Hz; apply Hz).
    assert (Llo : forall l, zops_ok V val l -> zsum (map (fun z => part_val (fst (val (zo z))) (snd (val (zo z))) PLo) (filter zlo l)) = zsum_lo val l).
    { intros l Hl. cbn [part_val]. apply zsum_filter. eapply Forall_impl; [|exact Hl]. intros z (_ & Hz & _). exact Hz. }
    assert (Lhi : forall l, zops_ok V val l -> zsum (map (fun z => part_val (fst (val (zo z))) (snd (val (zo z))) PHi) (filter zhi l)) = zsum_hi val l).
    { intros l Hl. cbn [part_val]. apply zsum_filter. eapply Forall_impl; [|exact Hl]. intros z (_ & _ & Hz). exact Hz. }
    pose proof (zlane_combine_e w V false k0 _ _ _ _ (zparts_ewe false PLo zlo plus Op) (zparts_ewe false PLo zlo minus Om)) as Lo.
    pose proof (zlane_combine_e w V true k1 _ _ _ _ (zparts_ewe true PHi zhi plus Op) (zparts_ewe true PHi zhi minus Om)) as Hi.
    rewrite (Llo plus Hp), (Llo minus Hm) in Lo. rewrite (Lhi plus Hp), (Lhi minus Hm) in Hi.
    fold lin_lo in Lo. fold lin_hi in Hi.
    unfold lin_t, elem. apply eval_pair_eq.
    - apply (lane_exact false); [exact HL | exact Lo].
    - apply (lane_exact true); [exact HH | exact Hi].
  Qed.

  (** In F_q, with a multiple of q as the offset: the sum minus the subtracted values. *)
  Lemma lin_value : (k0 + k1 * p_s) mod q = 0 ->
    (lin_lo + lin_hi * p_s) mod q =
    (zsum_lo val plus + p_s * zsum_hi val plus - (zsum_lo val minus + p_s * zsum_hi val minus)) mod q.
  Proof.
    intros Hk. pose proof q_pos. unfold lin_lo, lin_hi.
    replace (zsum_lo val plus - zsum_lo val minus + k0 + (zsum_hi val plus - zsum_hi val minus + k1) * p_s)
      with (zsum_lo val plus + p_s * zsum_hi val plus - (zsum_lo val minus + p_s * zsum_hi val minus) + (k0 + k1 * p_s)) by ring.
    rewrite Z.add_mod, Hk, Z.add_0_r, Z.mod_mod by lia. reflexivity.
  Qed.
End LinSpec.
