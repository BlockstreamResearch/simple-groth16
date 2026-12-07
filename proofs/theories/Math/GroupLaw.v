(** * The group law of y^2 = x^3 + b (M6a), over any field with 2, 3, b nonzero

    Points: [option (K * K)], [None] the point at infinity; [add] by the affine chord and tangent formulas
    of [Math/Curves.v] ([aff_add], [aff_dbl]); [neg] (x, y) = (x, -y); [oc]: on the curve.  The identities
    are checked by MathComp's [field] (and [ring]) modulo the curve equations ([field: Hp Hq], since
    MathComp 2.6 has algebra-tactics built in), its nonzero side conditions by [nz].
    Done: identity ([add0p], [addp0]), inverse ([addN]), closure ([oc_add]), commutativity ([addC]),
    [neg_add], cancellation ([cancel]: (P + Q) + (-Q) = P; when the chord through P, Q meets the curve again
    at x_Q it is tangent there: [chord_tan_slope], so P = 2(-Q), [chord_tan]; y_Q = 0 would force b = 0,
    [chord_y0]), associativity ([addA]).
    Associativity: the inverse cases reduce to [cancel] ([addNK], [add_eq0], [addI]); otherwise each of the
    four sums is a chord or a tangent ([add_kind]), and every possible combination is one of eight
    [field] identities [idA1]..[idA8] (the two kinds not covered are impossible, as P + Q = Q or Q + R = Q
    would make a point infinite; when both inner sums are doublings, [addC]).  Nested nonzero side
    conditions are closed by [nzp] with cofactors found numerically. *)

From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq ssralg ring_tactic field_tactic.
From Groth16 Require Import Math.Curves.
Set Implicit Arguments. Unset Strict Implicit. Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.

(** Nonzero side conditions of [field]: a hypothesis times a known nonzero factor (squared). *)
Section NZ.
Variable K : fieldType.
Lemma nz_eq (h e : K) : h != 0 -> h = e -> e != 0. Proof. by move=> H <-. Qed.
Lemma nz_eqN (h e : K) : h != 0 -> - h = e -> e != 0. Proof. by move=> H <-; rewrite oppr_eq0. Qed.
Lemma nz_mul1 (h d e : K) : h != 0 -> d != 0 -> h * d = e -> e != 0. Proof. by move=> H D <-; rewrite mulf_neq0. Qed.
Lemma nz_mul1N (h d e : K) : h != 0 -> d != 0 -> - (h * d) = e -> e != 0.
Proof. by move=> H D <-; rewrite oppr_eq0 mulf_neq0. Qed.
Lemma nz_mul2 (h d e : K) : h != 0 -> d != 0 -> h * d ^+ 2 = e -> e != 0.
Proof. by move=> H D <-; rewrite mulf_neq0 // expf_neq0. Qed.
Lemma nz_mul2N (h d e : K) : h != 0 -> d != 0 -> - (h * d ^+ 2) = e -> e != 0.
Proof. by move=> H D <-; rewrite oppr_eq0 mulf_neq0 // expf_neq0. Qed.
End NZ.

Ltac nz := first [ done
  | match goal with H : is_true (?h != 0) |- is_true (?e != 0) =>
      first [ apply: (nz_eq H); field | apply: (nz_eqN H); field
            | match goal with D : is_true (?d != 0) |- _ =>
                first [ apply: (nz_mul2 H D); field | apply: (nz_mul2N H D); field
                      | apply: (nz_mul1 H D); field | apply: (nz_mul1N H D); field ] end ] end ].

Section GroupLaw.
Variables (K : fieldType) (b : K).
Hypotheses (H2 : (2%:R : K) != 0) (H3 : (3%:R : K) != 0) (Hb : b != 0).

Local Notation pt := (option (K * K)).
Definition oc (P : pt) : Prop := if P is Some p then on_curve b p else True.
Definition neg (P : pt) : pt := if P is Some p then Some (p.1, - p.2) else None.
Definition add (P Q : pt) : pt :=
  match P, Q with
  | None, _ => Q
  | Some _, None => P
  | Some p, Some q => if p.1 == q.1 then (if p.2 == - q.2 then None else Some (aff_dbl p)) else Some (aff_add p q)
  end.

Lemma add0p P : add None P = P. Proof. by []. Qed.
Lemma addp0 P : add P None = P. Proof. by case: P. Qed.
Lemma negK P : neg (neg P) = P. Proof. by case: P => [[x y]|] //=; rewrite opprK. Qed.
Lemma oc_neg P : oc P -> oc (neg P). Proof. by case: P => [[x y]|] //=; rewrite /on_curve /= sqrrN. Qed.
Lemma addN P : add P (neg P) = None. Proof. by case: P => [[x y]|] //=; rewrite eqxx opprK eqxx. Qed.

(** Two points of the curve with the same x: y's equal or opposite. *)
Lemma same_x x1 y1 x2 y2 : on_curve b (x1, y1) -> on_curve b (x2, y2) -> x1 = x2 -> y1 = y2 \/ y1 = - y2.
Proof.
  rewrite /on_curve /= => Hp Hq Hx. have : (y1 - y2) * (y1 + y2) = 0 by rewrite -Hx in Hq; ring: Hp Hq.
  move/eqP; rewrite mulf_eq0 subr_eq0 addr_eq0 => /orP [/eqP -> | /eqP ->]; by [left | right].
Qed.

Lemma on_aff_add x1 y1 x2 y2 : on_curve b (x1, y1) -> on_curve b (x2, y2) -> x1 != x2 -> on_curve b (aff_add (x1, y1) (x2, y2)).
Proof.
  rewrite /on_curve /aff_add /add_x /add_l; cbn [fst snd] => Hp Hq Hx.
  have Hd : x2 - x1 != 0 by rewrite subr_eq0 eq_sym. field: Hp Hq.
Qed.

Lemma on_aff_dbl x y : on_curve b (x, y) -> y != 0 -> on_curve b (aff_dbl (x, y)).
Proof. rewrite /on_curve /aff_dbl /dbl_x /dbl_l; cbn [fst snd] => Hp Hy. field: Hp. Qed.

Lemma oc_add P Q : oc P -> oc Q -> oc (add P Q).
Proof.
  case: P Q => [[x1 y1]|] [[x2 y2]|] //= Hp Hq. case: (eqVneq x1 x2) => Hx.
  - case: (eqVneq y1 (- y2)) => Hy //. apply: on_aff_dbl => //. apply: contraNneq Hy => Hy0.
    case: (same_x Hp Hq Hx) => E; last by rewrite E. by rewrite Hy0 -E Hy0 oppr0.
  - exact: on_aff_add.
Qed.

Lemma aff_addC (x1 y1 x2 y2 : K) : x1 != x2 -> aff_add (x1, y1) (x2, y2) = aff_add (x2, y2) (x1, y1).
Proof.
  move=> Hx. have Hd : x2 - x1 != 0 by rewrite subr_eq0 eq_sym. have Hd' : x1 - x2 != 0 by rewrite subr_eq0.
  rewrite /aff_add /add_x /add_l; cbn [fst snd]. apply: (f_equal2 pair); field.
Qed.

Lemma addC P Q : oc P -> oc Q -> add P Q = add Q P.
Proof.
  case: P Q => [[x1 y1]|] [[x2 y2]|] //= Hp Hq. case: (eqVneq x1 x2) => Hx.
  - rewrite Hx. have Hs : (y1 == - y2) = (y2 == - y1) by rewrite -eqr_oppLR eq_sym.
    rewrite Hs. case: (eqVneq y2 (- y1)) => Hy //. case: (same_x Hp Hq Hx) => E; first by rewrite E.
    by move: Hy; rewrite E opprK eqxx.
  - by rewrite aff_addC.
Qed.

Lemma neg_add P Q : oc P -> oc Q -> neg (add P Q) = add (neg P) (neg Q).
Proof.
  case: P Q => [[x1 y1]|] [[x2 y2]|] //= Hp Hq. rewrite eqr_opp. case: (eqVneq x1 x2) => Hx //.
  - case: (eqVneq y1 (- y2)) => Hy //. rewrite /aff_dbl /dbl_x /dbl_l; cbn [neg fst snd].
    have Hy0 : y1 != 0.
    { apply: contraNneq Hy => Hy0. case: (same_x Hp Hq Hx) => E; last by rewrite E. by rewrite Hy0 -E Hy0 oppr0. }
    congr Some; apply: (f_equal2 pair); field by nz.
  - have Hd : x2 - x1 != 0 by rewrite subr_eq0 eq_sym.
    rewrite /aff_add /add_x /add_l; cbn [neg fst snd]. congr Some; apply: (f_equal2 pair); field by nz.
Qed.

(** ** Cancellation: (P + Q) + (-Q) = P *)
Lemma neg_neq (y : K) : y != 0 -> (- y == y) = false.
Proof.
  move=> Hy. apply/negbTE/eqP => E. move: Hy. have : 2%:R * y = 0 by rewrite mulr2n mulrDl mul1r -{1}E addNr.
  move/eqP; rewrite mulf_eq0 (negbTE H2) /= => /eqP ->. by rewrite eqxx.
Qed.

Lemma dbl_same (x y : K) : y != 0 -> dbl_x (x, y) = x -> (aff_dbl (x, y)).2 = - y.
Proof. move=> Hy Hxs. by rewrite /aff_dbl; cbn [fst snd]; rewrite Hxs subrr mulr0 sub0r. Qed.

Lemma dbl_dbl (x y : K) : y != 0 -> dbl_x (x, y) = x -> aff_dbl (aff_dbl (x, y)) = (x, y).
Proof.
  move=> Hy Hxs. have -> : aff_dbl (x, y) = (x, - y) by rewrite [LHS]surjective_pairing dbl_same //; cbn [aff_dbl fst]; rewrite Hxs.
  have Hn : - y != 0 by rewrite oppr_eq0.
  have Ex : dbl_x (x, - y) = x by rewrite -[RHS]Hxs /dbl_x /dbl_l; cbn [fst snd]; field by nz.
  rewrite /aff_dbl; cbn [fst snd]. by rewrite Ex subrr mulr0 sub0r opprK.
Qed.

Lemma dbl_back (x y : K) : on_curve b (x, y) -> y != 0 -> dbl_x (x, y) != x -> aff_add (aff_dbl (x, y)) (x, - y) = (x, y).
Proof.
  rewrite /on_curve; cbn [fst snd] => Hp Hy Hxs. have Hd : x - dbl_x (x, y) != 0 by rewrite subr_eq0 eq_sym.
  have H2y : 2%:R * y != 0 by rewrite mulf_neq0.
  move: Hd Hxs. rewrite /aff_add /add_x /add_l /aff_dbl /dbl_x /dbl_l; cbn [fst snd] => Hd Hxs.
  apply: (f_equal2 pair); field: Hp by nz.
Qed.

Lemma chord_same (x1 y1 x2 y2 : K) : x1 != x2 -> add_x (x1, y1) (x2, y2) = x2 -> (aff_add (x1, y1) (x2, y2)).2 = - y2.
Proof.
  move=> Hx Hxs. have Hd : x2 - x1 != 0 by rewrite subr_eq0 eq_sym.
  rewrite /aff_add; cbn [fst snd]; rewrite Hxs /add_l; cbn [fst snd]. field.
Qed.

Lemma chord_back (x1 y1 x2 y2 : K) : on_curve b (x1, y1) -> on_curve b (x2, y2) -> x1 != x2 ->
  add_x (x1, y1) (x2, y2) != x2 -> aff_add (aff_add (x1, y1) (x2, y2)) (x2, - y2) = (x1, y1).
Proof.
  rewrite /on_curve; cbn [fst snd] => Hp Hq Hx Hxs.
  have Hd : x2 - x1 != 0 by rewrite subr_eq0 eq_sym. have Hd2 : x2 - add_x (x1, y1) (x2, y2) != 0 by rewrite subr_eq0 eq_sym.
  move: Hd2 Hxs. rewrite /aff_add /add_x /add_l; cbn [fst snd] => Hd2 Hxs.
  apply: (f_equal2 pair); field: Hp Hq by nz.
Qed.

(** The chord through P, Q meeting the curve again at x_Q: tangent at Q, 3 x_Q^2 = 2 y_Q lambda. *)
Lemma chord_tan_slope (x1 y1 x2 y2 : K) : on_curve b (x1, y1) -> on_curve b (x2, y2) -> x1 != x2 ->
  add_x (x1, y1) (x2, y2) = x2 -> 3%:R * x2 ^+ 2 = 2%:R * y2 * add_l (x1, y1) (x2, y2).
Proof.
  rewrite /on_curve; cbn [fst snd] => Hp Hq Hx Hxs. have Hd : x2 - x1 != 0 by rewrite subr_eq0 eq_sym.
  have E : (3%:R * x2 ^+ 2 - 2%:R * y2 * add_l (x1, y1) (x2, y2)) * (x1 - x2) =
           (add_x (x1, y1) (x2, y2) - x2) * (x2 - x1) ^+ 2.
  { rewrite /add_x /add_l; cbn [fst snd]. field: Hp Hq. }
  rewrite Hxs subrr mul0r in E. move/eqP: E. rewrite mulf_eq0 [x1 - x2 == 0]subr_eq0 (negbTE Hx) orbF subr_eq0. by move/eqP.
Qed.

Lemma chord_y0 (x1 y1 x2 : K) : on_curve b (x1, y1) -> on_curve b (x2, 0) -> x1 != x2 -> add_x (x1, y1) (x2, 0) = x2 -> False.
Proof.
  move=> Hp Hq Hx Hxs. have Ht := chord_tan_slope Hp Hq Hx Hxs.
  rewrite mulr0 mul0r in Ht. move/eqP: Ht. rewrite mulf_eq0 (negbTE H3) /= expf_eq0 /= => /eqP Hx2.
  move: Hq. rewrite /on_curve; cbn [fst snd]. rewrite Hx2 expr0n /= expr0n /= add0r => E. by move: Hb; rewrite -E eqxx.
Qed.

Lemma chord_tan (x1 y1 x2 y2 : K) : on_curve b (x1, y1) -> on_curve b (x2, y2) -> x1 != x2 -> y2 != 0 ->
  add_x (x1, y1) (x2, y2) = x2 -> aff_dbl (x2, - y2) = (x1, y1).
Proof.
  move=> Hp Hq Hx Hy Hxs. have Ht := chord_tan_slope Hp Hq Hx Hxs.
  have Hd : x2 - x1 != 0 by rewrite subr_eq0 eq_sym.
  have El : dbl_l (x2, - y2) = - add_l (x1, y1) (x2, y2).
  { rewrite /dbl_l; cbn [fst snd]. rewrite Ht. field by nz. }
  have Ex : dbl_x (x2, - y2) = x1.
  { rewrite /dbl_x El; cbn [fst snd]. move: Hxs. rewrite /add_x; cbn [fst snd] => Hxs.
    have -> : (- add_l (x1, y1) (x2, y2)) ^+ 2 - 2%:R * x2 = x1 + (add_l (x1, y1) (x2, y2) ^+ 2 - x1 - x2 - x2) by ring.
    by rewrite Hxs subrr addr0. }
  rewrite /aff_dbl Ex El; cbn [fst snd]. congr pair. rewrite /add_l; cbn [fst snd]. field.
Qed.

Lemma cancel P Q : oc P -> oc Q -> add (add P Q) (neg Q) = P.
Proof.
  case: P Q => [[x1 y1]|] [[x2 y2]|] //= Hp Hq; last by rewrite eqxx opprK eqxx.
  case: (eqVneq x1 x2) => Hx.
  - case: (eqVneq y1 (- y2)) => Hy; first by rewrite Hx Hy.
    have Ey : y1 = y2 by case: (same_x Hp Hq Hx) => // E; move: Hy; rewrite E eqxx.
    have Hy0 : y1 != 0 by apply: contraNneq Hy => Hy0; rewrite -Ey Hy0 oppr0.
    rewrite -Hx -Ey. cbn [add fst snd]. case: (eqVneq (aff_dbl (x1, y1)).1 x1) => Hxs.
    + rewrite dbl_same // opprK neg_neq //. by rewrite dbl_dbl.
    + by rewrite dbl_back.
  - cbn [add fst snd]. case: (eqVneq (aff_add (x1, y1) (x2, y2)).1 x2) => Hxs.
    + rewrite chord_same // opprK. case: (eqVneq y2 0) => Hy2.
      * exfalso. move: Hq Hxs. rewrite Hy2 => Hq Hxs. exact: (chord_y0 Hp Hq Hx Hxs).
      * have E : aff_add (x1, y1) (x2, y2) = (x2, - y2).
        { by rewrite [LHS]surjective_pairing (chord_same Hx Hxs) Hxs. }
        by rewrite neg_neq // E (chord_tan Hp Hq Hx Hy2 Hxs).
    + by rewrite chord_back.
Qed.

(** ** Associativity: the eight chord/tangent identities *)
Ltac unf := unfold aff_add, aff_dbl, add_x, add_l, dbl_x, dbl_l in *; cbn [fst snd] in *.

(** A nested field side goal [e != 0] is [h * c = e] (up to sign) for a hypothesis [h != 0] and a product
    [c] of other nonzero hypotheses; the cofactors were found by evaluating at random curve points. *)
Lemma nz_p (h c e : K) : h != 0 -> c != 0 -> h * c = e -> e != 0. Proof. by move=> H C <-; rewrite mulf_neq0. Qed.
Lemma nz_pN (h c e : K) : h != 0 -> c != 0 -> - (h * c) = e -> e != 0.
Proof. by move=> H C <-; rewrite oppr_eq0 mulf_neq0. Qed.
Ltac nzp H C := first [ apply: (nz_p H C); field by nz | apply: (nz_pN H C); field by nz ].

(** Each identity destructs its points: [field] on coordinate atoms is several times faster than on [p.1]. *)

(* all four sums by chords *)
Lemma idA1 p q r : on_curve b p -> on_curve b q -> on_curve b r ->
  q.1 - p.1 != 0 -> r.1 - q.1 != 0 -> r.1 - (aff_add p q).1 != 0 -> (aff_add q r).1 - p.1 != 0 ->
  aff_add (aff_add p q) r = aff_add p (aff_add q r).
Proof.
  case: p q r => [x1 y1] [x2 y2] [x3 y3]; rewrite /on_curve; cbn [fst snd] => Ep Eq Er N1 N2 N3 N4.
  unf. apply: (f_equal2 pair); field: Ep Eq Er by nz.
Qed.

(* p = q + r *)
Lemma idA2 q r : on_curve b q -> on_curve b r ->
  r.1 - q.1 != 0 -> q.1 - (aff_add q r).1 != 0 -> r.1 - (aff_add (aff_add q r) q).1 != 0 -> (aff_add q r).2 != 0 ->
  aff_add (aff_add (aff_add q r) q) r = aff_dbl (aff_add q r).
Proof.
  case: q r => [x2 y2] [x3 y3]; rewrite /on_curve; cbn [fst snd] => Eq Er N1 N2 N3 N4.
  have N5 : 2%:R * (aff_add (x2, y2) (x3, y3)).2 != 0 by rewrite mulf_neq0.
  unf. apply: (f_equal2 pair); field: Eq Er by first [ done | nzp N4 (expf_neq0 3 N1) | nzp N3 (mulf_neq0 (expf_neq0 6 N1) (expf_neq0 2 N2)) | nz ].
Qed.

(* r = p + q *)
Lemma idA3 p q : on_curve b p -> on_curve b q ->
  q.1 - p.1 != 0 -> (aff_add p q).1 - q.1 != 0 -> (aff_add q (aff_add p q)).1 - p.1 != 0 -> (aff_add p q).2 != 0 ->
  aff_dbl (aff_add p q) = aff_add p (aff_add q (aff_add p q)).
Proof.
  case: p q => [x1 y1] [x2 y2]; rewrite /on_curve; cbn [fst snd] => Ep Eq N1 N2 N3 N4.
  have N5 : 2%:R * (aff_add (x1, y1) (x2, y2)).2 != 0 by rewrite mulf_neq0.
  unf. apply: (f_equal2 pair); field: Ep Eq by first [ done | nzp N4 (expf_neq0 3 N1) | nzp N3 (mulf_neq0 (expf_neq0 6 N1) (expf_neq0 2 N2)) | nz ].
Qed.

(* q = - q *)
Lemma idA4 p q : on_curve b p -> on_curve b q ->
  q.2 = 0 -> q.1 - p.1 != 0 -> p.2 != 0 -> (aff_add p q).2 != 0 -> aff_dbl (aff_add p q) = aff_dbl p.
Proof.
  case: p q => [x1 y1] [x2 y2]; rewrite /on_curve; cbn [fst snd] => Ep Eq E N1 N2 N3.
  have N4 : 2%:R * (aff_add (x1, y1) (x2, y2)).2 != 0 by rewrite mulf_neq0.
  have N5 : 2%:R * y1 != 0 by rewrite mulf_neq0.
  have Eq' : x2 ^+ 3 = - b by rewrite -[x2 ^+ 3](addrK b) -Eq E expr0n /= sub0r.
  move: N3 N4. rewrite E => N3 N4. unf. apply: (f_equal2 pair); field: Ep Eq' by first [ done | nzp N3 (expf_neq0 3 N1) | nz ].
Qed.

(* r = q *)
Lemma idA5 p q : on_curve b p -> on_curve b q ->
  q.1 - p.1 != 0 -> q.2 != 0 -> q.1 - (aff_add p q).1 != 0 -> (aff_dbl q).1 - p.1 != 0 ->
  aff_add (aff_add p q) q = aff_add p (aff_dbl q).
Proof.
  case: p q => [x1 y1] [x2 y2]; rewrite /on_curve; cbn [fst snd] => Ep Eq N1 N2 N3 N4.
  have N5 : 2%:R * y2 != 0 by rewrite mulf_neq0.
  unf. apply: (f_equal2 pair); field: Ep Eq by nz.
Qed.

(* r = q, p = 2 q *)
Lemma idA6 q : on_curve b q ->
  q.2 != 0 -> q.1 - (aff_dbl q).1 != 0 -> q.1 - (aff_add (aff_dbl q) q).1 != 0 -> (aff_dbl q).2 != 0 ->
  aff_add (aff_add (aff_dbl q) q) q = aff_dbl (aff_dbl q).
Proof.
  case: q => [x2 y2]; rewrite /on_curve; cbn [fst snd] => Eq N1 N2 N3 N4.
  have N5 : 2%:R * y2 != 0 by rewrite mulf_neq0. have N6 : 2%:R * (aff_dbl (x2, y2)).2 != 0 by rewrite mulf_neq0.
  unf. apply: (f_equal2 pair); field: Eq by first [ done | nzp N1 (mulf_neq0 (expf_neq0 2 N5) N6)
    | nzp N1 (mulf_neq0 (mulf_neq0 (expf_neq0 3 H2) (expf_neq0 6 N5)) N6) | nz ].
Qed.

(* q = p *)
Lemma idA7 p r : on_curve b p -> on_curve b r ->
  p.2 != 0 -> r.1 - (aff_dbl p).1 != 0 -> r.1 - p.1 != 0 -> (aff_add p r).1 - p.1 != 0 ->
  aff_add (aff_dbl p) r = aff_add p (aff_add p r).
Proof.
  case: p r => [x1 y1] [x3 y3]; rewrite /on_curve; cbn [fst snd] => Ep Er N1 N2 N3 N4.
  have N5 : 2%:R * y1 != 0 by rewrite mulf_neq0.
  unf. apply: (f_equal2 pair); field: Ep Er by nz.
Qed.

(* q = p, r = 2 p *)
Lemma idA8 p : on_curve b p ->
  p.2 != 0 -> (aff_dbl p).2 != 0 -> (aff_dbl p).1 - p.1 != 0 -> (aff_add p (aff_dbl p)).1 - p.1 != 0 ->
  aff_dbl (aff_dbl p) = aff_add p (aff_add p (aff_dbl p)).
Proof.
  case: p => [x1 y1]; rewrite /on_curve; cbn [fst snd] => Ep N1 N2 N3 N4.
  have N5 : 2%:R * y1 != 0 by rewrite mulf_neq0. have N6 : 2%:R * (aff_dbl (x1, y1)).2 != 0 by rewrite mulf_neq0.
  unf. apply: (f_equal2 pair); field: Ep by first [ done | nzp N1 (mulf_neq0 (mulf_neq0 (expf_neq0 2 H2) N2) (expf_neq0 6 N5))
    | nzp N1 (mulf_neq0 (mulf_neq0 H2 N2) (expf_neq0 2 N5)) | nz ].
Qed.

(** ** Associativity *)
Lemma addNK P Q : oc P -> oc Q -> add (neg P) (add P Q) = Q.
Proof. move=> HP HQ. by rewrite (addC (oc_neg HP) (oc_add HP HQ)) (addC HP HQ) (cancel HQ HP). Qed.

Lemma add_eq0 P Q : oc P -> oc Q -> add P Q = None -> Q = neg P.
Proof. move=> HP HQ E. by rewrite -(addNK HP HQ) E addp0. Qed.

Lemma addI P Q R : oc P -> oc Q -> oc R -> add P Q = add P R -> Q = R.
Proof. move=> HP HQ HR E. by rewrite -(addNK HP HQ) E addNK. Qed.

Lemma add_idl P Q : oc P -> oc Q -> add P Q = Q -> P = None.
Proof. move=> HP HQ E. by rewrite -(cancel HP HQ) E addN. Qed.

Lemma add_idr P Q : oc P -> oc Q -> add P Q = P -> Q = None.
Proof. move=> HP HQ E. by rewrite -(addNK HP HQ) E (addC (oc_neg HP) HP) addN. Qed.

(** Which formula a sum of two affine points uses. *)
Variant kind (p q s : K * K) : Prop :=
  | KC of p.1 != q.1 & s = aff_add p q
  | KD of p = q & p.2 != 0 & s = aff_dbl p.

Lemma add_kind p q s : on_curve b p -> on_curve b q -> add (Some p) (Some q) = Some s -> kind p q s.
Proof.
  case: p q => [x1 y1] [x2 y2] Hp Hq /=. case: (eqVneq x1 x2) => Hx.
  - case: (eqVneq y1 (- y2)) => Hy // [<-].
    have Ey : y1 = y2 by case: (same_x Hp Hq Hx) => // E; move: Hy; rewrite E eqxx.
    apply: KD => //=; first by rewrite Hx Ey.
    by apply: contraNneq Hy => Hy0; rewrite -Ey Hy0 oppr0.
  - by move=> [<-]; apply: KC.
Qed.

Lemma eq_neg_y (q : K * K) : Some q = neg (Some q) -> q.2 = 0.
Proof.
  move/(congr1 (fun o => if o is Some x then x.2 else 0)) => /= /eqP.
  by rewrite -addr_eq0 -mulr2n -mulr_natl mulf_eq0 (negbTE H2) => /eqP.
Qed.

Ltac side := first [ assumption | rewrite subr_eq0; first [ assumption | rewrite eq_sym; assumption ] ].

Lemma addA P Q R : oc P -> oc Q -> oc R -> add P (add Q R) = add (add P Q) R.
Proof.
  case: P => [p|] HP //; case: Q => [q|] HQ //; case: R => [r|] HR; last by rewrite !addp0.
  have Hp : on_curve b p := HP. have Hq : on_curve b q := HQ. have Hr : on_curve b r := HR.
  case ES: (add (Some p) (Some q)) => [s|]; last first.
  { by rewrite (add_eq0 HP HQ ES) -{1}[Some p]negK (addNK (oc_neg HP) HR). }
  case ET: (add (Some q) (Some r)) => [t|]; last first.
  { by rewrite (add_eq0 HQ HR ET) addp0 -ES (cancel HP HQ). }
  have HS : oc (Some s) by rewrite -ES; exact: oc_add. have HT : oc (Some t) by rewrite -ET; exact: oc_add.
  have Hs : on_curve b s := HS. have Ht : on_curve b t := HT.
  case EU: (add (Some s) (Some r)) => [u|]; last first.
  { have Er := add_eq0 HS HR EU.
    have : neg (Some t) = Some p by rewrite -ET Er (neg_add HQ (oc_neg HS)) negK (addC (oc_neg HQ) HS) -ES (cancel HP HQ).
    by move/(congr1 neg); rewrite negK => ->; rewrite addN. }
  case EV: (add (Some p) (Some t)) => [v|]; last first.
  { have Et := add_eq0 HP HT EV.
    have Er : Some r = neg (Some s) by rewrite -(addNK HQ HR) ET Et -(neg_add HQ HP) (addC HQ HP) ES.
    by move: EU; rewrite Er addN. }
  have K1 := add_kind Hp Hq ES. have K2 := add_kind Hq Hr ET.
  have K3 := add_kind Hs Hr EU. have K4 := add_kind Hp Ht EV.
  case: K1 => [N1 Es | Epq Ny1 Es]; case: K2 => [N2 Et | Eqr Ny2 Et]; subst s t.
  - case: K3 => [N3 Eu | Esr Ns Eu]; case: K4 => [N4 Ev | Ept Np Ev]; subst u v; congr Some; symmetry.
    + apply: idA1 => //; side.
    + rewrite Ept in N1 N3 Np *. apply: idA2 => //; side.
    + subst r. apply: idA3 => //; side.
    + subst r. move: ET; rewrite -Ept => ET.
      have E1 : add (Some (aff_add p q)) (Some q) = add (Some (aff_add p q)) (neg (Some q)).
      { by rewrite (addC HS HQ) ET -ES (cancel HP HQ). }
      have Hy0 := eq_neg_y (addI HS HQ (oc_neg HQ) E1).
      apply: idA4 => //; side.
  - subst r. case: K3 => [N3 Eu | Esr Ns Eu].
    + case: K4 => [N4 Ev | Ept Np Ev]; subst u v; congr Some; symmetry.
      * apply: idA5 => //; side.
      * rewrite Ept in N1 N3 Np *. apply: idA6 => //; side.
    + by have := add_idl HP HQ (etrans ES (congr1 Some Esr)).
  - subst q. case: K4 => [N4 Ev | Ept Np Ev].
    + case: K3 => [N3 Eu | Esr Ns Eu]; subst u v; congr Some; symmetry.
      * apply: idA7 => //; side.
      * subst r. apply: idA8 => //; side.
    + by move: ET; rewrite -Ept => /(add_idr HP HR).
  - subst q r. by rewrite -EU -EV (addC HP HS).
Qed.
End GroupLaw.
