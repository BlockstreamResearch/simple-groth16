(** * The group law of y^2 = x^3 + b (M6a), over any field with 2, 3, b nonzero

    Points: [option (K * K)], [None] the point at infinity; [add] by the affine chord and tangent formulas
    of [Math/Curves.v] ([aff_add], [aff_dbl]); [neg] (x, y) = (x, -y); [oc]: on the curve.  The identities
    are checked by MathComp's [field] (and [ring]) modulo the curve equations ([field: Hp Hq], since
    MathComp 2.6 has algebra-tactics built in), its nonzero side conditions by [nz].
    Done: identity ([add0p], [addp0]), inverse ([addN]), closure ([oc_add]), commutativity ([addC]),
    [neg_add], cancellation ([cancel]: (P + Q) + (-Q) = P; when the chord through P, Q meets the curve again
    at x_Q it is tangent there: [chord_tan_slope], so P = 2(-Q), [chord_tan]; y_Q = 0 would force b = 0,
    [chord_y0]).  Associativity: in progress. *)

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
End GroupLaw.
