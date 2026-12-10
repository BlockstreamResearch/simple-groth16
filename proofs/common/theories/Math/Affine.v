(** * Affine chord-tangent formulas and the lines through them, over any field (M6a)

    For y^2 = x^3 + b over any field, whichever the curve: the chord and tangent slopes and sums ([add_l],
    [aff_add], [dbl_l], [aff_dbl]); scaling (x, y) |-> (x w^2, y w^3) for w <> 0 ([scale_add], [scale_dbl]) and
    field morphisms ([fmap2_add], [fmap2_dbl]) keep them; [on_curve].  [line_at T l P] = P.2 - T.2 - l (P.1 - T.1):
    the line through T with slope l, at P.  It vanishes at T and, for the chord slope, at Q ([line_atT],
    [line_at_chord]); the relations' slope equations pick the chord and tangent slopes ([slope_add_iff],
    [slope_dbl_iff]); scaling scales the slopes by w ([scale_add_l], [scale_dbl_l], [line_scale]).
    Split out of BN254's [Math/Curves.v] and [Math/Lines.v], which keep what is BN254's (the curves, the
    untwist, the lines at P through the untwisted T). *)

From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq ssralg.
Set Implicit Arguments. Unset Strict Implicit. Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.

(** ** The affine chord and tangent formulas, over any field *)
Section Affine.
Variable K : fieldType.

Definition add_l (P Q : K * K) : K := (Q.2 - P.2) / (Q.1 - P.1).
Definition add_x (P Q : K * K) : K := add_l P Q ^+ 2 - P.1 - Q.1.
Definition aff_add (P Q : K * K) : K * K := (add_x P Q, add_l P Q * (P.1 - add_x P Q) - P.2).

Definition dbl_l (P : K * K) : K := 3%:R * P.1 ^+ 2 / (2%:R * P.2).
Definition dbl_x (P : K * K) : K := dbl_l P ^+ 2 - 2%:R * P.1.
Definition aff_dbl (P : K * K) : K * K := (dbl_x P, dbl_l P * (P.1 - dbl_x P) - P.2).

(** (x, y) |-> (x w^2, y w^3) *)
Definition scale (w : K) (P : K * K) : K * K := (P.1 * w ^+ 2, P.2 * w ^+ 3).

Lemma divw (w a b : K) n : w != 0 -> (a * w ^+ n.+1) / (b * w ^+ n) = a / b * w.
Proof.
  move=> Hw. rewrite exprS mulrA -mulf_div divff ?expf_neq0 // mulr1. by rewrite mulrAC.
Qed.

Lemma y_scale (w l x x3 y : K) : (l * w) * (x * w ^+ 2 - x3 * w ^+ 2) - y * w ^+ 3 = (l * (x - x3) - y) * w ^+ 3.
Proof. by rewrite -mulrBl mulrACA -exprS mulrBl. Qed.

Lemma scale_add w P Q : w != 0 -> aff_add (scale w P) (scale w Q) = scale w (aff_add P Q).
Proof.
  move=> Hw. have Hl : add_l (scale w P) (scale w Q) = add_l P Q * w.
  { by rewrite /add_l /scale /= -!mulrBl divw. }
  have Hx : add_x (scale w P) (scale w Q) = add_x P Q * w ^+ 2.
  { by rewrite /add_x Hl exprMn /scale /= !mulrBl. }
  by rewrite /aff_add Hx Hl /scale /= y_scale.
Qed.

Lemma scale_dbl w P : w != 0 -> aff_dbl (scale w P) = scale w (aff_dbl P).
Proof.
  move=> Hw. have Hl : dbl_l (scale w P) = dbl_l P * w.
  { rewrite /dbl_l /scale; cbn [fst snd]; rewrite exprMn -exprM [3%:R * _]mulrA [2%:R * _]mulrA. exact: (divw _ _ 3 Hw). }
  have Hx : dbl_x (scale w P) = dbl_x P * w ^+ 2.
  { by rewrite /dbl_x Hl exprMn /scale; cbn [fst snd]; rewrite mulrA mulrBl. }
  by rewrite /aff_dbl Hx Hl /scale; cbn [fst snd]; rewrite y_scale.
Qed.
End Affine.

(** A field morphism keeps the formulas. *)
Section Morph.
Variables (K L : fieldType) (f : {rmorphism K -> L}).
Definition fmap2 (P : K * K) : L * L := (f P.1, f P.2).

Lemma fmap2_add P Q : fmap2 (aff_add P Q) = aff_add (fmap2 P) (fmap2 Q).
Proof. rewrite /fmap2 /aff_add /add_x /add_l; cbn [fst snd]. by rewrite !(rmorphXn, fmorph_div, rmorphB, rmorphM). Qed.

Lemma fmap2_dbl P : fmap2 (aff_dbl P) = aff_dbl (fmap2 P).
Proof. rewrite /fmap2 /aff_dbl /dbl_x /dbl_l; cbn [fst snd]. by rewrite !(rmorphXn, fmorph_div, rmorphB, rmorphM, rmorph_nat). Qed.
End Morph.

(** ** The curve y^2 = x^3 + b *)
Definition on_curve (K : fieldType) (b : K) (P : K * K) : Prop := P.2 ^+ 2 = P.1 ^+ 3 + b.

(** ** The line through T with slope l, at P; over any field *)
Section Line.
Variable K : fieldType.

Definition line_at (T : K * K) (l : K) (P : K * K) : K := P.2 - T.2 - l * (P.1 - T.1).

Lemma line_atT (T : K * K) l : line_at T l T = 0.
Proof. by rewrite /line_at !subrr mulr0 subr0. Qed.

Lemma line_at_chord (T Q : K * K) : T.1 != Q.1 -> line_at T (add_l T Q) Q = 0.
Proof.
  move=> H. have Hn : Q.1 - T.1 != 0 by rewrite subr_eq0 eq_sym.
  by rewrite /line_at /add_l divfK // subrr.
Qed.

(** The relations' slope equations ([Relations.step]'s [slope]) pick the chord and tangent slopes. *)
Lemma slope_add_iff (T Q : K * K) (l : K) : T.1 != Q.1 -> l * (Q.1 - T.1) - (Q.2 - T.2) = 0 <-> l = add_l T Q.
Proof.
  move=> H. have Hn : Q.1 - T.1 != 0 by rewrite subr_eq0 eq_sym.
  rewrite /add_l. split=> [/eqP | ->]; last by rewrite divfK // subrr.
  rewrite subr_eq0 => /eqP <-. by rewrite mulfK.
Qed.

Lemma slope_dbl_iff (T : K * K) (l : K) : T.2 != 0 -> l * T.2 - 3%:R / 2%:R * T.1 ^+ 2 = 0 <-> l = dbl_l T.
Proof.
  move=> Hy. have Hd : dbl_l T * T.2 = 3%:R / 2%:R * T.1 ^+ 2.
  { rewrite /dbl_l invfM [_ * (2%:R^-1 * _)]mulrA divfK //. exact: mulrAC. }
  rewrite -Hd -mulrBl. split=> [/eqP | ->]; last by rewrite subrr mul0r.
  rewrite mulf_eq0 (negbTE Hy) orbF subr_eq0. by move=> /eqP.
Qed.

(** Scaling (x, y) |-> (x w^2, y w^3) scales the slopes by w. *)
Lemma scale_add_l (w : K) P Q : w != 0 -> add_l (scale w P) (scale w Q) = add_l P Q * w.
Proof. move=> Hw. by rewrite /add_l /scale /= -!mulrBl divw. Qed.

Lemma scale_dbl_l (w : K) P : w != 0 -> dbl_l (scale w P) = dbl_l P * w.
Proof.
  move=> Hw. rewrite /dbl_l /scale; cbn [fst snd]; rewrite exprMn -exprM [3%:R * _]mulrA [2%:R * _]mulrA.
  exact: (divw _ _ 3 Hw).
Qed.

(** The line through (x w^2, y w^3) with slope l w, at P: P.2 + c3 P.1 w + c4 w^3, c3 = -l, c4 = l x - y. *)
Lemma line_scale (w : K) T l P :
  line_at (scale w T) (l * w) P = P.2 + (- l) * P.1 * w + (l * T.1 - T.2) * w ^+ 3.
Proof.
  rewrite /line_at /scale; cbn [fst snd]. rewrite mulrBr opprB.
  have -> : l * w * (T.1 * w ^+ 2) = l * T.1 * w ^+ 3 by rewrite mulrACA -[w * w ^+ 2]exprS.
  have -> : l * w * P.1 = l * P.1 * w by rewrite mulrAC.
  rewrite mulrBl !mulNr -!addrA. congr (_ + _).
  rewrite addrCA [in RHS]addrCA. congr (_ + _). exact: addrC.
Qed.
End Line.

Section MorphLine.
Variables (K L : fieldType) (f : {rmorphism K -> L}).

Lemma fmap2_add_l P Q : f (add_l P Q) = add_l (fmap2 f P) (fmap2 f Q).
Proof. rewrite /fmap2 /add_l; cbn [fst snd]. by rewrite fmorph_div !rmorphB. Qed.

Lemma fmap2_dbl_l P : f (dbl_l P) = dbl_l (fmap2 f P).
Proof. rewrite /fmap2 /dbl_l; cbn [fst snd]. by rewrite !(rmorphXn, fmorph_div, fmorphV, rmorphM, rmorph_nat). Qed.
End MorphLine.

