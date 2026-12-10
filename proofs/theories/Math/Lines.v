(** * The lines of the Miller loop (M6a)

    [line_at T l P] = P.2 - T.2 - l (P.1 - T.1): the line through T with slope l, at P, over any field.  It vanishes
    at T and, for the chord slope [add_l T Q], at Q ([line_atT], [line_at_chord]).  [Relations.step]'s slope
    equations pick the chord and tangent slopes ([slope_add_iff], [slope_dbl_iff]; 3/2 is [Math/Constants.v]'s
    [half3_F]).  Scaling (x, y) |-> (x w^2, y w^3) scales the slopes by w ([scale_add_l], [scale_dbl_l]), so the
    line through (xT w^2, yT w^3) with slope l w is P.2 + c3 P.1 w + c4 w^3 with c3 = -l, c4 = l xT - yT
    ([line_scale]): at P in E(F_p) ([E]) through the untwisted T in E'(F_p2), with the untwisted chord or tangent
    slope, the line is yP + c3 xP w + c4 w^3, c3 = -lambda, c4 = lambda xT - yT ([line_untwist], [line_chord],
    [line_tangent]): [Relations.odd_line] at P with [sub (k 0) lam] and [m], exactly (the F_p factor is 1).
    Note: Stdlib's [ring] does not reify MathComp's operations (one operation elaborates through different
    instance paths), so the identities are rewritten by hand. *)

From Stdlib Require Import ZArith Lia.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq ssralg poly qpoly qfpoly zmodp fintype.
From Groth16 Require Import Math.Fields Math.Flat Math.Curves.
Set Implicit Arguments. Unset Strict Implicit. Unset Printing Implicit Defensive.
Import GRing.Theory PNI.
Local Open Scope ring_scope.
Local Notation F := 'F_pn.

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

Section Morph.
Variables (K L : fieldType) (f : {rmorphism K -> L}).

Lemma fmap2_add_l P Q : f (add_l P Q) = add_l (fmap2 f P) (fmap2 f Q).
Proof. rewrite /fmap2 /add_l; cbn [fst snd]. by rewrite fmorph_div !rmorphB. Qed.

Lemma fmap2_dbl_l P : f (dbl_l P) = dbl_l (fmap2 f P).
Proof. rewrite /fmap2 /dbl_l; cbn [fst snd]. by rewrite !(rmorphXn, fmorph_div, fmorphV, rmorphM, rmorph_nat). Qed.
End Morph.

(** ** Lines at P in E(F_p) through the untwisted T *)
Lemma untwist_add_l T Q : add_l (untwist T) (untwist Q) = emb (add_l T Q) * w12.
Proof. by rewrite /untwist scale_add_l ?w12_neq0 // fmap2_add_l. Qed.

Lemma untwist_dbl_l T : dbl_l (untwist T) = emb (dbl_l T) * w12.
Proof. by rewrite /untwist scale_dbl_l ?w12_neq0 // fmap2_dbl_l. Qed.

Theorem line_untwist T l (xP yP : F) :
  line_at (untwist T) (emb l * w12) (E xP, E yP) =
  E yP + emb (- l) * E xP * w12 + emb (l * T.1 - T.2) * w12 ^+ 3.
Proof. rewrite /untwist line_scale /fmap2; cbn [fst snd]. by rewrite rmorphN rmorphB rmorphM. Qed.

Theorem line_chord T Q (xP yP : F) :
  line_at (untwist T) (add_l (untwist T) (untwist Q)) (E xP, E yP) =
  E yP + emb (- add_l T Q) * E xP * w12 + emb (add_l T Q * T.1 - T.2) * w12 ^+ 3.
Proof. by rewrite untwist_add_l line_untwist. Qed.

Theorem line_tangent T (xP yP : F) :
  line_at (untwist T) (dbl_l (untwist T)) (E xP, E yP) =
  E yP + emb (- dbl_l T) * E xP * w12 + emb (dbl_l T * T.1 - T.2) * w12 ^+ 3.
Proof. by rewrite untwist_dbl_l line_untwist. Qed.
