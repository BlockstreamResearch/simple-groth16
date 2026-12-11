(** * The lines of the Miller loop (M6a)

    [line_at T l P] = P.2 - T.2 - l (P.1 - T.1): the line through T with slope l, at P, over any field.  It vanishes
    at T and, for the chord slope [add_l T Q], at Q ([line_atT], [line_at_chord]).  [Relations.step]'s slope
    equations pick the chord and tangent slopes ([slope_add_iff], [slope_dbl_iff]; 3/2 is [Math/Constants.v]'s
    [half3_F]).  Scaling (x, y) |-> (x w^2, y w^3) scales the slopes by w ([scale_add_l], [scale_dbl_l]), so the
    line through (xT w^2, yT w^3) with slope l w is P.2 + c3 P.1 w + c4 w^3 with c3 = -l, c4 = l xT - yT
    ([line_scale]): at P in E(F_p) ([E]) through the untwisted T in E'(F_p2), with the untwisted chord or tangent
    slope, the line is yP + c3 xP w + c4 w^3, c3 = -lambda, c4 = lambda xT - yT ([line_untwist], [line_chord],
    [line_tangent]): [Relations.odd_line] at P with [sub (k 0) lam] and [m], exactly (the F_p factor is 1).
    [line_at] and the lemmas over any field are in [common/theories/Math/Affine.v]; this file keeps the lines
    through the untwisted T.  Note: Stdlib's [ring] does not reify MathComp's operations (one operation elaborates through different
    instance paths), so the identities are rewritten by hand. *)

From Stdlib Require Import ZArith Lia.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq ssralg poly qpoly qfpoly zmodp fintype.
From BN254 Require Import Math.Fields Math.Flat Math.Curves.
Set Implicit Arguments. Unset Strict Implicit. Unset Printing Implicit Defensive.
Import GRing.Theory PNI.
Local Open Scope ring_scope.
Local Notation F := 'F_pn.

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
