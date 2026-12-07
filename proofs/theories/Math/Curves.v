(** * The curves E, E' and the untwist (M6a)

    E: y^2 = x^3 + 3 over F_p; E': y^2 = x^3 + b' over F_p2, b' = [psi2 TWIST_B] = 3 / xi ([b2_xi], [b2_div]).
    The setup's on-curve checks ([Main/SetupChecks.v]: [on_g1], [on_g2], equations mod p on Z) mean "on E" and
    "on E'" in MathComp's fields ([on_g1_E], [on_g2_E']).  The affine chord and tangent formulas ([aff_add],
    [aff_dbl], slope (y2 - y1)/(x2 - x1) and 3x^2/(2y)) over any field commute with (x, y) |-> (x w^2, y w^3) for
    w <> 0 ([scale_add], [scale_dbl]) and with field morphisms ([fmap2_add], [fmap2_dbl]).  The untwist
    (x, y) |-> (x w^2, y w^3), F_p2 in F_p12 by [emb], maps E' into E ([untwist_on], as w^6 = xi: [w6_xi]) and
    keeps the formulas ([untwist_add], [untwist_dbl]).  That they form a group: the group-law box. *)

From HB Require Import structures.
From Stdlib Require Import ZArith Lia.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq ssralg poly qpoly qfpoly zmodp fintype.
From Groth16 Require Import Arith.Constants Pairing.Relations Math.Fields Math.Flat.
From Groth16 Require Cert.Zp Main.SetupChecks.
Set Implicit Arguments. Unset Strict Implicit. Unset Printing Implicit Defensive.
Import GRing.Theory PNI.
Local Open Scope ring_scope.
Local Notation F := 'F_pn.
Local Notation C6 := (qpolyC h6).
Local Notation C12 := (qpolyC h12).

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

(** ** E over F_p and E' over F_p2: the on-curve checks *)
Definition on_curve (K : fieldType) (b : K) (P : K * K) : Prop := P.2 ^+ 2 = P.1 ^+ 3 + b.

Definition b2 : F2 := psi2 Main.SetupChecks.TWIST_B.

Lemma phi_eqp a b : phi a = phi b <-> Cert.Zp.eqp a b.
Proof.
  rewrite /Cert.Zp.eqp. have Hp : (0 < p)%Z by unfold p; lia.
  split=> [H | H]; last by rewrite -phi_mod H phi_mod.
  apply: phi_inj; try (apply Z.mod_pos_bound; exact Hp). by rewrite !phi_mod.
Qed.

Lemma psi2_eqp a b : psi2 a = psi2 b <-> Cert.Zp.eqp a.1 b.1 /\ Cert.Zp.eqp a.2 b.2.
Proof.
  have Hp : (0 < p)%Z by unfold p; lia.
  have E : forall c, psi2 c = psi2 (c.1 mod p, c.2 mod p)%Z by move=> [c1 c2]; rewrite /psi2 /= !phi_mod.
  rewrite /Cert.Zp.eqp. split=> [H | [H1 H2]]; last by rewrite (E a) (E b) H1 H2.
  have Hr : forall c, reduced2 (c.1 mod p, c.2 mod p)%Z.
  { move=> c. split; apply Z.mod_pos_bound; exact Hp. }
  rewrite (E a) (E b) in H. move: (psi2_inj (Hr a) (Hr b) H) => [-> ->]. by split.
Qed.

Lemma psi2_addp a b : psi2 (a.1 + b.1, a.2 + b.2)%Z = psi2 a + psi2 b.
Proof.
  rewrite /psi2 -in_qpolyD. congr (in_qpoly h2 _).
  rewrite /= !phiD !polyCD mulrDl. exact: addrACA.
Qed.

Lemma psi2_cube x : psi2 (f2mul (f2mul x x) x) = psi2 x ^+ 3.
Proof. by rewrite !psi2_mul -expr2 -exprSr. Qed.

Theorem on_g1_E x y : Main.SetupChecks.on_g1 x y <-> on_curve (3%:R : F) (phi x, phi y).
Proof.
  rewrite /on_curve /=.
  have -> : (phi y ^+ 2 = phi x ^+ 3 + 3%:R) = (phi (y * y)%Z = phi (x * x * x + 3)%Z).
  { by rewrite phiD !phiM (@phi_nat 3%Z ltac:(lia)) !exprS expr0 !mulr1 mulrA. }
  exact: iff_sym (phi_eqp _ _).
Qed.

Theorem on_g2_E' x y : Main.SetupChecks.on_g2 x y <-> on_curve b2 (psi2 x, psi2 y).
Proof.
  rewrite /on_curve /=.
  have -> : (psi2 y ^+ 2 = psi2 x ^+ 3 + b2) =
    (psi2 (f2mul y y) = psi2 ((f2mul (f2mul x x) x).1 + Main.SetupChecks.TWIST_B.1,
                              (f2mul (f2mul x x) x).2 + Main.SetupChecks.TWIST_B.2)%Z).
  { by rewrite psi2_addp psi2_cube psi2_mul expr2. }
  apply: iff_sym. exact: psi2_eqp.
Qed.

(** b' = 3 / xi ([bn254.TWIST_B]). *)
Lemma psi2_3 : psi2 (3, 0)%Z = 3%:R.
Proof.
  rewrite /psi2 /= (@phi_nat 3%Z ltac:(lia)) phi0 polyC0 mul0r addr0 in_qpolyC. exact: rmorph_nat.
Qed.

Lemma b2_xi : b2 * xi2 = 3%:R.
Proof. by rewrite /b2 /xi2 -psi2_mul Main.SetupChecks.twist_b_xi psi2_3. Qed.

Lemma xi2_neq0 : xi2 != 0.
Proof. apply/eqP => H. have := xi2_not_cube 0. by rewrite H expr0n /= ?mulr0n eqxx. Qed.

Lemma b2_div : b2 = 3%:R / xi2.
Proof. by rewrite -b2_xi mulfK ?xi2_neq0. Qed.

(** ** The untwist (x, y) |-> (x w^2, y w^3): E'(F_p2) into E(F_p12), keeping the formulas *)
Definition emb (a : F2) : F12 := C12 (C6 a).

Fact emb_zmod : zmod_morphism emb.
Proof. move=> a b. by rewrite /emb !rmorphB. Qed.
Fact emb_monoid : monoid_morphism emb.
Proof. split; [by rewrite /emb !rmorph1 | move=> a b; by rewrite /emb !rmorphM]. Qed.
HB.instance Definition _ := GRing.isZmodMorphism.Build F2 F12 emb emb_zmod.
HB.instance Definition _ := GRing.isMonoidMorphism.Build F2 F12 emb emb_monoid.

Lemma w6_xi : w12 ^+ 6 = emb xi2.
Proof. by rewrite w12_6 xi2_E /emb rmorphD rmorph_nat rmorphD rmorph_nat. Qed.

Lemma w12_neq0 : w12 != 0.
Proof.
  apply/eqP => H. have H6 : emb xi2 = 0 by rewrite -w6_xi H expr0n /= ?mulr0n.
  have H6' : (emb : {rmorphism F2 -> F12}) xi2 = 0 := H6.
  move: xi2_neq0. by rewrite -(fmorph_eq0 emb) H6' eqxx.
Qed.

Definition untwist (P : F2 * F2) : F12 * F12 := scale w12 (fmap2 emb P).

Theorem untwist_on P : on_curve b2 P -> on_curve (3%:R : F12) (untwist P).
Proof.
  rewrite /on_curve /untwist /scale /fmap2; cbn [fst snd]; move=> H.
  have H2 : (w12 ^+ 3) ^+ 2 = emb xi2 by rewrite -exprM w6_xi.
  have H3 : (w12 ^+ 2) ^+ 3 = emb xi2 by rewrite -exprM w6_xi.
  rewrite [(emb _ * _) ^+ 2]exprMn [(emb _ * _) ^+ 3]exprMn H2 H3.
  have E : emb (P.2 ^+ 2 * xi2) = emb (P.1 ^+ 3 * xi2 + 3%:R) by rewrite H mulrDl b2_xi.
  rewrite rmorphM rmorphXn rmorphD rmorphM rmorphXn rmorph_nat in E. exact: E.
Qed.

Theorem untwist_add P Q : untwist (aff_add P Q) = aff_add (untwist P) (untwist Q).
Proof. by rewrite /untwist fmap2_add scale_add // w12_neq0. Qed.

Theorem untwist_dbl P : untwist (aff_dbl P) = aff_dbl (untwist P).
Proof. by rewrite /untwist fmap2_dbl scale_dbl // w12_neq0. Qed.
