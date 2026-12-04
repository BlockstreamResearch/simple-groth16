(** * The flat form of F_p12: F_p[w]/(w^12 - 18 w^6 + 82) (M6a)

    [poly.py]'s F_p12: polynomials in w of degree < 12 modulo [M] = w^12 - 18 w^6 + 82.  In the tower
    ([Math/Fields.v]) w^2 = v, v^3 = xi = 9 + u, u^2 = -1, so w^6 - 9 = u and M(w) = (w^6 - 9)^2 + 1 = 0 ([M_root]).
    [to_flat]: evaluation at w (F_p embedded in F_p12), a ring morphism from {poly %/ M} ([to_flatD], [to_flatM],
    [to_flat1], [to_flatX]: X goes to w).  [from_tower] is [poly.from_tower]: u^a v^b w^c becomes
    (w^6 - 9)^a w^(2b + c), and F_p2's a0 + a1 u becomes [phi_p] = a0 + a1 (w^6 - 9) ([poly.phi], [to_flat_phi]).
    [from_towerK]: to_flat undoes from_tower; both rings have p^12 elements, so [to_flat_bij]: to_flat is a
    bijection, with inverse from_tower ([to_flatK]; [poly.to_tower] is to_flat in coordinates). *)

From HB Require Import structures.
From Stdlib Require Import ZArith Lia.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq div prime fintype finfun bigop.
From mathcomp Require Import ssralg poly polydiv finalg zmodp qpoly qfpoly finfield.
From Groth16 Require Import Math.Fields.
Set Implicit Arguments. Unset Strict Implicit. Unset Printing Implicit Defensive.
Import GRing.Theory PNI.
Local Open Scope ring_scope.
Local Notation F := 'F_pn.

(** ** Generic facts on {poly %/ h} *)
Lemma in_qpolyC (R : comNzRingType) (h : {poly R}) (c : R) : in_qpoly h c%:P = qpolyC h c.
Proof.
  have H : (in_qpoly h c%:P : {poly R}) = (qpolyC h c : {poly R}).
  { rewrite in_qpoly_small ?qpolyCE //. exact: leq_ltn_trans (size_polyC_leq1 c) (size_mk_monic_gt1 h). }
  exact: val_inj H.
Qed.

Lemma qpoly_expand (R : comNzRingType) (h : {poly R}) (x : {poly %/ h}) n :
  (size (x : {poly R}) <= n)%N -> x = \sum_(i < n) qpolyC h ((x : {poly R})`_i) * 'qX ^+ i.
Proof.
  move=> Hn. transitivity (in_qpoly h ((x : {poly R}) \Po 'X)).
  { have H : (x : {poly R}) = (in_qpoly h ((x : {poly R}) \Po 'X) : {poly R})
      by rewrite comp_polyXr in_qpoly_small ?size_mk_monic.
    exact: val_inj H. }
  rewrite in_qpoly_comp_horner (@horner_coef_wide _ n); first by apply: leq_trans _ Hn; rewrite /map_poly; exact: size_poly.
  apply: eq_bigr => i _. by rewrite coef_map.
Qed.

Lemma quad_id (R : comNzRingType) (y : R) : y ^+ 2 - 18%:R * y + 82%:R = (y - 9%:R) ^+ 2 + 1.
Proof.
  rewrite sqrrB -mulrnAr -[9%:R *+ 2]mulrnA -natrX [18%:R * y]mulrC.
  have -> : (82%:R : R) = (9 ^ 2)%:R + 1 by rewrite -[82%N]/(9 ^ 2 + 1)%N natrD.
  have -> : (18%:R : R) = (9 * 2)%:R by []. by rewrite addrA.
Qed.

(** ** The tower's elements u, v, w and the embedding of F_p *)
Local Notation C2 := (qpolyC h2).
Local Notation C6 := (qpolyC h6).
Local Notation C12 := (qpolyC h12).
Definition u2 : F2 := 'qX.
Definition w12 : F12 := 'qX.

Lemma u2_sq : u2 ^+ 2 = -1.
Proof.
  rewrite /u2 /qpolyX -in_qpolyX.
  have -> : ('X ^+ 2 : {poly F}) = (-1)%:P + 1 * h2 by rewrite mul1r /h2 polyCN addrC addrK.
  by rewrite in_qpoly_mod ?size_h2 ?monicXnaddC // in_qpolyC rmorphN1.
Qed.

Lemma xi2_E : xi2 = 9%:R + u2.
Proof.
  rewrite /xi2 /psi2 /XI /= (@phi_nat 9%Z ltac:(lia)).
  by rewrite phi1 polyC1 mul1r in_qpolyD in_qpolyC rmorph_nat.
Qed.

Lemma w12_sq : w12 ^+ 2 = C12 v6.
Proof.
  rewrite /w12 /qpolyX -in_qpolyX.
  have -> : ('X ^+ 2 : {poly F6}) = v6%:P + 1 * h12 by rewrite mul1r /h12 addrC subrK.
  by rewrite in_qpoly_mod ?size_h12 ?monicXnsubC // in_qpolyC.
Qed.

Definition U : F12 := C12 (C6 u2).

Lemma w12_6 : w12 ^+ 6 = 9%:R + U.
Proof.
  have -> : w12 ^+ 6 = (w12 ^+ 2) ^+ 3 by rewrite -exprM.
  rewrite w12_sq -rmorphXn v6_cube in_qpolyC xi2_E.
  by rewrite /U rmorphD rmorph_nat rmorphD rmorph_nat.
Qed.

Lemma U_sq : U ^+ 2 = -1.
Proof.
  have H : (u2 ^+ 2 : {poly %/ h2}) = -1 := u2_sq.
  by rewrite /U -rmorphXn -rmorphXn H !rmorphN1.
Qed.

Definition E (a : F) : F12 := C12 (C6 (C2 a)).

Fact E_zmod : zmod_morphism E.
Proof. move=> a b. by rewrite /E !rmorphB. Qed.
Fact E_monoid : monoid_morphism E.
Proof. split; [by rewrite /E !rmorph1 | move=> a b; by rewrite /E !rmorphM]. Qed.
HB.instance Definition _ := GRing.isZmodMorphism.Build F F12 E E_zmod.
HB.instance Definition _ := GRing.isMonoidMorphism.Build F F12 E E_monoid.

Lemma E_comm : commr_rmorph E w12.
Proof. move=> a. exact: mulrC. Qed.

Local Notation hm := (horner_morph E_comm).
Local Notation hmr := (horner_morph E_comm : {rmorphism {poly F} -> F12}).

Lemma hmC (a : F) : hmr a%:P = E a. Proof. exact: horner_morphC. Qed.
Lemma hmX : hmr 'X = w12. Proof. exact: horner_morphX. Qed.

(** ** M = w^12 - 18 w^6 + 82, and M(w) = 0 in F_p12 *)
Definition Mlow : {poly F} := (82%:R : F)%:P - (18%:R : F)%:P * 'X^6.
Definition M : {poly F} := 'X^12 + Mlow.

Lemma size_low : (size Mlow < 13)%N.
Proof.
  rewrite /Mlow. apply: (leq_ltn_trans (size_polyD _ _)).
  rewrite gtn_max (leq_ltn_trans (size_polyC_leq1 _)) //= size_polyN mul_polyC.
  by rewrite (leq_ltn_trans (size_scale_leq _ _)) // size_polyXn.
Qed.

Lemma size_M : size M = 13.
Proof. have Hl := size_low. by rewrite /M size_polyDl ?size_polyXn. Qed.

Lemma M_monic : M \is monic.
Proof. have Hl := size_low. by rewrite monicE /M lead_coefDl ?lead_coefXn ?size_polyXn. Qed.

Lemma M_root : hm M = 0.
Proof.
  rewrite /M /Mlow rmorphD rmorphXn rmorphB rmorphM rmorphXn !hmC hmX !rmorph_nat.
  have -> : w12 ^+ 12 = (w12 ^+ 6) ^+ 2 by rewrite -exprM.
  by rewrite addrA addrAC quad_id w12_6 [9%:R + U]addrC addrK U_sq addNr.
Qed.

(** ** The flat ring F_p[w]/(M), and to_flat: evaluation at w, a ring morphism into F_p12 *)
Local Notation Fw := {poly %/ M}.

Lemma mk_monic_M : mk_monic M = M.
Proof. by rewrite mk_monic_id ?size_M ?M_monic. Qed.

Lemma hm_mod q : hm (Pdiv.Ring.rmodp q (mk_monic M)) = hm q.
Proof.
  have HM : hmr M = 0 := M_root.
  rewrite mk_monic_M {2}(Pdiv.RingMonic.rdivp_eq M_monic q) rmorphD rmorphM HM mulr0 add0r. done.
Qed.

Definition to_flat (r : Fw) : F12 := hm (r : {poly F}).

Lemma to_flat_in q : to_flat (in_qpoly M q) = hm q.
Proof. exact: hm_mod. Qed.

Lemma to_flatD r s : to_flat (r + s) = to_flat r + to_flat s.
Proof. by rewrite /to_flat poly_of_qpolyD rmorphD. Qed.

Lemma to_flatM r s : to_flat (r * s) = to_flat r * to_flat s.
Proof. by rewrite /to_flat poly_of_qpolyM hm_mod rmorphM. Qed.

Lemma to_flat1 : to_flat 1 = 1.
Proof. have -> : (1 : Fw) = in_qpoly M 1 by rewrite in_qpoly1. by rewrite to_flat_in rmorph1. Qed.

Lemma to_flatX : to_flat (in_qpoly M 'X) = w12.
Proof. rewrite to_flat_in. exact: hmX. Qed.

(** ** from_tower ([poly.from_tower]): u^a v^b w^c is (w^6 - 9)^a w^(2b + c); F_p2 by [phi_p] ([poly.phi]) *)
Definition phi_p (a : F2) : {poly F} :=
  ((a : {poly F})`_0 - 9%:R * (a : {poly F})`_1)%:P + ((a : {poly F})`_1)%:P * 'X^6.
Definition tw6 (c : F6) : {poly F} := \sum_(b < 3) phi_p ((c : {poly F2})`_b) * 'X^(2 * b).
Definition tw12 (x : F12) : {poly F} := \sum_(j < 2) tw6 ((x : {poly F6})`_j) * 'X^j.
Definition from_tower (x : F12) : Fw := in_qpoly M (tw12 x).

Lemma lin_id (R : comNzRingType) (x y z : R) : x - 9%:R * y + y * (9%:R + z) = x + y * z.
Proof. by rewrite mulrDr [y * 9%:R]mulrC addrA subrK. Qed.

Lemma expand2 (a : F2) : a = C2 (a : {poly F})`_0 + C2 (a : {poly F})`_1 * u2.
Proof.
  have Hs : (size (a : {poly F}) <= 2)%N.
  { have Hm : size (mk_monic h2) = 3 by rewrite mk_monic_id ?size_h2 ?monicXnaddC.
    exact: leq_trans (size_mk_monic a) (eq_leq Hm). }
  rewrite {1}(@qpoly_expand _ h2 a 2 Hs) !big_ord_recl big_ord0 /=.
  by rewrite expr0 mulr1 expr1 addr0.
Qed.

Lemma expand6 (c : F6) : c = \sum_(b < 3) C6 ((c : {poly F2})`_b) * v6 ^+ b.
Proof.
  have Hs : (size (c : {poly F2}) <= 3)%N.
  { have Hm : size (mk_monic h6) = 4 by rewrite mk_monic_id ?size_h6 ?monicXnsubC.
    exact: leq_trans (size_mk_monic c) (eq_leq Hm). }
  exact: (@qpoly_expand _ h6 c 3 Hs).
Qed.

Lemma expand12 (x : F12) : x = \sum_(j < 2) C12 ((x : {poly F6})`_j) * w12 ^+ j.
Proof.
  have Hs : (size (x : {poly F6}) <= 2)%N.
  { have Hm : size (mk_monic h12) = 3 by rewrite mk_monic_id ?size_h12 ?monicXnsubC.
    exact: leq_trans (size_mk_monic x) (eq_leq Hm). }
  exact: (@qpoly_expand _ h12 x 2 Hs).
Qed.

Lemma hm_phi (a : F2) : hmr (phi_p a) = C12 (C6 a).
Proof.
  rewrite /phi_p rmorphD rmorphM rmorphXn !hmC hmX w12_6 rmorphB rmorphM rmorph_nat.
  rewrite [in RHS](expand2 a) rmorphD rmorphM rmorphD rmorphM.
  exact: lin_id.
Qed.

Lemma hm_tw6 (c : F6) : hmr (tw6 c) = C12 c.
Proof.
  rewrite /tw6 rmorph_sum [in RHS](expand6 c) rmorph_sum. apply: eq_bigr => b _.
  by rewrite rmorphM rmorphXn hmX hm_phi exprM w12_sq rmorphM rmorphXn.
Qed.

Lemma hm_tw12 (x : F12) : hmr (tw12 x) = x.
Proof.
  rewrite /tw12 rmorph_sum [in RHS](expand12 x). apply: eq_bigr => j _.
  by rewrite rmorphM rmorphXn hmX hm_tw6.
Qed.

Lemma from_towerK : cancel from_tower to_flat.
Proof. move=> x. rewrite /from_tower to_flat_in. exact: hm_tw12. Qed.

Lemma to_flat_phi (a : F2) : to_flat (in_qpoly M (phi_p a)) = C12 (C6 a).
Proof. rewrite to_flat_in. exact: hm_phi. Qed.

(** ** Both have p^12 elements: to_flat is a bijection, with inverse from_tower *)
Lemma card_Fw : #|Fw| = (pn ^ 12)%N.
Proof. by rewrite card_qpoly mk_monic_M size_M (card_Fp pn_prime). Qed.

Lemma card_F12_pn : #|F12| = (pn ^ 12)%N.
Proof. by rewrite card_F12 card_F6 card_F2 -!expnM. Qed.

Theorem to_flat_bij : bijective to_flat.
Proof.
  have Hb : bijective from_tower.
  { apply: (inj_card_bij (can_inj from_towerK)). by rewrite card_Fw card_F12_pn. }
  exact: bij_can_bij Hb _ from_towerK.
Qed.

Lemma to_flatK : cancel to_flat from_tower.
Proof. apply/(bij_can_sym to_flat_bij). exact: from_towerK. Qed.
