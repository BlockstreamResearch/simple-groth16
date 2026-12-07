(** * The points of y^2 = x^3 + b as a finite group (M6a, group orders)

    Over a finite field F with 2, 3, b nonzero, [GroupLaw]'s [add] makes [pt] = {P | ocb P} a MathComp
    [finGroupType].  From it: a point's order from its multiples ([order_eq]), Lagrange ([order_dvd_card]), a point
    of order #E generates E ([gen_all]), prime torsion in a cyclic E ([prime_torsion]), double-and-add is repeated
    addition ([bmul_mulp]).  The [is_order] forms state these without the group, whose instance needs 2, 3, b <> 0
    and so cannot be inferred from a concrete curve. *)

From HB Require Import structures.
From Stdlib Require Import BinNums PArith Lia.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq choice fintype finset div prime ssralg.
From mathcomp Require Import finalg fingroup cyclic.
From Groth16 Require Import Math.Curves Math.GroupLaw.
Set Implicit Arguments. Unset Strict Implicit. Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.

(** n P = P + ... + P, and by double-and-add on a positive. *)
Section Mul.
Variable K : fieldType.
Definition mulp (n : nat) (P : option (K * K)) := iter n (add P) None.
Fixpoint bmul (k : positive) (P : option (K * K)) :=
  match k with
  | xH => P
  | xO k' => let Q := bmul k' P in add Q Q
  | xI k' => let Q := bmul k' P in add (add Q Q) P
  end.
End Mul.

Section PointGroup.
Variables (F : finFieldType) (b : F).
Hypotheses (H2 : (2%:R : F) != 0) (H3 : (3%:R : F) != 0) (Hb : b != 0).

Definition ocb (P : option (F * F)) : bool := if P is Some p then p.2 ^+ 2 == p.1 ^+ 3 + b else true.
Lemma ocP P : oc b P <-> ocb P.
Proof. case: P => [p|] //=. rewrite /on_curve. by split => [->|/eqP]. Qed.

Definition pt : Type := {P : option (F * F) | ocb P}.
HB.instance Definition _ := Finite.copy pt {P : option (F * F) | ocb P}.

Lemma oc_val (x : pt) : oc b (sval x). Proof. apply/ocP. exact: (svalP x). Qed.

Definition mulP (x y : pt) : pt := exist _ (add (sval x) (sval y)) (iffLR (ocP _) (oc_add H2 (oc_val x) (oc_val y))).
Definition oneP : pt := exist _ None isT.
Definition invP (x : pt) : pt := exist _ (neg (sval x)) (iffLR (ocP _) (oc_neg (oc_val x))).

Lemma pt_eq (x y : pt) : sval x = sval y -> x = y.
Proof. case: x y => [P HP] [Q HQ] /= E. subst Q. by rewrite (bool_irrelevance HP HQ). Qed.

Lemma mulPA : associative mulP.
Proof. move=> x y z. apply: pt_eq => /=. exact: (addA H2 H3 Hb (oc_val x) (oc_val y) (oc_val z)). Qed.
Lemma mul1P : left_id oneP mulP. Proof. by move=> x; apply: pt_eq. Qed.
Lemma mulVP : left_inverse oneP invP mulP.
Proof. move=> x. apply: pt_eq => /=. by rewrite (addC (oc_neg (oc_val x)) (oc_val x)) addN. Qed.

HB.instance Definition _ := Finite_isGroup.Build pt mulPA mul1P mulVP.

Lemma val_mul (x y : pt) : sval (x * y)%g = add (sval x) (sval y). Proof. by []. Qed.
Lemma val_one : sval (1%g : pt) = None. Proof. by []. Qed.
Lemma val_exp (x : pt) n : sval (x ^+ n)%g = mulp n (sval x).
Proof. elim: n => [|n IH] //. by rewrite expgS val_mul IH. Qed.

Lemma card_pt : #|{: pt}| = #|[set P | ocb P]|.
Proof. by rewrite cardsE card_sig. Qed.

Lemma val_pt P (HP : ocb P) : sval (exist _ P HP : pt) = P. Proof. by []. Qed.

(** The order of a point from its multiples: [N P = O] and [(N / l) P <> O] for every prime l of N. *)
Lemma order_eq P (HP : ocb P) N : (0 < N)%N -> mulp N P = None ->
  (forall l, prime l -> (l %| N)%N -> mulp (N %/ l) P <> None) -> #[exist _ P HP : pt]%g = N.
Proof.
  move=> N0 HN Hl. set x : pt := exist _ P HP.
  have xn n : (x ^+ n == 1)%g = (mulp n P == None).
  { apply/eqP/eqP => [E|E]; first by rewrite -(val_pt HP) -val_exp E. by apply: pt_eq; rewrite val_exp. }
  have dN : (#[x]%g %| N)%N by rewrite order_dvdn xn HN.
  apply/eqP; apply: contraT => Hne.
  have d0 : (0 < #[x]%g)%N := order_gt0 x.
  have Ek : (N %/ #[x]%g * #[x]%g)%N = N := divnK dN.
  have Hq : (1 < N %/ #[x]%g)%N.
  { case: (N %/ #[x]%g) Ek => [|[|k]] //= Ek; first by move: N0; rewrite -Ek.
    by move: Hne; rewrite -Ek mul1n eqxx. }
  have lp := pdiv_prime Hq. have ld : (pdiv (N %/ #[x]%g) %| N %/ #[x]%g)%N := pdiv_dvd _.
  have lN : (pdiv (N %/ #[x]%g) %| N)%N := dvdn_trans ld (dvdn_div dN).
  have dl : (#[x]%g %| N %/ pdiv (N %/ #[x]%g))%N.
  { rewrite dvdn_divRL // -{2}Ek mulnC dvdn_pmul2r //. }
  case: (Hl _ lp lN). apply/eqP. by rewrite -xn -order_dvdn.
Qed.

(** Lagrange: the order of a point divides #E. *)
Lemma order_dvd_card (x : pt) : (#[x]%g %| #|[set P | ocb P]|)%N.
Proof. by rewrite -card_pt -cardsT order_dvdG ?in_setT. Qed.

(** A point whose order is #E generates E. *)
Lemma gen_all P (HP : ocb P) : #[exist _ P HP : pt]%g = #|[set Q | ocb Q]| ->
  forall Q, oc b Q -> exists k, Q = mulp k P.
Proof.
  move=> Ho Q HQ. set x : pt := exist _ P HP.
  have Hc : <[x]>%g = [set: pt].
  { apply/eqP. rewrite eqEcard subsetT cardsT card_pt -Ho. exact: leqnn. }
  have HQ' : ocb Q by apply/ocP.
  have : (exist _ Q HQ' : pt) \in <[x]>%g by rewrite Hc in_setT.
  case/cycleP => k Ek. exists k. by rewrite -(val_pt HP) -val_exp -Ek.
Qed.

(** Its points of order dividing l, for l | #E, are the multiples of (#E / l) P. *)
Lemma torsion P (HP : ocb P) l : #[exist _ P HP : pt]%g = #|[set Q | ocb Q]| -> (l %| #|[set Q | ocb Q]|)%N ->
  forall Q, oc b Q -> mulp l Q = None -> exists j, Q = mulp j (mulp (#|[set Q | ocb Q]| %/ l) P).
Proof.
  move=> Ho Hl Q HQ HlQ. case: (gen_all Ho HQ) => k Ek.
  have N0 : (0 < #|[set Q | ocb Q]|)%N by rewrite -Ho order_gt0.
  have l0 : (0 < l)%N by rewrite lt0n; apply: contraTneq Hl => ->; rewrite dvd0n -lt0n.
  have xkl : ((exist _ P HP : pt) ^+ (k * l) = 1)%g.
  { apply: pt_eq. by rewrite expgM !val_exp val_pt -Ek val_one. }
  have : (#|[set Q | ocb Q]| %| k * l)%N by rewrite -Ho order_dvdn xkl.
  rewrite -{1}(divnK Hl) dvdn_pmul2r // => /dvdnP [j Ej].
  exists j. by rewrite Ek Ej mulnC -(val_pt HP) -val_exp expgM !val_exp.
Qed.

(** Double-and-add is repeated addition. *)
Lemma bmul_val (x : pt) k : bmul k (sval x) = sval (x ^+ Pos.to_nat k)%g.
Proof.
  elim: k => [k IH|k IH|]; cbn [bmul].
  - have -> : Pos.to_nat (xI k) = ((Pos.to_nat k + Pos.to_nat k).+1)%N by rewrite Pos2Nat.inj_xI multE mul2n addnn.
    by rewrite IH -!val_mul expgSr expgD.
  - have -> : Pos.to_nat (xO k) = (Pos.to_nat k + Pos.to_nat k)%N by rewrite Pos2Nat.inj_xO multE mul2n addnn.
    by rewrite IH -val_mul expgD.
  - by rewrite expg1.
Qed.

Lemma bmul_mulp P k : oc b P -> bmul k P = mulp (Pos.to_nat k) P.
Proof. move=> HP. have HP' : ocb P by apply/ocP. by rewrite -(val_pt HP') bmul_val val_exp. Qed.

Lemma ocb_add P Q : ocb P -> ocb Q -> ocb (add P Q).
Proof. move=> /ocP HP /ocP HQ. apply/ocP. exact: oc_add. Qed.

(** A point of prime order l: [l P = O], P <> O. *)
Lemma order_prime P (HP : ocb P) l : prime l -> P <> None -> mulp l P = None -> #[exist _ P HP : pt]%g = l.
Proof.
  move=> lp P0 Hl. apply: order_eq => //; first exact: prime_gt0.
  move=> q qp. rewrite dvdn_prime2 // => /eqP ->. rewrite divnn prime_gt0 //. by case: P P0 {HP Hl}.
Qed.

(** The sum of points of coprime orders m, n has order m n. *)
Lemma order_add P Q (HP : ocb P) (HQ : ocb Q) m n : #[exist _ P HP : pt]%g = m -> #[exist _ Q HQ : pt]%g = n ->
  coprime m n -> #[exist _ (add P Q) (ocb_add HP HQ) : pt]%g = (m * n)%N.
Proof.
  move=> Hm Hn Hc.
  have -> : (exist _ (add P Q) (ocb_add HP HQ) : pt) = ((exist _ P HP : pt) * (exist _ Q HQ : pt))%g by apply: pt_eq.
  rewrite orderM; last first.
  - exact: (congr2 muln Hm Hn).
  - by rewrite -Hm -Hn in Hc.
  rewrite /commute. apply: pt_eq. rewrite !val_mul !val_pt. apply: addC; exact/ocP.
Qed.

Lemma mulpC P a c : oc b P -> mulp a (mulp c P) = mulp c (mulp a P).
Proof.
  move=> HP. have HP' : ocb P by apply/ocP.
  by rewrite -(val_pt HP') -!val_exp -!expgM mulnC.
Qed.

(** In a cyclic E, the points Q with l Q = O, l prime, are the multiples of any one P <> O among them. *)
Lemma prime_torsion g (Hg : ocb g) P (HP : ocb P) l :
  #[exist _ g Hg : pt]%g = #|[set Q | ocb Q]| -> prime l -> P <> None -> mulp l P = None ->
  forall Q, oc b Q -> mulp l Q = None -> exists j, Q = mulp j P.
Proof.
  move=> Ho lp P0 HlP Q HQ HlQ. have HQ' : ocb Q by apply/ocP.
  have Hcyc : cyclic [set: pt].
  { apply/cyclicP. exists (exist _ g Hg). apply/eqP. rewrite eq_sym eqEcard subsetT cardsT card_pt -Ho.
    exact: leqnn. }
  case: (eqVneq Q None) => [EQ|Q0]; first by exists 0%N; rewrite EQ.
  have ox := order_prime HP lp P0 HlP.
  have oy : #[exist _ Q HQ' : pt]%g = l by apply: order_prime => //; apply/eqP.
  have E : <[exist _ Q HQ' : pt]>%g = <[exist _ P HP : pt]>%g.
  { apply/eqP. by rewrite (eq_subG_cyclic Hcyc) ?subsetT // -!orderE ox oy. }
  have : (exist _ Q HQ' : pt) \in <[exist _ P HP : pt]>%g by rewrite -E cycle_id.
  case/cycleP => j Ej. exists j. by rewrite -(val_pt HQ') Ej val_exp.
Qed.

(** Group-free orders: [is_order P n] is #[P] = n, for use where the group's instance cannot be inferred. *)
Definition is_order (P : option (F * F)) (n : nat) : Prop := forall k, mulp k P = None <-> (n %| k)%N.

Lemma exp1P P (HP : ocb P) k : ((exist _ P HP : pt) ^+ k == 1)%g = (mulp k P == None).
Proof. apply/eqP/eqP => [E|E]; first by rewrite -(val_pt HP) -val_exp E. by apply: pt_eq; rewrite val_exp. Qed.

Lemma is_orderP P (HP : ocb P) n : is_order P n <-> #[exist _ P HP : pt]%g = n.
Proof.
  split => [H|<- k].
  - apply/eqP. rewrite eqn_dvd. apply/andP; split.
    + rewrite order_dvdn exp1P. apply/eqP. exact/H.
    + apply/H. apply/eqP. by rewrite -exp1P expg_order.
  - rewrite order_dvdn exp1P. exact: (rwP eqP).
Qed.

Lemma is_order_prime P l : ocb P -> prime l -> P <> None -> mulp l P = None -> is_order P l.
Proof. move=> HP lp P0 Hl. apply/(is_orderP HP). exact: order_prime. Qed.

Lemma is_order_add P Q m n : ocb P -> ocb Q -> is_order P m -> is_order Q n -> coprime m n ->
  is_order (add P Q) (m * n).
Proof.
  move=> HP HQ /(is_orderP HP) Hm /(is_orderP HQ) Hn Hc. apply/(is_orderP (ocb_add HP HQ)). exact: order_add.
Qed.

Lemma is_order_dvd P n : ocb P -> is_order P n -> (n %| #|[set Q | ocb Q]|)%N.
Proof. move=> HP /(is_orderP HP) <-. exact: order_dvd_card. Qed.

Lemma is_order_gen P : ocb P -> is_order P #|[set Q | ocb Q]| -> forall Q, oc b Q -> exists k, Q = mulp k P.
Proof. move=> HP /(is_orderP HP). exact: gen_all. Qed.

Lemma is_order_torsion g P l : ocb g -> is_order g #|[set Q | ocb Q]| -> ocb P -> prime l -> P <> None ->
  mulp l P = None -> forall Q, oc b Q -> mulp l Q = None -> exists j, Q = mulp j P.
Proof. move=> Hg /(is_orderP Hg) Ho HP. exact: (prime_torsion HP Ho). Qed.
End PointGroup.
