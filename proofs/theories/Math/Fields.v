(** * BN254's field tower F_p < F_p2 < F_p6 < F_p12 (M6a)

    In MathComp.  F_p = ['F_pn], pn = p as a nat ([PNI] seals it: nat is unary, nothing may unfold it), prime by
    [p_prime] ([pn_prime]).  F_p2 = F_p[u]/(u^2 + 1) ([h2_mi]: -1 is not a square, as p = 3 mod 4).
    F_p6 = F_p2[v]/(v^3 - xi), xi = 9 + u ([h6_mi]: xi is not a cube, xi^((p^2 - 1)/3) <> 1).
    F_p12 = F_p6[w]/(w^2 - v) ([h12_mi]: v is not a square, v^((p^6 - 1)/2) = xi^((p^6 - 1)/6) <> 1).
    The two powers are computed in [Pairing/Relations.v]'s model of F_p2 on Z pairs ([f2mul], [f2powp]), which
    [psi2] maps into F_p2 as a morphism ([psi2_mul], [psi2_pow]), injective on reduced pairs ([psi2_inj]).
    Sizes: [card_F2], [card_F6], [card_F12]. *)

From Stdlib Require Import ZArith Znumtheory Lia.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq div prime fintype finfun bigop.
From mathcomp Require Import ssralg poly polydiv finalg zmodp qpoly qfpoly finfield.
From Groth16 Require Import Arith.Constants Math.Primes Pairing.Relations.
Set Implicit Arguments. Unset Strict Implicit. Unset Printing Implicit Defensive.
Import GRing.Theory.

(* p as a nat, sealed: nat is unary, so nothing may unfold it. *)
Module Type PN.
  Parameter pn : nat.
  Parameter pn_eq : Z.of_nat pn = p.
End PN.
Module PNI : PN.
  Definition pn : nat := Z.to_nat p.
  Lemma pn_eq : Z.of_nat pn = p.
  Proof. unfold pn. apply Z2Nat.id. unfold p. lia. Qed.
End PNI.
Import PNI.

Lemma prime_bridge (n : nat) : Znumtheory.prime (Z.of_nat n) -> prime n.
Proof.
  intros Hp. apply/primeP. split.
  - apply/ltP. pose proof (prime_ge_2 _ Hp). lia.
  - intros d Hd. move/dvdnP: Hd => [k Hk]. apply/orP.
    assert (Hz : (Z.of_nat d | Z.of_nat n)%Z).
    { exists (Z.of_nat k). rewrite Hk -Nat2Z.inj_mul. reflexivity. }
    destruct (Z.eq_dec (Z.of_nat d) 1) as [E|E]; [left; apply/eqP; lia|right; apply/eqP].
    pose proof (prime_ge_2 _ Hp) as H2.
    destruct (proj2 (prime_alt _) Hp) as [_ Hn].
    assert (Hd0 : (0 < Z.of_nat d)%Z).
    { destruct d; [|lia]. rewrite Hk muln0 /= in H2. lia. }
    apply Z.divide_pos_le in Hz; [|lia].
    destruct (Z.eq_dec (Z.of_nat d) (Z.of_nat n)); [lia|].
    exfalso. apply (Hn (Z.of_nat d)); [lia|]. exists (Z.of_nat k). rewrite Hk -Nat2Z.inj_mul. reflexivity.
Qed.

Lemma pn_prime : prime pn.
Proof. apply prime_bridge. rewrite pn_eq. exact p_prime. Qed.

Local Notation F := 'F_pn.
Local Open Scope ring_scope.

Lemma p_pos : (0 < p)%Z. Proof. unfold p. lia. Qed.

Lemma pn_gt2 : (2 < pn)%N.
Proof. apply/ltP. apply Nat2Z.inj_lt. rewrite pn_eq. unfold p. lia. Qed.

(** ** Z into F_p *)
Definition phi (z : Z) : F := (Z.to_nat (z mod p))%:R.

Lemma to_nat_mod z : (0 <= z)%Z -> Z.to_nat (z mod p) = (Z.to_nat z %% pn)%N.
Proof.
  intros Hz. have Hp := p_pos.
  pose proof (Z.div_mod z p ltac:(lia)) as Hd. pose proof (Z.mod_pos_bound z p Hp) as Hr.
  have Hq : (0 <= z / p)%Z by apply Z.div_pos; lia.
  have E : Z.to_nat z = (Z.to_nat (z / p) * pn + Z.to_nat (z mod p))%N.
  { rewrite -plusE -multE. apply Nat2Z.inj. rewrite Nat2Z.inj_add Nat2Z.inj_mul pn_eq !Z2Nat.id; lia. }
  rewrite E modnMDl modn_small //. apply/ltP. apply Nat2Z.inj_lt. rewrite pn_eq Z2Nat.id; lia.
Qed.

Lemma phi_nat z : (0 <= z)%Z -> phi z = (Z.to_nat z)%:R.
Proof. intros Hz. by rewrite /phi to_nat_mod // (Fp_nat_mod pn_prime). Qed.

Lemma phi0 : phi 0 = 0. Proof. by rewrite phi_nat. Qed.

Lemma phi1 : phi 1 = 1. Proof. by rewrite phi_nat. Qed.

Lemma phi_mod z : phi (z mod p) = phi z.
Proof. by rewrite /phi Zmod_mod. Qed.

Lemma phi_nn a b : (0 <= a)%Z -> (0 <= b)%Z -> (phi a = phi b) = ((Z.to_nat a)%:R = (Z.to_nat b)%:R :> F).
Proof. intros Ha Hb. by rewrite (phi_nat Ha) (phi_nat Hb). Qed.

Lemma phiD a b : phi (a + b) = phi a + phi b.
Proof.
  have Hp := p_pos. pose proof (Z.mod_pos_bound a p Hp). pose proof (Z.mod_pos_bound b p Hp).
  rewrite -(phi_mod (a + b)) Zplus_mod phi_mod -(phi_mod a) -(phi_mod b).
  have Hs : (0 <= a mod p + b mod p)%Z by lia.
  rewrite (phi_nat Hs) (phi_nat (proj1 H)) (phi_nat (proj1 H0)) (Z2Nat.inj_add _ _ (proj1 H) (proj1 H0)).
  by rewrite plusE natrD.
Qed.

Lemma phiM a b : phi (a * b) = phi a * phi b.
Proof.
  have Hp := p_pos. pose proof (Z.mod_pos_bound a p Hp). pose proof (Z.mod_pos_bound b p Hp).
  rewrite -(phi_mod (a * b)) Zmult_mod phi_mod -(phi_mod a) -(phi_mod b).
  have Hs : (0 <= a mod p * (b mod p))%Z by nia.
  rewrite (phi_nat Hs) (phi_nat (proj1 H)) (phi_nat (proj1 H0)) (Z2Nat.inj_mul _ _ (proj1 H) (proj1 H0)).
  by rewrite multE natrM.
Qed.

Lemma phiN a : phi (- a) = - phi a.
Proof. apply/eqP. by rewrite -subr_eq0 opprK -phiD Z.add_opp_diag_l phi0. Qed.


Lemma phi_inj a b : (0 <= a < p)%Z -> (0 <= b < p)%Z -> phi a = phi b -> a = b.
Proof.
  intros Ha Hb H. rewrite !phi_nat in H; try lia. move/(congr1 (fun y : F => nat_of_ord y)): H. rewrite !(val_Fp_nat pn_prime).
  rewrite !modn_small; try (apply/ltP; apply Nat2Z.inj_lt; rewrite pn_eq Z2Nat.id; lia).
  intros E. apply Z2Nat.inj; lia.
Qed.

(** ** Fermat in F_p, and -1 is not a square (p = 3 mod 4) *)
Lemma fermatF (x : F) : x != 0 -> x ^+ (pn - 1) = 1.
Proof.
  intros Hx. have Hn : (pn - 1).+1 = pn by rewrite subn1 prednK // prime_gt0 // pn_prime.
  have E : x * x ^+ (pn - 1) = x ^+ pn by rewrite -exprS Hn.
  have := expf_card x. rewrite (card_Fp pn_prime) -E => H. apply: (mulfI Hx). by rewrite H mulr1.
Qed.

Lemma neg1_not_square (x : F) : x * x != -1.
Proof.
  apply/eqP. intros Hx.
  have Hx0 : x != 0. { apply/eqP. intros E. move: Hx. rewrite E mul0r. move/eqP. by rewrite eq_sym oppr_eq0 oner_eq0. }
  set j := Z.to_nat (p / 4).
  have Hj : pn = (4 * j + 3)%N.
  { have Hq : (0 <= p / 4)%Z by apply Z.div_pos; unfold p; lia.
    rewrite -plusE -multE. apply Nat2Z.inj. rewrite pn_eq Nat2Z.inj_add Nat2Z.inj_mul (Z2Nat.id _ Hq).
    vm_compute. reflexivity. }
  have E : (pn - 1 = 2 * (2 * j + 1))%N by rewrite Hj; rewrite -!plusE -!multE -minusE; lia.
  have := fermatF Hx0. rewrite E exprM expr2 Hx -signr_odd oddD oddM /= expr1 => H1.
  have H2 : (2%:R : F) = 0 by rewrite -[2%N]/(1 + 1)%N natrD mulr1n -{1}H1 addNr.
  move/(congr1 (fun y : F => nat_of_ord y)): H2. rewrite (val_Fp_nat pn_prime) modn_small //. exact: pn_gt2.
Qed.

(** ** F_p2 = F_p[u]/(u^2 + 1) *)
Definition h2 : {poly F} := 'X^2 + (1 : F)%:P.

Lemma h2_mi : monic_irreducible_poly h2.
Proof.
  split; [|exact: monicXnaddC].
  apply cubic_irreducible; first by rewrite size_XnaddC.
  move=> x. rewrite /root !hornerE addr_eq0 expr2. exact: neg1_not_square.
Qed.

Definition F2 := {poly %/ h2 with h2_mi}.

Lemma card_F2 : #|F2| = (pn ^ 2)%N.
Proof. by rewrite card_qfpoly (card_Fp pn_prime) size_XnaddC. Qed.

(** ** Helpers *)
Lemma mul2_id (R : comNzRingType) (a b c d x : R) :
  (a + b * x) * (c + d * x) = (a * c - b * d) + (a * d + b * c) * x + b * d * (x * x + 1).
Proof.
  rewrite mulrDl !mulrDr !mulrDl mulr1 [a * (d * x)]mulrA [b * x * c]mulrAC [b * x * (d * x)]mulrACA.
  rewrite [b * d * (x * x) + b * d]addrC [RHS]addrA [_ + b * d]addrAC subrK. by rewrite !addrA.
Qed.

Lemma mk_monic_id (R : nzRingType) (h : {poly R}) : (1 < size h)%N -> h \is monic -> mk_monic h = h.
Proof. by rewrite /mk_monic => -> ->. Qed.

Lemma in_qpoly_mod (R : comNzRingType) (h q r : {poly R}) :
  (1 < size h)%N -> h \is monic -> in_qpoly h (q + r * h) = in_qpoly h q.
Proof.
  move=> Hs Hm. rewrite in_qpolyD. suff -> : in_qpoly h (r * h) = 0 by rewrite addr0.
  apply/val_eqP => /=. by rewrite mk_monic_id // Pdiv.RingMonic.rmodp_mull.
Qed.

Lemma fermat_fin (K : finFieldType) (x : K) : x != 0 -> x ^+ (#|K|).-1 = 1.
Proof.
  move=> Hx. have H0 : (0 < #|K|)%N by apply/card_gt0P; exists x.
  have := expf_card x. rewrite -{1}(prednK H0) exprS => H. apply: (mulfI Hx). by rewrite H mulr1.
Qed.

Lemma phiB a b : phi (a - b) = phi a - phi b.
Proof. by rewrite -Z.add_opp_r phiD phiN. Qed.

(** ** The model of F_p2 on Z pairs ([Pairing/Relations.v]'s [f2mul]) *)
Definition psi2 (x : Z * Z) : F2 := in_qpoly h2 ((phi x.1)%:P + (phi x.2)%:P * 'X).

Lemma size_h2 : size h2 = 3. Proof. by rewrite size_XnaddC. Qed.

Lemma psi2_mul x y : psi2 (f2mul x y) = psi2 x * psi2 y.
Proof.
  rewrite /psi2 /f2mul /= !phi_mod phiB phiD !phiM -in_qpolyM mul2_id.
  have -> : 'X * 'X + 1 = h2 by rewrite /h2 expr2 polyC1.
  rewrite in_qpoly_mod ?size_h2 ?monicXnaddC //. by rewrite polyCB polyCD !polyCM.
Qed.

Fixpoint f2powp (x : fp2) (e : positive) : fp2 :=
  match e with
  | xH => x
  | xO e' => let y := f2powp x e' in f2mul y y
  | xI e' => let y := f2powp x e' in f2mul x (f2mul y y)
  end.

Lemma psi2_pow x e : psi2 (f2powp x e) = psi2 x ^+ Pos.to_nat e.
Proof.
  elim: e => [e IH|e IH|] /=; rewrite ?psi2_mul ?IH.
  - by rewrite Pos2Nat.inj_xI exprS -exprD addnn -mul2n multE.
  - by rewrite Pos2Nat.inj_xO -exprD addnn -mul2n multE.
  - by rewrite expr1.
Qed.

Definition reduced2 (x : Z * Z) : Prop := (0 <= x.1 < p)%Z /\ (0 <= x.2 < p)%Z.

Lemma psi2_val x : psi2 x = (phi x.1)%:P + (phi x.2)%:P * 'X :> {poly F}.
Proof.
  have Hm : mk_monic h2 = h2 by rewrite mk_monic_id ?size_h2 ?monicXnaddC.
  rewrite /psi2 in_qpoly_small // Hm size_h2.
  apply: (leq_ltn_trans (size_polyD _ _)). rewrite gtn_max (leq_ltn_trans (size_polyC_leq1 _)) //=.
  by rewrite mul_polyC (leq_ltn_trans (size_scale_leq _ _)) // size_polyX.
Qed.

Lemma psi2_inj x y : reduced2 x -> reduced2 y -> psi2 x = psi2 y -> x = y.
Proof.
  case: x => [a b]; case: y => [c d] [Ha Hb] [Hc Hd] H.
  have Hv := congr1 (fun z : F2 => (z : {poly F})) H. rewrite !psi2_val /= in Hv.
  have H0 := congr1 (fun q : {poly F} => q`_0) Hv. have H1 := congr1 (fun q : {poly F} => q`_1) Hv.
  rewrite /= !coefD !coefCM !coefC !coefX /= ?mulr0n ?mulr1n ?mulr0 ?mulr1 ?addr0 ?add0r in H0.
  rewrite /= !coefD !coefCM !coefC !coefX /= ?mulr0n ?mulr1n ?mulr0 ?mulr1 ?addr0 ?add0r in H1.
  by move: (phi_inj Ha Hc H0) (phi_inj Hb Hd H1) => /= -> ->.
Qed.

Lemma psi2_one : psi2 (1, 0)%Z = 1.
Proof. by rewrite /psi2 /= phi1 phi0 mul0r addr0 polyC1 in_qpoly1. Qed.

Lemma psi2_zero : psi2 (0, 0)%Z = 0.
Proof. by rewrite /psi2 /= phi0 mul0r addr0 in_qpoly0. Qed.

(** xi = 9 + u, not a cube in F_p2: xi^((p^2 - 1)/3) is not 1, by computation in the model. *)
Definition XI : fp2 := (9, 1)%Z.
Definition xi2 : F2 := psi2 XI.

Definition E3 : positive := Eval vm_compute in Z.to_pos ((p ^ 2 - 1) / 3).
Definition R3 : fp2 := Eval vm_compute in f2powp XI E3.
Lemma R3_eq : f2powp XI E3 = R3. Proof. vm_compute. reflexivity. Qed.

(* Pos.to_nat of a big positive is a unary nat: never simplify a goal that holds one. *)
Lemma pos_nat_neq0 e : (Pos.to_nat e == 0)%N = false.
Proof. apply/eqP. pose proof (Pos2Nat.is_pos e). lia. Qed.

Lemma pn2_eq : Z.of_nat (pn ^ 2)%N = (p ^ 2)%Z.
Proof. by rewrite !expnS expn0 muln1 -multE Nat2Z.inj_mul pn_eq Z.pow_2_r. Qed.

Lemma card_F2_E3 : (#|F2|).-1 = (3 * Pos.to_nat E3)%N.
Proof.
  rewrite card_F2 -subn1 -minusE -multE. apply Nat2Z.inj.
  have Hp2 : (1 <= pn ^ 2)%coq_nat by apply Nat2Z.inj_le; rewrite pn2_eq; unfold p; lia.
  rewrite Nat2Z.inj_sub // pn2_eq Nat2Z.inj_mul positive_nat_Z. vm_compute. reflexivity.
Qed.

Lemma xi2_not_cube (c : F2) : c ^+ 3 != xi2.
Proof.
  apply/eqP => Hc. have Hp := psi2_pow XI E3. rewrite R3_eq -/xi2 -Hc -exprM -card_F2_E3 in Hp.
  have HR : reduced2 R3 by rewrite /reduced2 /R3 /=; unfold p; lia.
  have HR1 : reduced2 (1, 0)%Z by rewrite /reduced2 /=; unfold p; lia.
  have HR0 : reduced2 (0, 0)%Z by rewrite /reduced2 /=; unfold p; lia.
  case: (eqVneq c 0) => [E|Hc0].
  - rewrite E expr0n card_F2_E3 muln_eq0 pos_nat_neq0 orbF in Hp.
    have E30 : (3 == 0)%N = false by []. rewrite E30 mulr0n -psi2_zero in Hp. by move: (psi2_inj HR HR0 Hp).
  - rewrite fermat_fin // -psi2_one in Hp. by move: (psi2_inj HR HR1 Hp).
Qed.

(** ** F_p6 = F_p2[v]/(v^3 - xi) *)
Definition h6 : {poly F2} := 'X^3 - xi2%:P.

Lemma size_h6 : size h6 = 4. Proof. by rewrite size_XnsubC. Qed.

Lemma h6_mi : monic_irreducible_poly h6.
Proof.
  split; [|exact: monicXnsubC].
  apply cubic_irreducible; first by rewrite size_h6.
  move=> c. rewrite /root !hornerE subr_eq0. exact: xi2_not_cube.
Qed.

Definition F6 := {poly %/ h6 with h6_mi}.

Lemma card_F6 : #|F6| = (#|F2| ^ 3)%N.
Proof. by rewrite card_qfpoly size_h6. Qed.

(** ** v = X is not a square in F_p6: v^((p^6 - 1)/2) = xi^((p^6 - 1)/6), by computation in the model. *)
Lemma in_qpolyX (R : comNzRingType) (h q : {poly R}) n : in_qpoly h (q ^+ n) = in_qpoly h q ^+ n.
Proof.
  elim: n => [|n IH]; first by rewrite !expr0 in_qpoly1.
  by rewrite !exprS in_qpolyM IH.
Qed.

Definition v6 : F6 := in_qpoly h6 'X.

Lemma v6_cube : v6 ^+ 3 = in_qpoly h6 (xi2%:P).
Proof.
  rewrite /v6 -in_qpolyX. have -> : ('X ^+ 3 : {poly F2}) = xi2%:P + 1 * h6 by rewrite mul1r /h6 addrC subrK.
  by rewrite in_qpoly_mod ?size_h6 ?monicXnsubC.
Qed.

Definition E6 : positive := Eval vm_compute in Z.to_pos ((p ^ 6 - 1) / 6).
Definition R6 : fp2 := Eval vm_compute in f2powp XI E6.
Lemma R6_eq : f2powp XI E6 = R6. Proof. vm_compute. reflexivity. Qed.

Lemma card_F6_E6 : (#|F6|).-1 = (2 * (3 * Pos.to_nat E6))%N.
Proof.
  rewrite card_F6 card_F2 -subn1 -minusE -!multE. apply Nat2Z.inj.
  have Hp6 : Z.of_nat ((pn ^ 2) ^ 3)%N = (p ^ 6)%Z.
  { rewrite !expnS !expn0 !muln1 -!multE !Nat2Z.inj_mul pn_eq. ring. }
  have H1 : (1 <= (pn ^ 2) ^ 3)%coq_nat by apply Nat2Z.inj_le; rewrite Hp6; unfold p; lia.
  rewrite (Nat2Z.inj_sub _ _ H1) Hp6 Nat2Z.inj_mul Nat2Z.inj_mul positive_nat_Z. vm_compute. reflexivity.
Qed.

Lemma v6_not_square (c : F6) : c * c != v6.
Proof.
  apply/eqP => Hc.
  have Hv : (v6 : {poly F2}) = 'X by apply: qpolyXE; rewrite ?size_h6 ?monicXnsubC.
  have Hc0 : c != 0.
  { apply/eqP => E. have : (v6 : {poly F2}) = 0 by rewrite -Hc E mul0r.
    rewrite Hv => /eqP. by rewrite polyX_eq0. }
  have Hf := fermat_fin Hc0. rewrite card_F6_E6 in Hf.
  have Hk := psi2_pow XI E6. rewrite R6_eq -/xi2 in Hk.
  move: (Pos.to_nat E6) Hf Hk => k Hf Hk.
  rewrite exprM expr2 Hc exprM v6_cube -in_qpolyX -polyC_exp -Hk in Hf.
  have Hs : forall a : F2, (size (a%:P) < size (mk_monic h6))%N.
  { move=> a. rewrite mk_monic_id ?size_h6 ?monicXnsubC //. exact: leq_ltn_trans (size_polyC_leq1 a) _. }
  have H1 : in_qpoly h6 (psi2 R6)%:P = in_qpoly h6 (1 : F2)%:P by rewrite Hf polyC1 in_qpoly1.
  move/(congr1 (fun z : F6 => (z : {poly F2}))): H1. rewrite !in_qpoly_small ?Hs // => /polyC_inj.
  have HR6 : reduced2 R6 by rewrite /reduced2 /R6 /=; unfold p; lia.
  have HR1 : reduced2 (1, 0)%Z by rewrite /reduced2 /=; unfold p; lia.
  rewrite -psi2_one => H. by move: (psi2_inj HR6 HR1 H).
Qed.

(** ** F_p12 = F_p6[w]/(w^2 - v) *)
Definition h12 : {poly F6} := 'X^2 - v6%:P.

Lemma size_h12 : size h12 = 3. Proof. by rewrite size_XnsubC. Qed.

Lemma h12_mi : monic_irreducible_poly h12.
Proof.
  split; [|exact: monicXnsubC].
  apply cubic_irreducible; first by rewrite size_h12.
  move=> c. rewrite /root !hornerE subr_eq0 expr2. exact: v6_not_square.
Qed.

Definition F12 := {poly %/ h12 with h12_mi}.

Lemma card_F12 : #|F12| = (#|F6| ^ 2)%N.
Proof. by rewrite card_qfpoly size_h12. Qed.
