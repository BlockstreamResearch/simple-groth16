(** * The Frobenius: pi on F_p12, t_n ([FROB_W]), and psi on E' (M6a)

    pi = [pFrobenius_aut], x |-> x^p, a ring morphism of F_p12 ([iter_Fr]: pi^n(a) = a^(p^n)) that fixes F_p
    ([Fr_E]); on F_p2 it is the conjugation ([psi2_conj], as p = 3 mod 4: u^p = -u).  As p = 1 mod 6,
    pi(w) = w gamma with gamma = xi^((p-1)/6) ([Fr_w], by [Fields.psi2_pow]), so pi^n(w) = w [GW n]
    ([iter_Fr_w]), and by computation on Z pairs pi^n(w) = t_n, [Relations.frob_w]'s sum of [FROB_W n], for
    n = 1, 2, 3 ([frob_w1], [frob_w2], [frob_w3]), pi^6(w) = -w ([frob_w6]).  For a = r(w) ([to_flat]),
    pi^n(a) = r(pi^n(w)) ([iter_Fr_hm]), so pi^n(a) = r(t_n) ([frob_tw]).
    psi ([psi], = [Relations.g2_frobenius] on field values, [psi_g2]): (x, y) |-> (x^p FROB1_2, y^p FROB1_3).
    FROB1_2 = gamma^2, FROB1_3 = gamma^3 (by computation), so untwist . psi = pi . untwist ([untwist_psi]):
    psi keeps E' ([psi_on]) and the affine formulas ([psi_add], [psi_dbl]).  psi^2 (x, y) = (omega x, -y)
    with omega = N(FROB1_2) = [Main/Final.v]'s [OMEGA] ([psi_psi]), N(FROB1_3) = -1; psi^3 (x, y) =
    (x^p FROB3_2, y^p FROB3_3) ([psi3]).
    Traps: [pn] occurs in the types ('F_pn), so it is rewritten only in an exponent ([expr_pn6], [expr_pn4]);
    [rmorph*] leave [FrM]'s coercion, which lemmas on the plain [Fr] do not match ([Fr_mul], [Fr_exp]
    restate them); [case] on a pair equality of F_p12 terms, [congr (_, _)], and [//] on [_ != 0] each try
    to compute in F_p12 / F_p2 (use [congr1 fst], [f_equal2 pair], [expf_neq0] directly). *)

From Stdlib Require Import ZArith Lia.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq ssralg poly qpoly qfpoly zmodp fintype finfield.
From Groth16 Require Import Arith.Constants Pairing.Relations Math.Fields Math.Flat Math.Curves.
From Groth16 Require Cert.Zp Main.Final.
Set Implicit Arguments. Unset Strict Implicit. Unset Printing Implicit Defensive.
Import GRing.Theory PNI.
Local Open Scope ring_scope.
Local Notation F := 'F_pn.
Local Notation C2 := (qpolyC h2).
Local Notation hm := (horner_morph E_comm).

(** ** p = 6k + 1 = 4k' + 3, and gamma = xi^((p-1)/6) on Z pairs *)
Definition E6p : positive := Eval vm_compute in Z.to_pos ((p - 1) / 6).
Definition GAMMA : fp2 := Eval vm_compute in f2powp XI E6p.
Lemma GAMMA_eq : f2powp XI E6p = GAMMA. Proof. vm_compute. reflexivity. Qed.

(** gamma, gamma conj(gamma), ...: [GW n] is pi^n(w) / w. *)
Fixpoint GW (n : nat) : fp2 := match n with O => (1, 0)%Z | S n' => f2mul GAMMA (f2conj (GW n')) end.

Lemma pn_6 : pn = (6 * Pos.to_nat E6p + 1)%N.
Proof. rewrite -plusE -multE. apply Nat2Z.inj. rewrite Nat2Z.inj_add Nat2Z.inj_mul positive_nat_Z pn_eq. vm_compute. reflexivity. Qed.

Lemma pn_4 : pn = (4 * Z.to_nat ((p - 3) / 4) + 3)%N.
Proof.
  have H : (0 <= (p - 3) / 4)%Z by vm_compute; discriminate.
  rewrite -plusE -multE. apply Nat2Z.inj. rewrite Nat2Z.inj_add Nat2Z.inj_mul (Z2Nat.id _ H) pn_eq. vm_compute. reflexivity.
Qed.

(* [pn] is in the types ('F_pn): rewrite it only in an exponent, through these. *)
Lemma expr_pn6 (R : nzRingType) (x : R) : x ^+ pn = x ^+ (6 * Pos.to_nat E6p + 1).
Proof. by rewrite {1}pn_6. Qed.
Lemma expr_pn4 (R : nzRingType) (x : R) : x ^+ pn = x ^+ (4 * Z.to_nat ((p - 3) / 4) + 3).
Proof. by rewrite {1}pn_4. Qed.

(** ** The Frobenius x |-> x^p of F_p12 and of F_p2 *)
Lemma pchar_F12 : pn \in [pchar F12].
Proof. exact: (rmorph_pchar (E : {rmorphism F -> F12}) (pchar_Fp pn_prime)). Qed.
Lemma pchar_F2 : pn \in [pchar F2].
Proof. exact: (rmorph_pchar (C2 : {rmorphism F -> {poly %/ h2}}) (pchar_Fp pn_prime)). Qed.
Local Notation Fr := (pFrobenius_aut pchar_F12).
Local Notation FrM := (pFrobenius_aut pchar_F12 : {rmorphism F12 -> F12}).
Local Notation Fr2M := (pFrobenius_aut pchar_F2 : {rmorphism F2 -> F2}).

(* [rmorph*] leave [FrM]'s coercion, which plain-[Fr] lemmas do not match: these stay plain. *)
Lemma Fr_mul a b : Fr (a * b) = Fr a * Fr b. Proof. exact: (rmorphM FrM). Qed.

Lemma expF (c : F) : c ^+ pn = c.
Proof. by rewrite -[in RHS](expf_card c) (card_Fp pn_prime). Qed.

Lemma Fr_E (c : F) : Fr (E c) = E c.
Proof. by rewrite pFrobenius_autE -rmorphXn expF. Qed.

Lemma iter_Fr n a : iter n Fr a = a ^+ (pn ^ n).
Proof. elim: n => [|n IH]; first by rewrite expn0 expr1. by rewrite iterS IH pFrobenius_autE -exprM expnSr. Qed.

Lemma psi2_C x : psi2 x = C2 (phi x.1) + C2 (phi x.2) * u2.
Proof. by rewrite /psi2 in_qpolyD in_qpolyM (in_qpolyC h2 (phi x.1)) (in_qpolyC h2 (phi x.2)). Qed.

Lemma u2_pn : u2 ^+ pn = - u2.
Proof.
  have H : (u2 ^+ 2 : F2) = -1 := u2_sq.
  have H4 : u2 ^+ 4 = 1 by rewrite -[4%N]/(2 * 2)%N exprM H expr2 mulN1r opprK.
  by rewrite expr_pn4 exprD exprM H4 expr1n mul1r (exprS u2 2) H mulrN1.
Qed.

Lemma C2_pn c : (C2 c : F2) ^+ pn = C2 c.
Proof. by rewrite -rmorphXn expF. Qed.

(** On F_p2 the Frobenius is the conjugation ([Relations.f2conj]). *)
Lemma psi2_conj x : psi2 (f2conj x) = psi2 x ^+ pn.
Proof.
  have -> : psi2 x ^+ pn = Fr2M (psi2 x) by [].
  have FE : forall a : F2, Fr2M a = a ^+ pn by [].
  rewrite !psi2_C rmorphD rmorphM !FE !C2_pn u2_pn.
  rewrite /f2conj; cbn [fst snd]. by rewrite phi_mod phiN rmorphN mulNr mulrN.
Qed.

Lemma psi2_neg x : psi2 (f2neg x) = - psi2 x.
Proof. rewrite !psi2_C /f2neg; cbn [fst snd]. by rewrite !phi_mod phiN phiN !rmorphN mulNr opprD. Qed.

Lemma psi2_m1 : psi2 (-1, 0)%Z = -1.
Proof. by rewrite psi2_C; cbn [fst snd]; rewrite (phiN 1) phi1 phi0 rmorphN rmorph1 rmorph0 mul0r addr0. Qed.

(** ** pi(w) = w gamma, pi^n(w) = t_n ([FROB_W]), pi^6(w) = -w, and pi^n(a) = a(t_n) *)
Definition gam : F2 := psi2 GAMMA.

Lemma emb_psi2 x : emb (psi2 x) = E (phi x.1) + E (phi x.2) * U.
Proof. by rewrite psi2_C /emb !rmorphD !rmorphM. Qed.

Lemma Fr_emb a : Fr (emb a) = emb (a ^+ pn).
Proof. by rewrite pFrobenius_autE rmorphXn. Qed.

Lemma Fr_w : Fr w12 = w12 * emb gam.
Proof.
  rewrite pFrobenius_autE expr_pn6 addn1 exprSr exprM w6_xi -rmorphXn /gam -GAMMA_eq psi2_pow. exact: mulrC.
Qed.

Lemma iter_Fr_w n : iter n Fr w12 = w12 * emb (psi2 (GW n)).
Proof.
  elim: n => [|n IH]; first by rewrite psi2_one rmorph1 mulr1.
  rewrite iterS IH Fr_mul Fr_w Fr_emb -psi2_conj -mulrA -[emb gam * _]rmorphM.
  change (GW n.+1) with (f2mul GAMMA (f2conj (GW n))). rewrite [in RHS]psi2_mul -/gam. reflexivity.
Qed.

(** t_n, as [Relations.frob_w] adds up [FROB_W n]. *)
Definition tw (n : nat) : F12 :=
  List.fold_left (fun acc kg => acc + E (phi kg.2) * w12 ^+ kg.1) (FROB_W n) 0.

Lemma emb_pair a b : emb (psi2 ((a + 9 * b)%Z, b)) = E (phi a) + E (phi b) * w12 ^+ 6.
Proof.
  rewrite emb_psi2; cbn [fst snd].
  rewrite phiD phiM (@phi_nat 9%Z ltac:(lia)) rmorphD rmorphM rmorph_nat w12_6 mulrDr -addrA.
  congr (_ + (_ + _)). exact: mulrC.
Qed.

Lemma tw_two a b : List.fold_left (fun acc kg => acc + E (phi kg.2) * w12 ^+ kg.1) [:: (1%nat, a); (7%nat, b)] 0 =
  w12 * emb (psi2 ((a + 9 * b)%Z, b)).
Proof.
  cbn [List.fold_left fst snd]. rewrite add0r expr1 emb_pair mulrDr [w12 * E _]mulrC.
  by rewrite [w12 * (_ * _)]mulrCA -exprS.
Qed.

Lemma tw_one a : List.fold_left (fun acc kg => acc + E (phi kg.2) * w12 ^+ kg.1) [:: (1%nat, a)] 0 =
  w12 * emb (psi2 (a, 0%Z)).
Proof.
  cbn [List.fold_left fst snd]. rewrite emb_psi2; cbn [fst snd].
  by rewrite phi0 !rmorph0 mul0r addr0 add0r expr1 mulrC.
Qed.

Lemma frob_w_two n a b : FROB_W n = [:: (1%nat, a); (7%nat, b)] ->
  Cert.Zp.eqp (GW n).1 (a + 9 * b) -> Cert.Zp.eqp (GW n).2 b -> iter n Fr w12 = tw n.
Proof. move=> Hw H1 H2. rewrite iter_Fr_w /tw Hw tw_two. congr (_ * emb _). apply/psi2_eqp. by split. Qed.

Theorem frob_w1 : iter 1 Fr w12 = tw 1.
Proof. apply: (@frob_w_two 1 _ _ erefl); vm_compute; reflexivity. Qed.

Theorem frob_w2 : iter 2 Fr w12 = tw 2.
Proof.
  rewrite iter_Fr_w /tw; cbn [FROB_W]. rewrite tw_one.
  (* [GW 2] computes to [FROB_W 2]'s (t, 0). *)
  congr (_ * emb _).
Qed.

Theorem frob_w3 : iter 3 Fr w12 = tw 3.
Proof. apply: (@frob_w_two 3 _ _ erefl); vm_compute; reflexivity. Qed.

Theorem frob_w6 : iter 6 Fr w12 = - w12.
Proof.
  have H : psi2 (GW 6) = psi2 (-1, 0)%Z by apply/psi2_eqp; split; vm_compute; reflexivity.
  by rewrite iter_Fr_w H psi2_m1 rmorphN1 mulrN1.
Qed.

(** pi^n(a), for a = r(w) ([to_flat]), is r(pi^n(w)): with the above, a(t_n). *)
Theorem iter_Fr_hm n r : iter n Fr (hm r) = (map_poly E r).[iter n Fr w12].
Proof.
  elim: n => [|n IH]; first by [].
  rewrite !iterS IH. have -> : Fr (map_poly E r).[iter n Fr w12] = FrM (map_poly E r).[iter n Fr w12] by [].
  rewrite -horner_map -map_poly_comp. congr (_.[_]). apply: eq_map_poly => c /=. exact: Fr_E.
Qed.

Theorem frob_tw n r : (0 < n < 4)%N -> iter n Fr (hm r) = (map_poly E r).[tw n].
Proof.
  move=> H. rewrite iter_Fr_hm. congr (_.[_]).
  case: n H => [|[|[|[|n]]]] //= _; [exact: frob_w1 | exact: frob_w2 | exact: frob_w3].
Qed.

(** ** psi on E'(F_p2) ([Relations.g2_frobenius]): untwist . psi = pi . untwist *)
Definition fr2 : F2 := psi2 FROB1_2.
Definition fr3 : F2 := psi2 FROB1_3.
Definition psi (P : F2 * F2) : F2 * F2 := (P.1 ^+ pn * fr2, P.2 ^+ pn * fr3).

Lemma psi_g2 q : (psi2 (g2_frobenius q).1, psi2 (g2_frobenius q).2) = psi (psi2 q.1, psi2 q.2).
Proof. rewrite /g2_frobenius /psi; cbn [fst snd]. by rewrite psi2_mul psi2_mul !psi2_conj. Qed.

Lemma fr2_gam : fr2 = gam ^+ 2.
Proof. have H : f2mul GAMMA GAMMA = FROB1_2 by vm_compute; reflexivity. by rewrite /fr2 -H psi2_mul expr2. Qed.

Lemma fr3_gam : fr3 = gam ^+ 3.
Proof.
  have H : f2mul (f2mul GAMMA GAMMA) GAMMA = FROB1_3 by vm_compute; reflexivity.
  by rewrite /fr3 -H psi2_mul psi2_mul -expr2 -exprSr.
Qed.

Lemma Fr_exp a k : Fr (a ^+ k) = Fr a ^+ k. Proof. exact: (rmorphXn FrM). Qed.
Lemma emb_mul a b : emb (a * b) = emb a * emb b. Proof. exact: (rmorphM (emb : {rmorphism F2 -> F12})). Qed.
Lemma emb_exp a k : emb (a ^+ k) = emb a ^+ k. Proof. exact: (rmorphXn (emb : {rmorphism F2 -> F12})). Qed.

Lemma Fr_scale a k : emb (a ^+ pn * gam ^+ k) * w12 ^+ k = Fr (emb a * w12 ^+ k).
Proof.
  rewrite Fr_mul Fr_emb Fr_exp Fr_w exprMn emb_mul !emb_exp.
  by rewrite -mulrA [w12 ^+ k * _]mulrC.
Qed.

Lemma untwist_psi P : untwist (psi P) = fmap2 FrM (untwist P).
Proof.
  rewrite /untwist /psi /scale /fmap2; cbn [fst snd]. congr (_, _).
  - rewrite fr2_gam. exact: Fr_scale.
  - rewrite fr3_gam. exact: Fr_scale.
Qed.

Lemma untwist_inj : injective untwist.
Proof.
  (* not [case]: injection would normalise the F_p12 terms *)
  move=> [x1 y1] [x2 y2] H. have H1 := congr1 fst H. have H2 := congr1 snd H.
  rewrite /untwist /scale /fmap2 in H1 H2. cbn [fst snd] in H1. cbn [fst snd] in H2.
  have Hw2 : w12 ^+ 2 != 0 by apply: expf_neq0; exact: w12_neq0.
  have Hw3 : w12 ^+ 3 != 0 by apply: expf_neq0; exact: w12_neq0.
  move/(mulIf Hw2)/fmorph_inj: H1 => ->. by move/(mulIf Hw3)/fmorph_inj: H2 => ->.
Qed.

Lemma on_curve_fmap (K L : fieldType) (f : {rmorphism K -> L}) b P : on_curve b P -> on_curve (f b) (fmap2 f P).
Proof. rewrite /on_curve /fmap2; cbn [fst snd] => H. by rewrite -rmorphXn H rmorphD rmorphXn. Qed.

Lemma untwist_on_inv P : on_curve (3%:R : F12) (untwist P) -> on_curve b2 P.
Proof.
  rewrite /on_curve /untwist /scale /fmap2; cbn [fst snd] => H.
  have H2 : (w12 ^+ 3) ^+ 2 = emb xi2 by rewrite -exprM w6_xi.
  have H3 : (w12 ^+ 2) ^+ 3 = emb xi2 by rewrite -exprM w6_xi.
  rewrite [(emb _ * _) ^+ 2]exprMn [(emb _ * _) ^+ 3]exprMn H2 H3 in H.
  have E' : (emb : {rmorphism F2 -> F12}) (P.2 ^+ 2 * xi2) = (emb : {rmorphism F2 -> F12}) (P.1 ^+ 3 * xi2 + 3%:R).
  { rewrite rmorphM rmorphXn rmorphD rmorphM rmorphXn rmorph_nat. exact: H. }
  move/fmorph_inj: E' => H'. apply: (mulIf xi2_neq0). by rewrite H' mulrDl b2_xi.
Qed.

Theorem psi_on P : on_curve b2 P -> on_curve b2 (psi P).
Proof.
  move=> H. apply: untwist_on_inv. rewrite untwist_psi.
  have := on_curve_fmap FrM (untwist_on H). by rewrite rmorph_nat.
Qed.

Theorem psi_add P Q : psi (aff_add P Q) = aff_add (psi P) (psi Q).
Proof. apply: untwist_inj. by rewrite untwist_psi untwist_add fmap2_add [in RHS]untwist_add !untwist_psi. Qed.

Theorem psi_dbl P : psi (aff_dbl P) = aff_dbl (psi P).
Proof. apply: untwist_inj. by rewrite untwist_psi untwist_dbl fmap2_dbl [in RHS]untwist_dbl untwist_psi. Qed.

(** ** psi^2 (x, y) = (omega x, -y), omega = N(FROB1_2) = [Main/Final.v]'s [OMEGA]; psi^3 by FROB3 *)
Definition om2 : F2 := psi2 (Main.Final.OMEGA, 0)%Z.

Lemma exp_pn2 (x : F2) : x ^+ pn ^+ pn = x.
Proof. by rewrite -exprM -[in RHS](expf_card x) card_F2 expnS expn1. Qed.

Lemma conj_fr2 : fr2 ^+ pn * fr2 = om2.
Proof.
  have E : f2mul (f2conj FROB1_2) FROB1_2 = (Main.Final.OMEGA, 0)%Z by vm_compute; reflexivity.
  have H : psi2 (f2mul (f2conj FROB1_2) FROB1_2) = om2 := congr1 psi2 E.
  rewrite psi2_mul psi2_conj in H. exact: H.
Qed.

Lemma conj_fr3 : fr3 ^+ pn * fr3 = -1.
Proof.
  have H : psi2 (f2mul (f2conj FROB1_3) FROB1_3) = -1.
  { rewrite -psi2_m1. apply/psi2_eqp. split; vm_compute; reflexivity. }
  rewrite psi2_mul psi2_conj in H. exact: H.
Qed.

Theorem psi_psi P : psi (psi P) = (P.1 * om2, - P.2).
Proof.
  rewrite /psi; cbn [fst snd]. apply: (f_equal2 pair).
  - by rewrite exprMn exp_pn2 -mulrA conj_fr2.
  - by rewrite exprMn exp_pn2 -mulrA conj_fr3 mulrN1.
Qed.

Lemma om2_pn : om2 ^+ pn = om2.
Proof. by rewrite /om2 -psi2_conj. Qed.

Lemma psi2_frob3_2 : psi2 FROB3_2 = om2 * fr2.
Proof. have H : FROB3_2 = f2mul (Main.Final.OMEGA, 0)%Z FROB1_2 by vm_compute; reflexivity. by rewrite H psi2_mul. Qed.

Lemma psi2_frob3_3 : psi2 FROB3_3 = - fr3.
Proof. have H : f2neg FROB3_3 = FROB1_3 by vm_compute; reflexivity. by rewrite /fr3 -H psi2_neg opprK. Qed.

Theorem psi3 P : psi (psi (psi P)) = (P.1 ^+ pn * psi2 FROB3_2, P.2 ^+ pn * psi2 FROB3_3).
Proof.
  rewrite [psi (psi P)]psi_psi /psi; cbn [fst snd]. apply: (f_equal2 pair).
  - by rewrite exprMn om2_pn psi2_frob3_2 mulrA.
  - have Hn : (- P.2) ^+ pn = - P.2 ^+ pn := rmorphN Fr2M P.2.
    by rewrite Hn psi2_frob3_3 mulNr mulrN.
Qed.
