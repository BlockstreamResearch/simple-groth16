From HB Require Import structures.
From Stdlib Require Import ZArith Lia Zpow_facts.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq choice fintype finset div prime ssralg.
From mathcomp Require Import poly qpoly qfpoly zmodp finalg fingroup cyclic ring_tactic field_tactic.
From BN254 Require Import Arith.Constants Pairing.Relations Math.Fields Math.Curves Math.Frobenius.
From Common Require Import Math.GroupLaw.
From BN254 Require Import Math.BN254.
From Common Require Import Math.PointGroup.
From BN254 Require Import Math.GroupData.
From Common Require Export Math.GroupModel.
Set Implicit Arguments. Unset Strict Implicit. Unset Printing Implicit Defensive.
Import GRing.Theory PNI.
Local Open Scope ring_scope.
Local Notation F := 'F_pn.

(** ** F_p: Z, reduced mod p ([red] is [mod p], cheap when a sum or difference is reduced already) *)
Definition red (x : Z) : Z :=
  if (0 <=? x)%Z then (if (x <? p)%Z then x else if (x <? p + p)%Z then (x - p)%Z else (x mod p)%Z)
  else if (- p <=? x)%Z then (x + p)%Z else (x mod p)%Z.

Lemma red_mod x : red x = (x mod p)%Z.
Proof.
  have Hp : (0 < p)%Z by unfold p; lia.
  rewrite /red. case: (Z.leb_spec 0 x) => H0.
  - case: (Z.ltb_spec x p) => H1; first by rewrite Z.mod_small; lia.
    case: (Z.ltb_spec x (p + p)) => H2 //. apply: (Z.mod_unique _ _ 1); lia.
  - case: (Z.leb_spec (- p) x) => H1 //. apply: (Z.mod_unique _ _ (-1)); lia.
Qed.

Lemma phi_red x : phi (red x) = phi x. Proof. by rewrite red_mod phi_mod. Qed.

Definition zops : ops Z := Ops (fun a b => red (a + b)) (fun a b => red (a - b)) (fun a b => (a * b) mod p)%Z
  (fun a => red (- a)) (fun a b => Z.eqb (red a) (red b)) 0%Z.

Lemma zops_eq a b : oeq zops a b = (phi a == phi b).
Proof.
  rewrite /= !red_mod. apply/idP/eqP => [/Z.eqb_eq E|E]; first by apply/phi_eqp. apply/Z.eqb_eq. exact/phi_eqp.
Qed.

Lemma mz_tbm k P ss R ss' : tbm zops k P ss = Some (R, ss') -> mo phi R = bmul k (mo phi P).
Proof.
  apply: mo_tbm => [a b|a b|a b|a|a b|] /=; rewrite ?phi_red ?phi_mod.
  - exact: phiD.
  - exact: phiB.
  - exact: phiM.
  - exact: phiN.
  - exact: zops_eq.
  - exact: phi0.
Qed.

Lemma nat_neq0 (n : Z) : (0 < n < p)%Z -> phi n != 0.
Proof.
  move=> Hn. apply/eqP => H. have := @phi_inj n 0%Z ltac:(lia) ltac:(unfold p; lia).
  rewrite phi0 H. move=> /(_ erefl). lia.
Qed.

Lemma two_F : (2%:R : F) != 0.
Proof. rewrite -(@phi_nat 2%Z ltac:(lia)). apply: nat_neq0. unfold p; lia. Qed.
Lemma three_F : (3%:R : F) != 0.
Proof. rewrite -(@phi_nat 3%Z ltac:(lia)). apply: nat_neq0. unfold p; lia. Qed.

(** ** E(F_p): the generator (1, 2) has order r, so #E(F_p) = r by Hasse. *)
Definition RP : positive := Eval vm_compute in Z.to_pos BN_R.
Lemma RP_eq : Zpos RP = BN_R. Proof. by vm_compute. Qed.
Definition G1z : option (Z * Z) := Some (1, 2)%Z.

(** The [vm_compute] checks are cast ([vm_cast_no_check]): the kernel runs each once, at [Qed]. *)
Lemma G1_cert : tbm zops RP G1z S1 = Some (None, [::]).
Proof. vm_cast_no_check (erefl (Some (None, [::]) : option (option (Z * Z) * list Z))). Qed.

(** ** F_p2: pairs of Z ([f2mul] for products) *)
Definition fops : ops fp2 := Ops (fun a b => (red (a.1 + b.1), red (a.2 + b.2)))%Z
  (fun a b => (red (a.1 - b.1), red (a.2 - b.2)))%Z f2mul (fun a => (red (- a.1), red (- a.2)))%Z
  (fun a b => Z.eqb (red a.1) (red b.1) && Z.eqb (red a.2) (red b.2)) (0, 0)%Z.

Lemma psi2_red a b : psi2 (red a, red b) = psi2 (a, b). Proof. by rewrite /psi2 /= !phi_red. Qed.
Lemma psi2_oppp b : psi2 (- b.1, - b.2)%Z = - psi2 b.
Proof. by rewrite -psi2_neg /f2neg /psi2 /= !phi_mod. Qed.
Lemma psi2_subp a b : psi2 (a.1 - b.1, a.2 - b.2)%Z = psi2 a - psi2 b.
Proof. by rewrite -psi2_oppp -psi2_addp. Qed.

Lemma fops_eq a b : oeq fops a b = (psi2 a == psi2 b).
Proof.
  rewrite /= !red_mod. apply/idP/eqP => [/andP [/Z.eqb_eq E1 /Z.eqb_eq E2]|/psi2_eqp [E1 E2]].
  - exact/psi2_eqp.
  - by apply/andP; split; apply/Z.eqb_eq.
Qed.

Lemma mf_tbm k P ss R ss' : tbm fops k P ss = Some (R, ss') -> mo psi2 R = bmul k (mo psi2 P).
Proof.
  apply: mo_tbm => [a b|a b|a b|a|a b|] /=; rewrite ?psi2_red.
  - exact: psi2_addp.
  - exact: psi2_subp.
  - exact: psi2_mul.
  - exact: psi2_oppp.
  - exact: fops_eq.
  - exact: psi2_zero.
Qed.

Definition eqpt (P Q : option g2pt) : bool :=
  match P, Q with
  | Some p, Some q => oeq fops p.1 q.1 && oeq fops p.2 q.2
  | None, None => true
  | _, _ => false
  end.
Definition eigen_ok (mu : positive) (T : g2pt) (ss : list fp2) : bool :=
  if tbm fops mu (Some T) ss is Some (R, [::]) then eqpt R (Some (g2_frobenius T)) else false.

Local Notation ok2 := (Some (None, [::]) : option (option g2pt * list fp2)).
Lemma T0_order : tbm fops L0 (Some T0) SL0 = Some (None, [::]). Proof. vm_cast_no_check (erefl ok2). Qed.
Lemma T1_order : tbm fops L1 (Some T1) SL1 = Some (None, [::]). Proof. vm_cast_no_check (erefl ok2). Qed.
Lemma T2_order : tbm fops L2 (Some T2) SL2 = Some (None, [::]). Proof. vm_cast_no_check (erefl ok2). Qed.
Lemma T3_order : tbm fops L3 (Some T3) SL3 = Some (None, [::]). Proof. vm_cast_no_check (erefl ok2). Qed.
Lemma T4_order : tbm fops L4 (Some T4) SL4 = Some (None, [::]). Proof. vm_cast_no_check (erefl ok2). Qed.
Lemma T0_eigen : eigen_ok MU0 T0 SM0. Proof. vm_cast_no_check (erefl true). Qed.
Lemma T1_eigen : eigen_ok MU1 T1 SM1. Proof. vm_cast_no_check (erefl true). Qed.
Lemma T2_eigen : eigen_ok MU2 T2 SM2. Proof. vm_cast_no_check (erefl true). Qed.
Lemma T3_eigen : eigen_ok MU3 T3 SM3. Proof. vm_cast_no_check (erefl true). Qed.
Lemma T4_eigen : eigen_ok MU4 T4 SM4. Proof. vm_cast_no_check (erefl true). Qed.
