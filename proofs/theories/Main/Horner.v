(** * The loop's Horner sums are [Relations.combine_rels]' sums
    The program adds each step's relations into two sums as it goes ([pstep]: se := se r^2 + slope, and at a
    committed step so := so r^2 + its value's relation).  [combine_rels] (over F_p at z) folds the same
    relations, sorted by [parities], into its even and odd sums.  [horner_loop]: after the loop, these are se
    and so in F_p; [combine_relations]: so [combine_rels] of [relations] is so r^2 + R_3 + r z ((se r^2 + R_1) r^2
    + R_2), R_1 .. R_3 the last three relations (the G2 check and the last one), as [final] computes it. *)
From Stdlib Require Import ZArith List Lia Setoid.
From Groth16 Require Import Arith.Constants Cert.Zp Pairing.Relations Pairing.Bridge Main.Loop Main.LoopInv.
Import ListNotations.
Open Scope Z_scope.

Lemma combine_app' {A B} (l1 l2 : list A) (m1 m2 : list B) :
  length l1 = length m1 -> combine (l1 ++ l2) (m1 ++ m2) = combine l1 m1 ++ combine l2 m2.
Proof.
  revert m1; induction l1 as [|x l1 IH]; intros [|y m1] H; cbn in *; try discriminate; [reflexivity|].
  rewrite IH by lia. reflexivity.
Qed.

(** Relations' fold of the loop: [pstep]'s first part. *)
Lemma pstep_fst z r v lines cm cp ks acc :
  fst (fold_left (pstep z r v lines cm cp) ks acc) = fold_left (step (num_ring z) v lines COMMIT cm cp) ks (fst acc).
Proof.
  revert acc; induction ks as [|[i kd] ks IH]; intros [[s rels] [se so]]; [reflexivity|].
  cbn [fold_left]. rewrite IH. reflexivity.
Qed.

(** A step appends its slope relation, and its committed value's if it commits. *)
Lemma step_rels z v lines cm cp s rels i kd :
  exists a b, snd (step (num_ring z) v lines COMMIT cm cp (s, rels) (i, kd))
              = rels ++ (if nth i COMMIT false then [a; b] else [a]).
Proof.
  unfold step. destruct kd; destruct (nth i COMMIT false); cbn [snd]; eexists _, _; reflexivity.
  Unshelve. all: exact 0.
Qed.

Definition par (ks : list (nat * kind)) : list bool :=
  flat_map (fun ik => if nth (fst ik) COMMIT false then [false; true] else [false]) ks.

Section Horner.
  Variables (z r : Z) (v : values) (lines : list (fp2 * fp2)) (cm cp : Z).

  (** [combine_rels]' step over F_p at z. *)
  Definition hstep (acc : Z * Z) (ro : Z * bool) : Z * Z :=
    let r2 := rk (num_ring z) (r * r mod p) in
    let (ae, ao) := acc in
    if snd ro then (ae, radd (num_ring z) (rmul (num_ring z) ao r2) (fst ro))
    else (radd (num_ring z) (rmul (num_ring z) ae r2) (fst ro), ao).

  Definition hsum (rels : list Z) (ps : list bool) : Z * Z := fold_left hstep (combine rels ps) (0, 0).

  Definition hinv (rels : list Z) (ps : list bool) (se so : Z) : Prop :=
    length rels = length ps /\ eqp (fst (hsum rels ps)) se /\ eqp (snd (hsum rels ps)) so.

  Lemma hstep_e ae ao x : hstep (ae, ao) (x, false) = ((ae * ((r * r mod p) mod p) mod p + x) mod p, ao).
  Proof. reflexivity. Qed.
  Lemma hstep_o ae ao x : hstep (ae, ao) (x, true) = (ae, (ao * ((r * r mod p) mod p) mod p + x) mod p).
  Proof. reflexivity. Qed.

  Lemma r2_eqp a b : eqp a b -> forall x, eqp ((a * ((r * r mod p) mod p) mod p + x) mod p) (b * (r * r) + x).
  Proof. intros H x. rewrite !mod_eqp, H. reflexivity. Qed.

  Theorem horner_fold ks : forall s rels ps se so,
    hinv rels ps se so ->
    let acc := fold_left (pstep z r v lines cm cp) ks ((s, rels), (se, so)) in
    hinv (snd (fst acc)) (ps ++ par ks) (fst (snd acc)) (snd (snd acc)).
  Proof.
    induction ks as [|[i kd] ks IH]; intros s rels ps se so H acc.
    - unfold acc. cbn [fold_left fst snd par flat_map]. rewrite app_nil_r. exact H.
    - unfold acc. cbn [fold_left].
      destruct (step_rels z v lines cm cp s rels i kd) as [a [b Hr]].
      remember (pstep z r v lines cm cp ((s, rels), (se, so)) (i, kd)) as acc1 eqn:E1.
      unfold pstep in E1. cbn [fst snd] in E1.
      destruct (step (num_ring z) v lines COMMIT cm cp (s, rels) (i, kd)) as [s' rels'] eqn:Est.
      assert (Hr' : rels' = rels ++ (if nth i COMMIT false then [a; b] else [a]))
        by (change rels' with (snd (s', rels')); rewrite <- Est; exact Hr).
      clear Hr. cbn [snd] in E1. subst rels' acc1. rewrite skipn_len_app.
      replace (ps ++ par ((i, kd) :: ks)) with ((ps ++ (if nth i COMMIT false then [false; true] else [false])) ++ par ks)
        by (cbn [par flat_map fst]; rewrite app_assoc; reflexivity).
      apply IH. destruct H as [Hl [He Ho]]. unfold hinv, hsum in *.
      rewrite combine_app', fold_left_app by exact Hl.
      destruct (fold_left hstep (combine rels ps) (0, 0)) as [ae ao]. cbn [fst snd] in He, Ho.
      destruct (nth i COMMIT false); cbn [combine fold_left nth fst snd].
      + rewrite hstep_e, hstep_o. cbn [fst snd].
        split; [rewrite !length_app, Hl; reflexivity|]. split; [apply r2_eqp, He | apply r2_eqp, Ho].
      + rewrite hstep_e. cbn [fst snd].
        split; [rewrite !length_app, Hl; reflexivity|]. split; [apply r2_eqp, He | exact Ho].
  Qed.

  Lemma par_ksteps : par ksteps = flat_map (fun c : bool => if c then [false; true] else [false]) COMMIT.
  Proof. vm_compute. reflexivity. Qed.

  (** After the loop from se = so = 0, combine_rels' two sums over the steps' relations are se and so. *)
  Corollary horner_loop s0 :
    let acc := fold_left (pstep z r v lines cm cp) ksteps ((s0, []), (0, 0)) in
    hinv (snd (fst acc)) (flat_map (fun c : bool => if c then [false; true] else [false]) COMMIT)
         (fst (snd acc)) (snd (snd acc)).
  Proof.
    intros acc. rewrite <- par_ksteps. change (par ksteps) with ([] ++ par ksteps).
    apply horner_fold. split; [reflexivity|]. split; reflexivity.
  Qed.
End Horner.

(** [combine_rels] of the steps' relations, then more. *)
Lemma combine_rels_hsum z r rels ps l3 p3 :
  length rels = length ps ->
  combine_rels (num_ring z) (rels ++ l3) (ps ++ p3) r
  = let (ae, ao) := fold_left (hstep z r) (combine l3 p3) (hsum z r rels ps) in
    radd (num_ring z) ao (rmul (num_ring z) (rmul (num_ring z) (rk (num_ring z) r) (rX (num_ring z))) ae).
Proof. intros Hl. unfold combine_rels, hsum. rewrite combine_app', fold_left_app by exact Hl. reflexivity. Qed.

Section Final.

  (** [combine_rels] of [relations] at z, from the loop's se, so and the last three relations. *)
  Theorem combine_relations z r v lines :
    let ac := reven (num_ring z) (vac v) in
    let cp := radd (num_ring z) ac (rX (num_ring z)) in let cm := rsub (num_ring z) ac (rX (num_ring z)) in
    let s0 := {| lx := phi (num_ring z) (fst (vB v)); ly := phi (num_ring z) (snd (vB v)); lN := cm; lD := cp |} in
    let acc := fold_left (pstep z r v lines cm cp) ksteps ((s0, []), (0, 0)) in
    let s := fst (fst acc) in let se := fst (snd acc) in let so := snd (snd acc) in
    let R1 := rsub (num_ring z) (lx _ s) (phi (num_ring z) (f2mul (f2conj (fst (vB v))) FROB3_2)) in
    let R2 := rsub (num_ring z) (ly _ s) (phi (num_ring z) (f2mul (f2conj (snd (vB v))) (f2neg FROB3_3))) in
    let R3 := last_relation (num_ring z) v (lN _ s) (lD _ s) in
    eqp (combine_rels (num_ring z) (relations (num_ring z) v lines COMMIT) (parities COMMIT) r)
        (so * (r * r) + R3 + r * z * ((se * (r * r) + R1) * (r * r) + R2)).
  Proof.
    intros ac cp cm s0 acc s se so R1 R2 R3.
    pose proof (horner_loop z r v lines cm cp s0) as [Hl [He Ho]]. fold acc in Hl, He, Ho.
    pose proof (pstep_fst z r v lines cm cp ksteps ((s0, []), (0, 0))) as Hf. fold acc in Hf. cbn [fst] in Hf.
    unfold relations. cbv zeta. fold ac. fold cp cm. fold s0.
    change (combine (seq 0 (length STEPS)) STEPS) with ksteps.
    replace (fold_left (step (num_ring z) v lines COMMIT cm cp) ksteps (s0, @nil (carrier (num_ring z)))) with (fst acc)
      by first [exact Hf | symmetry; exact Hf].
    rewrite (surjective_pairing (fst acc)). cbv beta iota. fold s R1 R2 R3.
    unfold parities. rewrite (combine_rels_hsum _ _ _ _ _ _ Hl).
    revert He Ho. destruct (hsum z r (snd (fst acc)) _) as [ae ao]. intros He Ho. cbn [fst snd] in He, Ho.
    cbn [combine fold_left]. rewrite !hstep_e, hstep_o. cbn [fst snd num_ring radd rmul rk rX].
    change (fst (snd acc)) with se in He. change (snd (snd acc)) with so in Ho.
    clearbody R1 R2 R3 se so. repeat setoid_rewrite mod_eqp. rewrite He, Ho. reflexivity.
  Qed.
End Final.
