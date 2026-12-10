(** * [main]'s setup: the on-curve checks

    [setup_core]'s [final] layer checks −A, B, C on their curves ([curve.py: g1_on_curve_check,
    g2_on_curve_check]: y^2 = x^3 + 3 over F_p, y^2 = x^3 + b' over F_p2), on the normalised points.
    [setup_ck] is the core's spine of 8 lets ending in those checks; [cfacts] reads the equations they check,
    in the input's words ([sr_in]); [setup_on_curve]: a run of [main_setup] that succeeds has −A, C on E and B on
    E'.  [pairing.py: PairingCheck.setup, on_curve]. *)

From Stdlib Require Import List ZArith Lia Setoid.
From Common Require Import Simplicity.Value Simplicity.Term Simplicity.Layout.
From BN254 Require Import Arith.Constants Arith.Blocks Cert.Zp Cert.IR Cert.Decompile.
From BN254 Require Import Pairing.Bounds Pairing.Relations Pairing.Bridge Generated.Functions Generated.MainLoop Generated.MainSetup.
From BN254 Require Import Functions.Words Main.Setup Main.Start.
Import ListNotations. Open Scope Z_scope.

(** E: y^2 = x^3 + 3 over F_p; E': y^2 = x^3 + b' over F_p2, b' = 3 / ξ ([bn254.TWIST_B]). *)
Definition TWIST_B : fp2 :=
  (19485874751759354771024239261021720505790618469301721065564631296452457478373,
   266929791119991161246907387137283842545076965332900288569378510910307636690).

Lemma twist_b_xi : f2mul TWIST_B (9, 1) = (3, 0).
Proof. vm_compute. reflexivity. Qed.

Definition on_g1 (x y : Z) : Prop := eqp (y * y) (x * x * x + 3).
Definition on_g2 (x y : fp2) : Prop :=
  eqp (fst (f2mul y y)) (fst (f2mul (f2mul x x) x) + fst TWIST_B) /\
  eqp (snd (f2mul y y)) (snd (f2mul (f2mul x x) x) + snd TWIST_B).

(** The checks, after the core's 8 lets. *)
Definition setup_checks_t : term := match setup_final with Comp (Pair (Comp c _) _) _ => c | _ => Unit end.
Definition setup_ck : term := with_tail 8 setup_core setup_checks_t.

Lemma setup_ck_ok w x st run en :
  eval w setup_core x = Some (VPair (VPair st run) en) -> exists u, eval w setup_ck x = Some u.
Proof.
  rewrite (eval_spine w 8). unfold setup_ck. rewrite eval_with_tail. fold setup_final. intros H.
  destruct (pre_eval w 8 setup_core x) as [y|]; [|discriminate].
  destruct setup_final_eq as [checks [en_t Hf]]. rewrite Hf in H. unfold setup_checks_t. rewrite Hf.
  cbn [eval] in H. destruct (eval w checks y) as [u|]; [|discriminate]. exists u. reflexivity.
Qed.

Definition ck_ir : blk := Eval vm_compute in match decompile_ck setup_ck with Some b => b | None => BUnit end.

Lemma ck_ir_ok : compile ck_ir = setup_ck.
Proof. reflexivity. Qed.

Definition ck_facts : list (pexpr * pexpr) := Eval vm_compute in match cfacts ck_ir sr_in with Some F => F | None => [] end.

Lemma ck_facts_eq : cfacts ck_ir sr_in = Some ck_facts.
Proof. vm_compute. reflexivity. Qed.

Theorem setup_checks_spec rho w x u :
  matches rho x sr_in -> eval w setup_ck x = Some u -> Forall (fact_ok rho) ck_facts.
Proof. intros Hm He. rewrite <- ck_ir_ok in He. exact (cfacts_sound rho w ck_ir sr_in _ x u ck_facts_eq Hm He). Qed.

Lemma eqp_via a b a' b' : eqp a a' -> eqp b b' -> eqp a' b' -> eqp a b.
Proof. intros H1 H2 H3. rewrite H1, H2. exact H3. Qed.

Section OnCurve.
  Add Ring Zp : Zp_ring (setoid eqp_equiv Zp_ext, morphism Zp_morph, constants [Zcst]).

  (** A run of [main_setup] that succeeds has −A, C on E and B on E' (the input's points, [sr_in]'s variables 1–8). *)
  Theorem setup_on_curve rho w x a :
    matches rho x sr_in -> eval w main_setup x = Some a ->
    on_g1 (rho 1%nat) (rho 2%nat) /\ on_g2 (rho 3%nat, rho 4%nat) (rho 5%nat, rho 6%nat) /\ on_g1 (rho 7%nat) (rho 8%nat).
  Proof.
    intros Hm Ha.
    destruct (setup_start w x a Ha) as (ac & st & run & en & h & _ & _ & Hc & _ & _).
    destruct (setup_ck_ok w x st run en Hc) as [u Hu].
    pose proof (setup_checks_spec rho w x u Hm Hu) as HF. unfold ck_facts in HF.
    repeat rewrite Forall_cons_iff in HF. destruct HF as (F1 & F2 & F3 & F4 & _).
    unfold fact_ok in F1, F2, F3, F4. cbn [fst snd pden] in F1, F2, F3, F4.
    unfold on_g1, on_g2, f2mul, TWIST_B. cbv [fst snd].
    split; [|split; [split|]].
    - refine (eqp_via _ _ _ _ _ _ F1); repeat setoid_rewrite mod_eqp; ring.
    - refine (eqp_via _ _ _ _ _ _ F2); repeat setoid_rewrite mod_eqp; ring.
    - refine (eqp_via _ _ _ _ _ _ F3); repeat setoid_rewrite mod_eqp; ring.
    - refine (eqp_via _ _ _ _ _ _ F4); repeat setoid_rewrite mod_eqp; ring.
  Qed.
End OnCurve.

(** The same for [main]'s input words: the points are [fe (W i)] (as [main_start_ok]). *)
Corollary main_on_curve W w a :
  words_ok W -> eval w main_setup (input_of W) = Some a ->
  on_g1 (fe (W 1%nat)) (fe (W 2%nat)) /\ on_g2 (fe (W 3%nat), fe (W 4%nat)) (fe (W 5%nat), fe (W 6%nat)) /\
  on_g1 (fe (W 7%nat)) (fe (W 8%nat)).
Proof.
  intros HW Ha. apply (setup_on_curve (fun i => fe (W i)) w (input_of W) a); [|exact Ha].
  apply input_matches; [exact HW|].
  destruct (setup_start w _ a Ha) as (ac & _ & _ & _ & _ & Hac & Htop & _).
  cbn [input_of] in Hac. subst ac. unfold w2 in Htop.
  apply (TOP2_correct w); [|exact Htop].
  repeat apply Forall_cons; try apply Forall_nil; apply HW; lia.
Qed.
