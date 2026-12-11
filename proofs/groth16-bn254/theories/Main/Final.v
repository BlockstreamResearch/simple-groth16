(** * [main]'s final: the identity check

    [main_final] (after the loop, [Generated/MainFinal.v]) runs on ((S, END), (Q, (r, z))): S the loop's end,
    END setup's 7 values, Q the quotient's 80 words (witness [wq]), r and z the input's words.  It checks
    three things: the identity [ID_t] (S(z) − z Q'(z^2) M(z) = 0, [pairing.py: PairingCheck.final]), r = SHA(h)
    and z = SHA(r, Q).

    [ID_t] decompiles ([decompile_ck], with [BZero] for its [zero_check]); its input's h, a SHA context no
    [aval] describes, is never read ([noread]), so it is replaced by [VUnit].  The 10 [QCHUNK] calls check that
    Q's words are below 2^254 ([guardsp] lifts those guards to the input).  [cfacts] gives one fact,
    [id_fact]; [id_fact_val]: it is [s_val] − [qz_val] [mz_val] in the variables of [env_av]. *)

From Stdlib Require Import List ZArith Lia Setoid.
From Common Require Import Simplicity.Value Simplicity.Term Simplicity.Layout.
From BN254 Require Import Arith.Constants Cert.Zp Cert.IR.
From BN254 Require Import Cert.Decompile Cert.Guards Pairing.Bounds Generated.Functions Generated.MainLoop.
From BN254 Require Import Generated.MainFinal Functions.StepD Main.SetupEnd.
Import ListNotations. Open Scope Z_scope.

Definition ID_t : term := match main_final with Comp _ (Comp (Pair id _) _) => id | _ => Unit end.

Lemma main_final_eq :
  main_final = Comp (Pair (Pair n10848 (Take (Drop Iden))) (Pair wq (Drop Iden))) (Comp (Pair ID_t (Pair n10945 n10947)) Unit).
Proof. reflexivity. Qed.

Definition id_ir : blk := Eval vm_compute in match decompile_ck ID_t with Some b => b | None => BUnit end.

Lemma id_ir_ok : compile id_ir = ID_t.
Proof. reflexivity. Qed.

(** h: the transcript, at ((S, END), _) with S = ((st, h), _). *)
Definition HQ : list bool := [false; false; false; true].

Lemma id_noread : noread HQ ID_t = true.
Proof. vm_compute. reflexivity. Qed.

(** ** The input's variables

    S: the loop state's 21 ([step_state], [step_run]: 0–20), c_p, c_m, X_B, Y_B (21–24), m1 = (X1, Y1) (25, 26), X
    (27); END (28–34: pn, −pd, r^4, z r, z^12, z^14, z^16); Q's 10 chunks of 8 (35–114), chunk k at Q's k-th
    pair of the tree ((((0, 1), (2, 3)), (4, 5)), ((6, 7), (8, 9))); r, z (115, 116). *)
Definition W256 : Z := 2 ^ 256 - 1.
Definition chunk_av (k : nat) : aval := ws (repeat W256 8) (35 + 8 * k).
Definition q_av : aval :=
  APair (APair (APair (APair (chunk_av 0) (chunk_av 1)) (APair (chunk_av 2) (chunk_av 3))) (APair (chunk_av 4) (chunk_av 5)))
        (APair (APair (chunk_av 6) (chunk_av 7)) (APair (chunk_av 8) (chunk_av 9))).
Definition s_av : aval :=
  APair (APair step_state AUnit)
        (APair step_run (APair (ws [KB; KB; KB; KB] 21) (APair (ws [KB; KB] 25) (ws [W256] 27)))).
Definition env_av : aval := APair (APair s_av (ws END_HI 28)) (APair q_av (ws [W256; W256] 115)).

Definition id_tight : aval := Eval vm_compute in fold_right tighten env_av (guardsp id_ir).

Lemma id_tighten : fold_right tighten env_av (guardsp id_ir) = id_tight.
Proof. vm_compute. reflexivity. Qed.

Definition id_fact : pexpr := Eval vm_compute in match cfacts id_ir id_tight with Some [f] => fst f | _ => PConst 1 end.

Lemma id_facts_eq : cfacts id_ir id_tight = Some [(id_fact, PConst 0)].
Proof. vm_compute. reflexivity. Qed.

(** A run of [ID_t] that succeeds, on an input matching [env_av] (h aside): its fact holds. *)
Theorem id_spec rho w e r :
  matches rho (setp HQ VUnit e) env_av -> eval w ID_t e = Some r -> eqp (pden rho id_fact) 0.
Proof.
  intros Hm He. rewrite <- (noread_sound w ID_t HQ VUnit e id_noread), <- id_ir_ok in He.
  pose proof id_facts_eq as Hc. rewrite <- id_tighten in Hc.
  pose proof (cfacts_guarded rho w id_ir _ env_av _ _ _ eq_refl Hc Hm He) as HF.
  apply Forall_cons_iff in HF as [HF _]. exact HF.
Qed.

(** And its input matches [id_tight]: Q's words below 2^254, by [QCHUNK]'s guards. *)
Lemma id_tight_ok rho w e r :
  matches rho (setp HQ VUnit e) env_av -> eval w ID_t e = Some r -> matches rho (setp HQ VUnit e) id_tight.
Proof.
  intros Hm He. rewrite <- (noread_sound w ID_t HQ VUnit e id_noread), <- id_ir_ok in He.
  rewrite <- id_tighten. exact (matches_tighten_all rho _ _ env_av Hm (guardsp_sound w id_ir _ _ He)).
Qed.

(** ** The fact

    ω = N(FROB1_2), the cube root of unity of psi^2: −psi^3(B) at ζ is (ω X1, Y1) ([pairing.py: s_at_z]). *)
Definition OMEGA : Z := 21888242871839275220042445260109153167277707414472061641714758635765020556616.

(** S(z) = so r^2 + N pn + D (−pd) + (se r^4 + x r^2 − ω X1 r^2 + y − Y1) z r. *)
Definition s_val (rho : nat -> Z) : Z :=
  rho 5%nat * rho 14%nat + rho 0%nat * rho 28%nat + rho 1%nat * rho 29%nat +
  (rho 2%nat * rho 30%nat + rho 3%nat * rho 14%nat - OMEGA * rho 25%nat * rho 14%nat + rho 4%nat - rho 26%nat) * rho 31%nat.

(** 1, z^2 .. z^14 (run_commit's z^2 .. z^10, END's z^12, z^14); z^16 is 34. *)
Definition zpow2 (rho : nat -> Z) (i : nat) : Z := nth i [1; rho 16%nat; rho 17%nat; rho 18%nat; rho 19%nat; rho 20%nat; rho 32%nat; rho 33%nat] 0.
Definition chunk_val (rho : nat -> Z) (k : nat) : Z :=
  fold_right Z.add 0 (map (fun i => rho (35 + 8 * k + i)%nat * zpow2 rho i) (seq 0 8)).

(** Q'(z^2) by Horner, chunk 9 first ([QCHUNK]: qz z^16 + q_0 + q_1 z^2 + ... + q_7 z^14). *)
Definition qz_val (rho : nat -> Z) : Z := fold_right (fun k acc => acc * rho 34%nat + chunk_val rho k) 0 (seq 0 10).

(** z M(z) = z (z^12 − 18 z^6 + 82). *)
Definition mz_val (rho : nat -> Z) : Z := rho 15%nat * (rho 32%nat - 18 * rho 18%nat + 82).

Section Fact.
  Add Ring Zp : Zp_ring (setoid eqp_equiv Zp_ext, morphism Zp_morph, constants [Zcst]).

  Lemma id_fact_val rho : eqp (pden rho id_fact) (s_val rho - qz_val rho * mz_val rho).
  Proof.
    cbv [id_fact s_val qz_val mz_val chunk_val zpow2 seq map fold_right nth Nat.add Nat.mul OMEGA]. cbn [pden].
    ring.
  Qed.

  (** So a run of [ID_t] that succeeds has S(z) = Q'(z^2) z M(z) in F_p. *)
  Corollary id_identity rho w e r :
    matches rho (setp HQ VUnit e) env_av -> eval w ID_t e = Some r -> eqp (s_val rho) (qz_val rho * mz_val rho).
  Proof.
    intros Hm He. pose proof (id_spec rho w e r Hm He) as H. rewrite id_fact_val in H.
    transitivity ((s_val rho - qz_val rho * mz_val rho) + qz_val rho * mz_val rho); [ring|]. rewrite H. ring.
  Qed.
End Fact.
