(** * The shared bodies of [main]'s loop steps

    Copied from groth16-bn254/theories/Main/Bodies.v (commit a0290b7).  Changed: BLS12-381's bodies ([n7159],
    [n11830], [n11822]) and functions ([STEP_D_], [STEP_D], [STEP_A]); λ is two elements (128 bytes) and the
    committed value f twelve (768 bytes, added as 512 and 256); an addition reads (X_B, Y_B, c_p) from the run.

    A shared body runs on ((state, leaf), d), where the state is (((core, so), h), run), run is
    ((run_any, run_commit), run_rest) and d the step's line constants ([Main/Steps.v]).  Each lemma says what a
    successful run of the body is: the step function on its part of the state, the leaf and d; the transcript h
    absorbing the leaf (λ, then f's 8 and 4 elements if the step commits); and the rest of the state unchanged.
    [pairing.py: PairingCheck.step_value]. *)

From Stdlib Require Import List.
From Common Require Import Simplicity.Value Simplicity.Jets Simplicity.Term.
From BLS12381 Require Import Generated.Functions Generated.MainLoop.

Definition sha128 (h x : value) : option value := jet_sem (Sha256Ctx8Add 7) (VPair h x).
Definition sha256 (h x : value) : option value := jet_sem (Sha256Ctx8Add 8) (VPair h x).
Definition sha512 (h x : value) : option value := jet_sem (Sha256Ctx8Add 9) (VPair h x).

(** Split a successful run at each [match] on an [option]. *)
Ltac split_runs H :=
  repeat (match type of H with
          | context [eval ?w ?t ?a] => let E := fresh "E" in destruct (eval w t a) eqn:E
          | context [jet_sem ?j ?a] => let E := fresh "E" in destruct (jet_sem j a) eqn:E
          end; cbn beta iota in H; try discriminate H).

Definition state (core so h ra rc rr : value) : value :=
  VPair (VPair (VPair core so) h) (VPair (VPair ra rc) rr).

(** [n7159]: a doubling that commits nothing, [STEP_D_] on (((core, run_any), λ), d). *)
Lemma body_d_ w core so h ra rc rr lam d out :
  eval w n7159 (VPair (VPair (state core so h ra rc rr) lam) d) = Some out ->
  exists r h', eval w STEP_D_ (VPair (VPair (VPair core ra) lam) d) = Some r /\ sha128 h lam = Some h' /\
    out = state r so h' ra rc rr.
Proof.
  unfold state, sha128. intros H. cbn [eval n7159 n7158] in H. split_runs H.
  injection H as <-. eauto.
Qed.

(** The transcript absorbs a committing step's leaf: λ (128 bytes), then f in 512 and 256 bytes. *)
Definition sha_leaf (h lam f1 f2 : value) : option value :=
  match sha128 h lam with
  | Some h1 => match sha512 h1 f1 with Some h2 => sha256 h2 f2 | None => None end
  | None => None
  end.

(** [n11830]: a doubling that commits, [STEP_D] on ((((core, so), (run_any, run_commit)), leaf), d). *)
Lemma body_dc w core so h ra rc rr lam f1 f2 d out :
  eval w n11830 (VPair (VPair (state core so h ra rc rr) (VPair lam (VPair f1 f2))) d) = Some out ->
  exists r h', eval w STEP_D (VPair (VPair (VPair (VPair core so) (VPair ra rc)) (VPair lam (VPair f1 f2))) d)
                 = Some r /\
    sha_leaf h lam f1 f2 = Some h' /\ out = VPair (VPair r h') (VPair (VPair ra rc) rr).
Proof.
  unfold state, sha_leaf, sha128, sha256, sha512. intros H. cbn [eval n11830 n11829 n11828 n11827] in H.
  split_runs H. injection H as <-. cbn beta iota. eauto.
Qed.

(** The part of run_rest an addition reads: ((c_p, X_B), (Y_B, more)). *)
Definition rest (cp xb yb more : value) : value := VPair (VPair cp xb) (VPair yb more).

(** [n11822]: an addition without windows, [STEP_A] with ((X_B, Y_B), c_p). *)
Lemma body_a w core so h ra rc cp xb yb more lam f1 f2 d out :
  eval w n11822 (VPair (VPair (state core so h ra rc (rest cp xb yb more)) (VPair lam (VPair f1 f2))) d)
    = Some out ->
  exists r h',
    eval w STEP_A (VPair (VPair (VPair (VPair core so) (VPair ra rc)) (VPair lam (VPair f1 f2)))
                         (VPair (VPair (VPair xb yb) cp) d)) = Some r /\
    sha_leaf h lam f1 f2 = Some h' /\ out = VPair (VPair r h') (VPair (VPair ra rc) (rest cp xb yb more)).
Proof.
  unfold state, rest, sha_leaf, sha128, sha256, sha512. intros H. cbn [eval n11822 n11821 n11820 n11819] in H.
  split_runs H. injection H as <-. cbn beta iota. eauto.
Qed.
