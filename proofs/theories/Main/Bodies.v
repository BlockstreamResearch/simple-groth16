(** * The shared bodies of [main]'s loop steps

    A shared body runs on ((state, leaf), d), where the state is (((core, so), h), run), run is
    ((run_any, run_commit), run_rest) and d the step's line constants ([Main/Steps.v]).  Each lemma
    says what a successful run of the body is: the step function on its part of the state, the leaf and
    d; the transcript h absorbing the leaf (lambda, then a's 4 and 2 words if the step commits); and the
    rest of the state unchanged.  [pairing.py: PairingCheck.step_value]. *)

From Stdlib Require Import List.
From Groth16 Require Import Simplicity.Value Simplicity.Jets Simplicity.Term.
From Groth16 Require Import Generated.Functions Generated.MainLoop.

Definition sha64 (h x : value) : option value := jet_sem (Sha256Ctx8Add 6) (VPair h x).
Definition sha128 (h x : value) : option value := jet_sem (Sha256Ctx8Add 7) (VPair h x).

(** Split a successful run at each [match] on an [option]. *)
Ltac split_runs H :=
  repeat (match type of H with
          | context [eval ?w ?t ?a] => let E := fresh "E" in destruct (eval w t a) eqn:E
          | context [jet_sem ?j ?a] => let E := fresh "E" in destruct (jet_sem j a) eqn:E
          end; cbn beta iota in H; try discriminate H).

Definition state (core so h ra rc rr : value) : value :=
  VPair (VPair (VPair core so) h) (VPair (VPair ra rc) rr).

(** [n1490]: a doubling that commits nothing, [STEP_D_] on (((core, run_any), lambda), d). *)
Lemma body_d_ w core so h ra rc rr lam d out :
  eval w n1490 (VPair (VPair (state core so h ra rc rr) lam) d) = Some out ->
  exists r h', eval w STEP_D_ (VPair (VPair (VPair core ra) lam) d) = Some r /\ sha64 h lam = Some h' /\
    out = state r so h' ra rc rr.
Proof.
  unfold state, sha64. intros H. cbn [eval n1490 n1489] in H. split_runs H.
  injection H as <-. eauto.
Qed.

(** The transcript absorbs a committing step's leaf: lambda (64 bytes), then a in 128 and 64 bytes. *)
Definition sha_leaf (h lam a1 a2 : value) : option value :=
  match sha64 h lam with
  | Some h1 => match sha128 h1 a1 with Some h2 => sha64 h2 a2 | None => None end
  | None => None
  end.

(** [n1523]: a doubling that commits, [STEP_D] on ((((core, so), (run_any, run_commit)), leaf), d). *)
Lemma body_dc w core so h ra rc rr lam a1 a2 d out :
  eval w n1523 (VPair (VPair (state core so h ra rc rr) (VPair lam (VPair a1 a2))) d) = Some out ->
  exists r h', eval w STEP_D (VPair (VPair (VPair (VPair core so) (VPair ra rc)) (VPair lam (VPair a1 a2))) d)
                 = Some r /\
    sha_leaf h lam a1 a2 = Some h' /\ out = VPair (VPair r h') (VPair (VPair ra rc) rr).
Proof.
  unfold state, sha_leaf, sha64, sha128. intros H. cbn [eval n1523 n1522 n1521 n1520] in H. split_runs H.
  injection H as <-. cbn beta iota. eauto.
Qed.

(** run_rest: ((c_p, c_m), (X_B, Y_B)), (X_1, Y_1, the inputs) ([RUN_FIELD]). *)
Definition rest (cp cm xb yb more : value) : value := VPair (VPair (VPair cp cm) (VPair xb yb)) more.

(** [n1505]: an addition of -B without windows, [STEP_A] with (X_B, -Y_B, c_p, c_m); [n1501] is -Y_B. *)
Lemma body_am w core so h ra rc cp cm xb yb more lam a1 a2 d out :
  let x := VPair (VPair (state core so h ra rc (rest cp cm xb yb more)) (VPair lam (VPair a1 a2))) d in
  eval w n1505 x = Some out ->
  exists nyb r h', eval w n1501 x = Some nyb /\
    eval w STEP_A (VPair (VPair (VPair (VPair core so) (VPair ra rc)) (VPair lam (VPair a1 a2)))
                         (VPair (VPair (VPair xb nyb) (VPair cp cm)) d)) = Some r /\
    sha_leaf h lam a1 a2 = Some h' /\ out = VPair (VPair r h') (VPair (VPair ra rc) (rest cp cm xb yb more)).
Proof.
  unfold state, rest, sha_leaf, sha64, sha128. intros H. cbn [eval n1505 n1504 n1503 n1502] in H.
  split_runs H. injection H as <-. cbn beta iota. eauto 12.
Qed.

(** [n1515]: an addition of +B without windows, [STEP_A] with (X_B, Y_B, c_m, c_p). *)
Lemma body_ap w core so h ra rc cp cm xb yb more lam a1 a2 d out :
  eval w n1515 (VPair (VPair (state core so h ra rc (rest cp cm xb yb more)) (VPair lam (VPair a1 a2))) d)
    = Some out ->
  exists r h',
    eval w STEP_A (VPair (VPair (VPair (VPair core so) (VPair ra rc)) (VPair lam (VPair a1 a2)))
                         (VPair (VPair (VPair xb yb) (VPair cm cp)) d)) = Some r /\
    sha_leaf h lam a1 a2 = Some h' /\ out = VPair (VPair r h') (VPair (VPair ra rc) (rest cp cm xb yb more)).
Proof.
  unfold state, rest, sha_leaf, sha64, sha128. intros H. cbn [eval n1515 n1514 n1513 n1512] in H.
  split_runs H. injection H as <-. cbn beta iota. eauto.
Qed.
