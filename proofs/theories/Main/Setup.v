(** * [main]'s setup: the loop's start

    [main_setup] ([Generated/MainSetup.v], the part of [main] before the loop) runs on x, the
    witness's (public inputs, ((points, a_c), (r, z))).  It checks a_c's words below 2^254 ([TOP2]),
    computes the core of the start ([setup_core]: the start state, the run values and the END values)
    and the transcript [n1488] (the inputs, the points and a_c absorbed), and puts them in the loop's
    order: [setup_start] says the loop's start state is (((N, D, se, x, y), so), h), run) with h
    [n1488]'s value.  [pairing.py: PairingCheck.setup, _with_h]. *)

From Stdlib Require Import List.
From Groth16 Require Import Simplicity.Value Simplicity.Jets Simplicity.Term.
From Groth16 Require Import Generated.Functions Generated.MainLoop Generated.MainSetup Main.Bodies.
Import ListNotations.

(** The core of the start, inside [main_setup]. *)
Definition setup_core : term :=
  match main_setup with Pair (Comp (Pair _ (Comp (Pair c _) _)) _) _ => c | _ => Unit end.

Lemma main_setup_eq :
  main_setup =
  Pair (Comp (Pair (Comp (Drop (Take (Drop Iden))) TOP2)
                   (Comp (Pair setup_core n1488)
                         (Pair (Pair (Pair (Take (Take (Take Iden))) (Drop Iden)) (Take (Take (Drop Iden)))) (Take (Drop Iden)))))
             (Drop Iden))
       (Drop (Drop Iden)).
Proof. reflexivity. Qed.

Lemma comp_unit w s v r : eval w (Comp s Unit) v = Some r -> r = VUnit.
Proof. cbn [eval]. destruct (eval w s v); intros H; [injection H as <-; reflexivity | discriminate H]. Qed.

Lemma top2_unit w v r : eval w TOP2 v = Some r -> r = VUnit.
Proof. exact (comp_unit w _ v r). Qed.

(** A run of the setup that succeeds: a_c passes [TOP2], the core gives ((st, run), end), [n1488] gives h,
    and the loop starts on ((st, h), run). *)
Theorem setup_start w x a :
  eval w main_setup x = Some a ->
  exists ac st run en h,
    (match x with VPair _ (VPair (VPair _ ac') _) => ac' = ac | _ => False end) /\
    eval w TOP2 ac = Some VUnit /\
    eval w setup_core x = Some (VPair (VPair st run) en) /\
    eval w n1488 x = Some h /\
    eval w (Take (Take Iden)) a = Some (VPair (VPair st h) run).
Proof.
  rewrite main_setup_eq. intros H. cbn [eval] in H.
  destruct x as [| | | x1 [| | | [| | | pts ac] rz]]; try discriminate H.
  split_runs H.
  destruct v0 as [| | | [| | | st run] en]; try discriminate H.
  cbn in H. injection H as <-.
  pose proof (top2_unit _ _ _ E) as ->.
  exists ac, st, run, en, v1. repeat split; assumption.
Qed.
