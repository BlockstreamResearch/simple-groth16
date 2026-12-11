(** * The loop of [main] as a list of steps

    Copied from groth16-bn254/theories/Main/Steps.v (commit a0290b7).  Changed: 68 steps; the state's core is
    (D, se, x, y) (no N); a step with its own body is one whose arguments are computed (windows, or the last
    step).

    simple-groth16's Miller loop is a chain of 68 definitions, step k on step k - 1
    ([bls12_381/pairing.py: PairingCheck.loop]).  Its state is (((core, so), h), run): the field elements of
    [Relations.step], the SHA-256 context h of the transcript, and the run values.  A step reads its leaf
    (the slope lambda, and the committed value f if it commits) from a witness node of its own, so step k is

    - [LShared w d b]: the body b, which steps of the same kind share, on ((state, leaf), the step's line
      constants d);
    - [LOwn w b]: a step whose arguments are computed (windows, the last step), whose body b has its constants
      inside, on (state, leaf).

    The first step reads the state from the environment's [take (take iden)].  [Generated/MainSteps.v]
    lists [main]'s steps, and [Main/Loop.v] checks that the list rebuilds the program's last step. *)

From Stdlib Require Import List.
From Common Require Import Simplicity.Value Simplicity.Term.
Import ListNotations.

Inductive lstep : Type :=
| LShared (w d b : term)
| LOwn (w b : term).

Definition step_term (prev : term) (s : lstep) : term :=
  match s with
  | LShared w d b => Comp (Pair (Pair prev w) d) b
  | LOwn w b => Comp (Pair prev w) b
  end.

Definition loop_term (ss : list lstep) : term := fold_left step_term ss (Take (Take Iden)).

(** The body of a step [comp (pair prev w) b]. *)
Definition body_of (t : term) : term := match t with Comp _ b => b | _ => Unit end.

(** What a step does to the state: its body on the leaf (and the constants). *)
Definition step_eval (w : env) (s : lstep) (st : value) : option value :=
  match s with
  | LShared wn d b =>
      match eval w wn VUnit, eval w d VUnit with
      | Some l, Some c => eval w b (VPair (VPair st l) c)
      | _, _ => None
      end
  | LOwn wn b => match eval w wn VUnit with Some l => eval w b (VPair st l) | None => None end
  end.

(** The constants and witness nodes do not read their input. *)
Definition closed (t : term) : Prop := forall w a, eval w t a = eval w t VUnit.

Definition step_closed (s : lstep) : Prop :=
  match s with LShared wn d _ => closed wn /\ closed d | LOwn wn _ => closed wn end.

Lemma closed_witness n : closed (Witness n).
Proof. intros w a. reflexivity. Qed.

Lemma closed_const k x : closed (Comp Unit (Const k x)).
Proof. intros w a. reflexivity. Qed.

(** The loop runs its steps one after the other on the environment's state. *)
Lemma loop_eval w a ss :
  Forall step_closed ss ->
  eval w (loop_term ss) a =
  fold_left (fun o s => match o with Some st => step_eval w s st | None => None end) ss (eval w (Take (Take Iden)) a).
Proof.
  unfold loop_term. generalize (Take (Take Iden)) as t0.
  induction ss as [|s ss IH]; intros t0 Hc; [reflexivity|].
  inversion Hc as [|? ? Hs Hss]; subst. cbn [fold_left]. rewrite IH by exact Hss. f_equal.
  destruct s as [wn d b | wn b]; cbn [step_term step_eval eval].
  - destruct Hs as [Hw Hd]. rewrite (Hw w a), (Hd w a).
    destruct (eval w t0 a), (eval w wn VUnit), (eval w d VUnit); reflexivity.
  - rewrite (Hs w a). destruct (eval w t0 a), (eval w wn VUnit); reflexivity.
Qed.
