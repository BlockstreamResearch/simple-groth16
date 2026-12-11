(** * [main]'s setup: the loop's start

    [main_setup] ([Generated/MainSetup.v], the part of [main] before the loop) runs on x, the
    witness's (public inputs, ((points, a_c), (r, z))).  It checks a_c's words below 2^254 ([TOP2]),
    computes the core of the start ([setup_core]: the start state, the run values and the END values)
    and the transcript [n1488] (the inputs, the points and a_c absorbed), and puts them in the loop's
    order: [setup_start] says the loop's start state is (((N, D, se, x, y), so), h), run) with h
    [n1488]'s value.  [pairing.py: PairingCheck.setup, _with_h]. *)

From Stdlib Require Import List ZArith.
From Common Require Import Simplicity.Value Simplicity.Jets Simplicity.Term.
From BN254 Require Import Arith.Constants Cert.IR Cert.Decompile.
From BN254 Require Import Pairing.Bounds Generated.Functions Generated.MainLoop Generated.MainSetup Main.Bodies.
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

(** ** The core's layers

    [setup_core] is a spine of n = 8 [Comp]s (the lets of [chain], each [comp (pair layer iden) rest]) ending in
    [final]: [Comp (Pair (Comp checks Unit) (Pair sr en)) (Drop Iden)], the checks, then ((st, run), end).
    [setup_sr] is the same spine ending in sr: what the loop's start needs, without the checks and the END
    values (which only [final] needs). *)

Fixpoint tail_at (n : nat) (t : term) : term :=
  match n, t with S n', Comp _ b => tail_at n' b | _, _ => t end.

Fixpoint pre_eval (w : env) (n : nat) (t : term) (x : value) : option value :=
  match n, t with
  | S n', Comp a b => match eval w a x with Some y => pre_eval w n' b y | None => None end
  | _, _ => Some x
  end.

Fixpoint with_tail (n : nat) (t u : term) : term :=
  match n, t with S n', Comp a b => Comp a (with_tail n' b u) | _, _ => u end.

Lemma eval_spine w n : forall t x,
  eval w t x = match pre_eval w n t x with Some y => eval w (tail_at n t) y | None => None end.
Proof.
  induction n as [|n IH]; intros t x; [reflexivity|].
  destruct t; try reflexivity. cbn [eval pre_eval tail_at]. destruct (eval w t1 x); [apply IH | reflexivity].
Qed.

Lemma eval_with_tail w n : forall t u x,
  eval w (with_tail n t u) x = match pre_eval w n t x with Some y => eval w u y | None => None end.
Proof.
  induction n as [|n IH]; intros t u x; [reflexivity|].
  destruct t; try reflexivity. cbn [eval pre_eval with_tail]. destruct (eval w t1 x); [apply IH | reflexivity].
Qed.

Definition setup_final : term := tail_at 8 setup_core.
Definition setup_sr_t : term := match setup_final with Comp (Pair _ (Pair sr _)) _ => sr | _ => Unit end.
Definition setup_sr : term := with_tail 8 setup_core setup_sr_t.

Lemma setup_final_eq :
  exists checks en_t, setup_final = Comp (Pair (Comp checks Unit) (Pair setup_sr_t en_t)) (Drop Iden).
Proof. eexists _, _. reflexivity. Qed.

(** A run of the core that succeeds: [setup_sr] gives its (st, run). *)
Lemma setup_sr_ok w x st run en :
  eval w setup_core x = Some (VPair (VPair st run) en) -> eval w setup_sr x = Some (VPair st run).
Proof.
  rewrite (eval_spine w 8). unfold setup_sr. rewrite eval_with_tail. fold setup_final. intros H.
  destruct (pre_eval w 8 setup_core x) as [y|]; [|discriminate].
  destruct setup_final_eq as [checks [en_t Hf]]. rewrite Hf in H. cbn [eval] in H.
  destruct (eval w checks y); [|discriminate].
  destruct (eval w setup_sr_t y) as [sr|]; [|discriminate]. destruct (eval w en_t y); [|discriminate].
  cbn in H. injection H as <- _. reflexivity.
Qed.

(** ** [setup_sr] by the checker

    The input x: the public input (variable 0, any word), the 8 point words (1 to 8, any words), a_c's 6 words
    (9 to 14, below 2^254: [TOP2] checked them) and (r, z) (15, 16, any words).  [sr_out]: (st, run) as bounds
    and field expressions in those variables. *)

Definition W256 : Z := 2 ^ 256 - 1.

Definition sr_ir : blk := Eval vm_compute in match decompile setup_sr with Some b => b | None => BUnit end.

Lemma sr_ir_ok : compile sr_ir = setup_sr.
Proof. reflexivity. Qed.

Definition sr_in : aval :=
  APair (AWord W256 (PVar 0))
        (APair (APair (ws (repeat W256 8) 1) (APair (ws (repeat F_HI 4) 9) (ws (repeat F_HI 2) 13)))
               (ws [W256; W256] 15)).

Definition sr_out : aval := Eval vm_compute in match acheck sr_ir sr_in with Some R => R | None => AUnit end.

Lemma sr_check : acheck sr_ir sr_in = Some sr_out.
Proof. vm_compute. reflexivity. Qed.

Theorem setup_sr_spec rho w x r :
  matches rho x sr_in -> eval w setup_sr x = Some r -> matches rho r sr_out.
Proof.
  intros Hm Hr. destruct (cert_sound rho w sr_ir setup_sr sr_in sr_out x sr_ir_ok sr_check Hm) as [r' [Hr' HR]].
  rewrite Hr in Hr'. injection Hr' as <-. exact HR.
Qed.
