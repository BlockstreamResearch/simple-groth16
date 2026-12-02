(** * The key-independent function [EVAL]: an element of F_p6 at a point (level 1)

    [pairing.py: eval_body].  The input is ((a_0 .. a_3, a_4 a_5), t^2): six committed words and a
    run value.  [EVAL] computes a(t) = sum a_k t^2k by Horner's rule, from a_5 down: four steps
    [reduce_dot] of one product plus the next word ([rd_plus]), and a last [reduce_dot] of two
    products, a_0 times the Montgomery one, so that the result is reduced.

    The theorem holds for every input whose words are below 2^254 and whose t^2 is within [KB]
    (the bounds that [TOP2] and the run's normalization give): [EVAL] returns a word within
    [EVAL_HI] whose field element is the polynomial at fe(t^2).  It is proven by the checker of
    [Cert/IR.v]: [EVAL] is the IR [eval_ir], which [acheck] runs on the abstract input. *)

From Stdlib Require Import ZArith List Lia.
From Groth16 Require Import Simplicity.Value Simplicity.Jets Simplicity.Term Simplicity.Layout.
From Groth16 Require Import Arith.Constants Arith.Montgomery Arith.Blocks Cert.IR Generated.Functions.
Import ListNotations.
Open Scope Z_scope.

(** [pairing.py]'s bounds: a committed word, and a value carried through the loop. *)
Definition F_HI : Z := 2 ^ 254 - 1.
Definition KB : Z := 130 * p / 100.
(** The Montgomery one, R mod p. *)
Definition ONE : Z := 0x0e0a77c19a07df2f666ea36f7879462c0a78eb28f5c70b3dd35d438cc58f09cc.

Lemma KB_word : 0 <= KB < 2 ^ 256.
Proof. split; vm_compute; congruence. Qed.

(** ** The IR *)

(** The coefficient a_k: a word of the left half, (a_0 .. a_3) then (a_4 a_5). *)
Definition cpath (k : nat) : list bool :=
  false :: nth k [[false; false; false]; [false; false; true]; [false; true; false];
                  [false; true; true]; [true; false]; [true; true]] [].

(** One Horner step, [rd_plus([(acc, t^2)], a_k)]: t^2 is the input's right half. *)
Definition horner_step (acc : blk) (k : nat) : blk :=
  BAdd (BRd (BPair acc (BPath [true])) [false]) (BPath (cpath k)).

Definition eval_ir : blk :=
  BRd (BPair (BPair (horner_step (horner_step (horner_step (horner_step (BPath (cpath 5)) 4) 3) 2) 1)
                    (BPath [true]))
             (BPair (BPath (cpath 0)) (BConst ONE)))
      [false; false].

(** The export's [EVAL] is this IR. *)
Lemma EVAL_ir : compile eval_ir = EVAL.
Proof. reflexivity. Qed.

(** The input: six words below 2^254, the variables 0 to 5, and t^2 within [KB], the variable 6. *)
Definition eval_in : aval :=
  APair (APair (APair (APair (AWord F_HI (PVar 0)) (AWord F_HI (PVar 1)))
                      (APair (AWord F_HI (PVar 2)) (AWord F_HI (PVar 3))))
               (APair (AWord F_HI (PVar 4)) (AWord F_HI (PVar 5))))
        (AWord KB (PVar 6)).

Definition eval_out : aval :=
  Eval vm_compute in match acheck eval_ir eval_in with Some R => R | None => AUnit end.

Lemma eval_check : acheck eval_ir eval_in = Some eval_out.
Proof. vm_compute. reflexivity. Qed.

(** ** The bound: [fp.py]'s formulas, step by step *)

Definition step_hi (h : Z) : Z := red_hi (h * KB) + F_HI.
Definition H4 : Z := step_hi F_HI.
Definition H3 : Z := step_hi H4.
Definition H2 : Z := step_hi H3.
Definition H1 : Z := step_hi H2.
Definition EVAL_HI : Z := red_hi (H1 * KB + F_HI * ONE).

(** The checker's bound is the generator's [eval_hi]. *)
Lemma eval_out_hi : match eval_out with AWord h _ => h | _ => 0 end = EVAL_HI.
Proof. vm_compute. reflexivity. Qed.

(** ** The theorem *)

(** The polynomial with coefficients cs (constant term first) at x. *)
Definition poly_eval (cs : list Z) (x : Z) : Z := fold_right (fun c acc => c + x * acc) 0 cs.

Definition input (a0 a1 a2 a3 a4 a5 t : Z) : value :=
  VPair (VPair (VPair (VPair (encode 8 a0) (encode 8 a1)) (VPair (encode 8 a2) (encode 8 a3)))
               (VPair (encode 8 a4) (encode 8 a5)))
        (encode 8 t).

(** [EVAL]: on six words below 2^254 and t^2 within [KB], a word within [EVAL_HI] whose field
    element is a(t) = a_0 + a_1 t^2 + ... + a_5 t^10. *)
Theorem EVAL_spec w a0 a1 a2 a3 a4 a5 T :
  Forall (fun x => 0 <= x < 2 ^ 254) [a0; a1; a2; a3; a4; a5] -> 0 <= T <= KB ->
  exists Y, eval w EVAL (input a0 a1 a2 a3 a4 a5 T) = Some (encode 8 Y) /\
    0 <= Y <= EVAL_HI /\
    fe Y = poly_eval (map fe [a0; a1; a2; a3; a4; a5]) (fe T) mod p.
Proof.
  intros Ha HT. repeat match goal with H : Forall _ (_ :: _) |- _ => inversion_clear H end.
  pose proof KB_word.
  set (rho := fun i => nth i [fe a0; fe a1; fe a2; fe a3; fe a4; fe a5; fe T] 0).
  assert (Hw : forall i x h, nth i [fe a0; fe a1; fe a2; fe a3; fe a4; fe a5; fe T] 0 = fe x ->
                 0 <= x <= h -> x < 2 ^ 256 -> exists X, mword rho (encode 8 x) h (PVar i) X).
  { intros i x h Hi Hx Hx'. exists x. unfold mword. cbn [pden]. unfold rho. rewrite Hi.
    rewrite Z.mod_small by apply fe_range.
    split; [reflexivity | split; [lia | split; [lia | reflexivity]]]. }
  assert (Hm : matches rho (input a0 a1 a2 a3 a4 a5 T) eval_in).
  { cbn [matches eval_in input]. unfold F_HI.
    repeat match goal with
           | |- _ /\ _ => split
           | |- exists X, mword _ _ _ _ X => apply Hw; [reflexivity | lia | lia]
           end. }
  destruct (acheck_sound rho w eval_ir _ _ _ eval_check Hm) as [r [Hr HR]].
  rewrite EVAL_ir in Hr. pose proof eval_out_hi as Hh.
  cbn [eval_out matches] in HR, Hh. destruct HR as [Y HY]. unfold mword in HY.
  destruct HY as [-> [HY [_ HYf]]].
  exists Y. split; [exact Hr | split; [lia|]].
  rewrite HYf. cbn [pden poly_eval map fold_right]. unfold rho; cbn [nth]. f_equal. ring.
Qed.
