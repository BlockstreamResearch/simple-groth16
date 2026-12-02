(** * The key-independent function [EVAL]: an element of F_p6 at a point (level 1)

    [pairing.py: eval_body].  The input is ((a_0 .. a_3, a_4 a_5), t^2): six committed words and a
    run value.  [EVAL] computes a(t) = sum a_k t^2k by Horner's rule, from a_5 down: four steps
    [reduce_dot] of one product plus the next word ([rd_plus]), and a last [reduce_dot] of two
    products, a_0 times the Montgomery one, so that the result is reduced.

    The theorem holds for every input whose words are below 2^254 and whose t^2 is within [KB]
    (the bounds that [TOP2] and the run's normalization give): [EVAL] returns a word within
    [EVAL_HI] whose field element is the polynomial at fe(t^2). *)

From Stdlib Require Import ZArith List Lia.
From Groth16 Require Import Simplicity.Value Simplicity.Jets Simplicity.Term Simplicity.Layout.
From Groth16 Require Import Arith.Constants Arith.Montgomery Arith.Blocks Generated.Functions.
Import ListNotations.
Open Scope Z_scope.

(** [pairing.py]'s bounds: a committed word, and a value carried through the loop. *)
Definition F_HI : Z := 2 ^ 254 - 1.
Definition KB : Z := 130 * p / 100.
(** The Montgomery one, R mod p. *)
Definition ONE : Z := 0x0e0a77c19a07df2f666ea36f7879462c0a78eb28f5c70b3dd35d438cc58f09cc.

Lemma KB_word : 0 <= KB < 2 ^ 256.
Proof. split; vm_compute; congruence. Qed.

Lemma fe_ONE : fe ONE = 1.
Proof. vm_compute. reflexivity. Qed.

(** ** The template *)

(** One Horner step, [rd_plus([(acc, t^2)], a_k)]: t^2 is the input's right half. *)
Definition horner_step (acc ak : term) : term :=
  add_t (reduce_dot_t (Pair acc (Drop Iden)) [false]) ak.

(** The coefficient a_k: a word of the left half, (a_0 .. a_3) then (a_4 a_5). *)
Definition coef (k : nat) : term :=
  at_path (false :: nth k [[false; false; false]; [false; false; true]; [false; true; false];
                           [false; true; true]; [true; false]; [true; true]] []) Iden.

Definition EVAL_t : term :=
  reduce_dot_t
    (Pair (Pair (horner_step (horner_step (horner_step (horner_step (coef 5) (coef 4)) (coef 3))
                                            (coef 2)) (coef 1)) (Drop Iden))
          (Pair (coef 0) (kw ONE)))
    [false; false].

(** The export's [EVAL] is this template. *)
Lemma EVAL_blocks : EVAL = EVAL_t.
Proof. reflexivity. Qed.

(** ** The bounds, step by step ([fp.py]'s formulas) *)

Definition step_hi (h : Z) : Z := red_hi (h * KB) + F_HI.
Definition H4 : Z := step_hi F_HI.
Definition H3 : Z := step_hi H4.
Definition H2 : Z := step_hi H3.
Definition H1 : Z := step_hi H2.
Definition EVAL_HI : Z := red_hi (H1 * KB + F_HI * ONE).

(** ** The value *)

(** The polynomial with coefficients cs (constant term first) at x. *)
Definition poly_eval (cs : list Z) (x : Z) : Z := fold_right (fun c acc => c + x * acc) 0 cs.

Definition input (a0 a1 a2 a3 a4 a5 t : Z) : value :=
  VPair (VPair (VPair (VPair (encode 8 a0) (encode 8 a1)) (VPair (encode 8 a2) (encode 8 a3)))
               (VPair (encode 8 a4) (encode 8 a5)))
        (encode 8 t).

Lemma eval_pair w s u a :
  eval w (Pair s u) a =
  match eval w s a, eval w u a with Some b, Some c => Some (VPair b c) | _, _ => None end.
Proof. reflexivity. Qed.

(** The operands of the last [reduce_dot]: (acc, t^2) and (a_0, one).  Stated for any input:
    on the concrete one, the kernel would otherwise evaluate the Horner steps. *)
Lemma eval_tree2 w v acc a A T A0 :
  eval w acc v = Some (encode 8 A) -> eval w (Drop Iden) v = Some (encode 8 T) ->
  eval w a v = Some (encode 8 A0) ->
  eval w (Pair (Pair acc (Drop Iden)) (Pair a (kw ONE))) v =
  Some (balanced VPair VUnit (map leaf_val [(A, Some T); (A0, Some ONE)])).
Proof. intros H1 H2 H3. rewrite !eval_pair, H1, H2, H3. reflexivity. Qed.

Section Steps.
  Variables (w : env) (v : value) (T : Z).
  Hypothesis HT : eval w (Drop Iden) v = Some (encode 8 T).
  Hypothesis HTb : 0 <= T <= KB.

  Lemma horner_step_spec acc ak Acc Ak h :
    ew w acc v Acc -> Acc <= h -> h * KB < CRT_MAX -> step_hi h < p_s ->
    ew w ak v Ak -> Ak <= F_HI ->
    ew w (horner_step acc ak) v (reduce (Acc * T) + Ak) /\
    reduce (Acc * T) + Ak <= step_hi h /\
    fe (reduce (Acc * T) + Ak) = (fe Acc * fe T + fe Ak) mod p.
  Proof.
    intros HA Hh Hm Hs HK HKb. pose proof (proj1 HA). pose proof (proj1 HK).
    assert (Hw : 0 <= T < 2 ^ 256) by (pose proof KB_word; lia).
    destruct (reduce_dot_spec w v (Pair acc (Drop Iden)) [(Acc, Some T)] (h * KB))
      as [Hr [Hrb Hrf]].
    - discriminate.
    - repeat constructor; cbn; lia.
    - rewrite eval_pair, (proj2 HA), HT. reflexivity.
    - cbn [map zsum fold_right leaf_prod fst snd]. nia.
    - exact Hm.
    - cbn [map is_sq zsum fold_right leaf_prod leaf_fe fst snd] in *. rewrite Z.add_0_r in *.
      unfold step_hi in *.
      destruct (add_spec w v _ _ _ _ Hr HK) as [Ha Hf]; [lia|].
      split; [exact Ha | split; [lia|]].
      rewrite Hf, Hrf, Z.add_0_r, Z.add_mod_idemp_l by (pose proof p_bounds; lia). reflexivity.
  Qed.
End Steps.

(** A field element given modulo p is its expression less a multiple of p. *)
Lemma fe_quot X E : fe X = E mod p -> exists q, fe X = E - p * q.
Proof. intros H. exists (E / p). rewrite H, Z.mod_eq by (pose proof p_bounds; lia). reflexivity. Qed.

(** [EVAL]: on six words below 2^254 and t^2 within [KB], a word within [EVAL_HI] whose field
    element is a(t) = a_0 + a_1 t^2 + ... + a_5 t^10. *)
Theorem EVAL_spec w a0 a1 a2 a3 a4 a5 T :
  Forall (fun x => 0 <= x < 2 ^ 254) [a0; a1; a2; a3; a4; a5] -> 0 <= T <= KB ->
  exists Y, eval w EVAL (input a0 a1 a2 a3 a4 a5 T) = Some (encode 8 Y) /\
    0 <= Y <= EVAL_HI /\
    fe Y = poly_eval (map fe [a0; a1; a2; a3; a4; a5]) (fe T) mod p.
Proof.
  intros Ha HT. repeat match goal with H : Forall _ (_ :: _) |- _ => inversion_clear H end.
  set (v := input a0 a1 a2 a3 a4 a5 T).
  assert (Hc : forall k x, (k < 6)%nat -> nth k [a0; a1; a2; a3; a4; a5] 0 = x ->
                0 <= x < 2 ^ 254 -> ew w (coef k) v x /\ x <= F_HI).
  { intros k x Hk Hx Hb. unfold F_HI. split; [|lia]. split; [lia|].
    unfold coef. rewrite eval_at_path.
    do 6 (destruct k as [|k]; [subst x; reflexivity|]). lia. }
  pose proof (Hc 0%nat a0 ltac:(lia) eq_refl ltac:(assumption)) as [C0 B0].
  pose proof (Hc 1%nat a1 ltac:(lia) eq_refl ltac:(assumption)) as [C1' B1].
  pose proof (Hc 2%nat a2 ltac:(lia) eq_refl ltac:(assumption)) as [C2 B2].
  pose proof (Hc 3%nat a3 ltac:(lia) eq_refl ltac:(assumption)) as [C3' B3].
  pose proof (Hc 4%nat a4 ltac:(lia) eq_refl ltac:(assumption)) as [C4 B4].
  pose proof (Hc 5%nat a5 ltac:(lia) eq_refl ltac:(assumption)) as [C5 B5].
  assert (Ht : eval w (Drop Iden) v = Some (encode 8 T)) by reflexivity.
  destruct (horner_step_spec w v T Ht HT _ _ _ _ F_HI C5 ltac:(lia)
              ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) C4 B4)
    as [S4 [S4b S4f]].
  destruct (horner_step_spec w v T Ht HT _ _ _ _ H4 S4 S4b
              ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) C3' B3)
    as [S3 [S3b S3f]].
  destruct (horner_step_spec w v T Ht HT _ _ _ _ H3 S3 S3b
              ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) C2 B2)
    as [S2 [S2b S2f]].
  destruct (horner_step_spec w v T Ht HT _ _ _ _ H2 S2 S2b
              ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) C1' B1)
    as [S1 [S1b S1f]].
  set (A1 := reduce ((reduce ((reduce ((reduce (a5 * T) + a4) * T) + a3) * T) + a2) * T) + a1) in *.
  clearbody A1.
  assert (Hw : 0 <= T < 2 ^ 256) by (pose proof KB_word; lia).
  pose proof (proj1 S1) as HA1.
  destruct (reduce_dot_spec w v
              (Pair (Pair (horner_step (horner_step (horner_step (horner_step (coef 5) (coef 4))
                                       (coef 3)) (coef 2)) (coef 1)) (Drop Iden))
                    (Pair (coef 0) (kw ONE)))
              [(A1, Some T); (a0, Some ONE)] (H1 * KB + F_HI * ONE))
    as [Hr [Hrb Hrf]].
  - discriminate.
  - constructor; [|constructor; [|constructor]]; unfold leaf_word; cbn [fst snd]; unfold ONE; lia.
  - apply eval_tree2; [exact (proj2 S1) | exact Ht | exact (proj2 C0)].
  - cbn [map zsum fold_right leaf_prod fst snd].
    assert (0 <= ONE) by (unfold ONE; lia). change (step_hi H2) with H1 in S1b.
    pose proof (Z.mul_le_mono_nonneg A1 H1 T KB ltac:(lia) S1b ltac:(lia) ltac:(lia)).
    pose proof (Z.mul_le_mono_nonneg_r a0 F_HI ONE ltac:(lia) B0). lia.
  - vm_compute. reflexivity.
  - exists (reduce (zsum (map leaf_prod [(A1, Some T); (a0, Some ONE)]))).
    rewrite EVAL_blocks. split; [exact (proj2 Hr) | split; [split; [apply (proj1 Hr) | exact Hrb] |]].
    rewrite Hrf. cbn [map zsum fold_right leaf_fe fst snd poly_eval]. rewrite fe_ONE.
    destruct (fe_quot _ _ S1f) as [q1 ->], (fe_quot _ _ S2f) as [q2 ->],
             (fe_quot _ _ S3f) as [q3 ->], (fe_quot _ _ S4f) as [q4 ->].
    match goal with |- _ = ?r mod p =>
      rewrite <- (Z_mod_plus_full r (- (q1 * fe T + q2 * fe T ^ 2 + q3 * fe T ^ 3 + q4 * fe T ^ 4)) p)
    end.
    f_equal. ring.
Qed.
