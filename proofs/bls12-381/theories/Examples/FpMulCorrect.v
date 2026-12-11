(** * Pilot: one BLS12-381 field product of the generator is correct, for every witness (A4)

    Copied from groth16-bn254/theories/Examples/FpMulCorrect.v (commit a0290b7).  Changed: the program is
    written by [tools/fp_mul.py] with [fp.py]'s two-word blocks ([Generated/FpMul.v]); an element is two words;
    the product is checked by a reduction without fold and the zero check, not by a word comparison.

    The witness w_in is two elements a = (a0, a1), b = (b0, b1) in Montgomery form.  The program ([main]) checks
    a1, b1 < 2^128 ([n71], [n75]: the 2^384 checks), and that a b R^-1 − E ≡ 0 (mod q) ([n86]): the five word
    products of a b (b0 cut in halves bL, bH), the CRT lanes of the columns c0 = a0 bL + OFF0, h = a0 bH,
    c1 = a0 b1 + a1 b0, c2 = a1 b1 and of z = 0 (E subtracted, OFF0 ≡ −ρ² E), the two Montgomery steps, and Z
    compared with 0 and q.

    [fp_mul_correct] says exactly which witnesses it accepts: two elements below 2^384 whose values in F_q
    multiply to E's.  Both directions.  The proof: [n86_eval] (the product check is [zero_flag (reduce2 ...)]:
    [tree_eval], [lanes_eval], [zl_eval], [core_eval] for the reduction's stages on any lanes, [zf_eval]),
    [zero_flag_spec] (from [Montgomery.reduce2_words], [reduce2_mod_q] and the generator's bounds,
    [plan_bounds]), [n71_eval]/[n75_eval], and [body_input] (an accepted witness is four words). *)

From Stdlib Require Import ZArith Bool List String Lia.
From Common Require Import Simplicity.Value Simplicity.Jets Simplicity.Term.
From BLS12381 Require Import Arith.Constants Arith.Montgomery Generated.FpMul.
Open Scope Z_scope.

Definition elem (X0 X1 : Z) : value := VPair (encode 8 X0) (encode 8 X1).
Definition input (a0 a1 b0 b1 : Z) : value := VPair (elem a0 a1) (elem b0 b1).

(** ** Words and jets *)

(** The 256-bit word (0, x) of two 128-bit halves, as [pair k2 (...)] builds it. *)
Lemma join7 x : VPair (encode 7 0) (encode 7 x) = encode 8 (x mod 2 ^ 128).
Proof.
  rewrite (encode_S 7 (x mod 2 ^ 128)). change (modulus 7) with (2 ^ 128). f_equal.
  - f_equal. rewrite Z.div_small; [reflexivity|]. apply Z.mod_pos_bound. lia.
  - rewrite <- (encode_mod 7 x). reflexivity.
Qed.

Lemma w_mod128 x : 0 <= x mod 2 ^ 128 < 2 ^ 256.
Proof. pose proof (Z.mod_pos_bound x (2 ^ 128) ltac:(lia)). lia. Qed.

Ltac bnd := solve [ apply mod_p_s_word | apply mod_n_s_word | apply w_mod128 | assumption
                  | (split; vm_compute; congruence) | lia ].

(** One jet on words, rewritten to its integer result. *)
Ltac step_jet :=
  first [ rewrite fe_multiply_words by bnd | rewrite fe_add_words by bnd
        | rewrite scalar_multiply_words by bnd | rewrite scalar_add_words by bnd
        | rewrite fe_negate_word by bnd | rewrite scalar_negate_word by bnd
        | rewrite eq_256_words by bnd | rewrite and_1_bits | rewrite or_1_bits ].

(** Evaluate a term on an explicit value of words, jet by jet. *)
Ltac sym_eval := repeat (cbn [eval]; step_jet); cbn [eval].

(** ** The constants

    E, the expected product in Montgomery form, as its two words ([k9], [k15]); OFF0 ≡ −ρ² E (mod q), the
    multiple of q in total that [fp.py] adds to column 0 so that the columns stay non-negative ([k3], [k5] are its
    residues). *)
Definition E0 : Z := 0xb8de5a4f5c243cec4b0b84f303f2fb5a6d752e7eee0da3729061d3b6b5cef983.
Definition E1 : Z := 0x89a048c57ae0b34a4cbdc0d4f79ec6.
Definition OFF0 : Z := (- (p_s * p_s * (E0 + E1 * p_s))) mod q.

Lemma OFF0_p : OFF0 mod p_s = 0xfe95dd4e4d3dbbe0bbef02af5823baf1fb9d41ac07767c18dd1a81e38660248b.
Proof. vm_compute. reflexivity. Qed.

Lemma OFF0_n : OFF0 mod n_s = 0x8692b498707ee83faac8f9e6c80ad9aa5fbcd41e9dc1877217ef86a175143a.
Proof. vm_compute. reflexivity. Qed.

(** The lanes: each column's residues mod ρ and mod n_s. *)
Definition lanes_val (c0 h c1 c2 : Z) : value :=
  VPair (VPair (VPair (VPair (encode 8 (c0 mod p_s)) (encode 8 (c0 mod n_s)))
                      (VPair (encode 8 (h mod p_s)) (encode 8 (h mod n_s))))
               (VPair (encode 8 (c1 mod p_s)) (encode 8 (c1 mod n_s))))
        (VPair (encode 8 (c2 mod p_s)) (encode 8 (c2 mod n_s))).

(** The zero check's flag on (Z0, Z1): Z is 0 or q ([Fp.is_zero_flag]: every multiple of q up to Z's bound). *)
Definition zero_flag (R : Z * Z) : bool := ((fst R =? 0) && (snd R =? 0)) || ((fst R =? Q0) && (snd R =? Q1)).

Lemma reduce2_lanes_range c0p c0n hp hn c1p c1n c2p c2n zp zn :
  let R := reduce2_lanes c0p c0n hp hn c1p c1n c2p c2n zp zn in
  0 <= fst R < 2 ^ 256 /\ 0 <= snd R < 2 ^ 256.
Proof. cbv zeta. unfold reduce2_lanes, fadd, smul. cbn [fst snd]. split; [apply mod_p_s_word | apply mod_n_s_word]. Qed.

Lemma eval_comp_eq w s t v u : eval w s v = Some u -> eval w (Comp s t) v = eval w t u.
Proof. intros H. cbn [eval]. rewrite H. reflexivity. Qed.

Lemma eval_comp_chain w s t v u r : eval w s v = Some u -> eval w t u = r -> eval w (Comp s t) v = r.
Proof. intros H1 H2. rewrite (eval_comp_eq w s t v u H1). exact H2. Qed.

(** ** n86's stages *)

Definition parts :=
  match n86 with
  | Comp (Comp (Comp (Comp (Comp (Comp (Pair (Comp tr ln) zl) s1) s2) s3) s4) zf) vf =>
      Some (tr, ln, zl, s1, s2, s3, s4, zf, vf)
  | _ => None
  end.

Definition tree_t := match parts with Some (tr, _, _, _, _, _, _, _, _) => tr | None => Unit end.
Definition lanes_t := match parts with Some (_, ln, _, _, _, _, _, _, _) => ln | None => Unit end.
Definition zl_t := match parts with Some (_, _, zl, _, _, _, _, _, _) => zl | None => Unit end.
Definition s1_t := match parts with Some (_, _, _, s1, _, _, _, _, _) => s1 | None => Unit end.
Definition s2_t := match parts with Some (_, _, _, _, s2, _, _, _, _) => s2 | None => Unit end.
Definition s3_t := match parts with Some (_, _, _, _, _, s3, _, _, _) => s3 | None => Unit end.
Definition s4_t := match parts with Some (_, _, _, _, _, _, s4, _, _) => s4 | None => Unit end.
Definition zf_t := match parts with Some (_, _, _, _, _, _, _, zf, _) => zf | None => Unit end.
Definition vf_t := match parts with Some (_, _, _, _, _, _, _, _, vf) => vf | None => Unit end.

Lemma n86_parts :
  n86 = Comp (Comp (Comp (Comp (Comp (Comp (Pair (Comp tree_t lanes_t) zl_t) s1_t) s2_t) s3_t) s4_t) zf_t) vf_t.
Proof. reflexivity. Qed.

(** A stage's text, and the generated names inside it. *)
Ltac open_t t := let x := eval cbv delta [t parts n86] beta iota in t in change t with x.
Ltac unf := unfold n4, n6, n7, n8, n10, n11, n12, n14, n16, n18, n19, n21, n22, n24, n25, n26, n27, n28, n30,
  n32, n33, n35, n37, n38, n39, n40, n42, n43, n44, n45, n46, n48, n49, n51, n52, n54, n56, n57, n58, n59, n60,
  n61, n62, n63, n64, n65, n67, n77, n78, n79, n81, n83, n84, n85;
  unfold k1, k2, k3, k5, k9, k13, k15, k17, k20, k23, k29, k31, k34, k36, k41, k47, k50, k53, k55, k66, k76, k80, k82.
Ltac unf_all := repeat progress (try unf).

(** [is_zero_64] on any 64-bit word, and the 2^384 check's two bits: the upper half of x is 0. *)
Lemma is_zero_64_any y : jet_sem IsZero64 (encode 6 y) = Some (bit (y mod 2 ^ 64 =? 0)).
Proof. cbn [jet_sem]. unfold word_op1. rewrite decode_encode. reflexivity. Qed.

Lemma topz_bits x : 0 <= x < 2 ^ 256 ->
  ((x / modulus 7 / modulus 6) mod 2 ^ 64 =? 0) && ((x / modulus 7) mod 2 ^ 64 =? 0) = (x <? 2 ^ 128).
Proof.
  intros Hx. change (modulus 7) with (2 ^ 128). change (modulus 6) with (2 ^ 64).
  pose proof (Z.div_mod x (2 ^ 128) ltac:(lia)). pose proof (Z.mod_pos_bound x (2 ^ 128) ltac:(lia)).
  assert (Hy : 0 <= x / 2 ^ 128 < 2 ^ 128) by (split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia).
  set (y := x / 2 ^ 128) in *.
  assert (Hy2 : 0 <= y / 2 ^ 64 < 2 ^ 64) by (split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia).
  rewrite (Z.mod_small (y / 2 ^ 64)) by lia.
  pose proof (Z.div_mod y (2 ^ 64) ltac:(lia)). pose proof (Z.mod_pos_bound y (2 ^ 64) ltac:(lia)).
  destruct (y / 2 ^ 64 =? 0) eqn:E1, (y mod 2 ^ 64 =? 0) eqn:E2, (x <? 2 ^ 128) eqn:E3; cbn [andb]; try reflexivity;
    rewrite ?Z.eqb_eq, ?Z.eqb_neq, ?Z.ltb_lt, ?Z.ltb_ge in *; lia.
Qed.

(** An element's value in F_q: X R^-1 for X = X0 + X1 ρ. *)
Definition fe2 (X0 X1 : Z) : Z := ((X0 + X1 * p_s) * R_inv) mod q.

Lemma Rinv_cancel x : (x * R_inv * (p_s * p_s)) mod q = x mod q.
Proof.
  pose proof q_pos. replace (x * R_inv * (p_s * p_s)) with (x * (p_s * p_s * R_inv)) by ring.
  rewrite <- Z.mul_mod_idemp_r, R_inv_spec, Z.mul_1_r by lia. reflexivity.
Qed.

Lemma mulR_inj x y : (x * R_inv) mod q = (y * R_inv) mod q -> x mod q = y mod q.
Proof.
  intros Hxy. pose proof q_pos. rewrite <- (Rinv_cancel x), <- (Rinv_cancel y).
  rewrite <- Z.mul_mod_idemp_l, Hxy, Z.mul_mod_idemp_l by lia. reflexivity.
Qed.

Lemma mod_eq_sub x y : x mod q = y mod q <-> (x - y) mod q = 0.
Proof.
  pose proof q_pos as Hq. split; intros Hxy.
  - rewrite Zminus_mod, Hxy, Z.sub_diag. reflexivity.
  - replace x with ((x - y) + y) by ring. rewrite Z.add_mod, Hxy, Z.add_0_l, Z.mod_mod by lia. reflexivity.
Qed.

(** The bounds the generator assumed for this product ([Fp._plan] with first words below 2^256 and second words
    below 2^128): the two quotients below n_s, Z below 2q. *)
Definition C0max : Z := (2 ^ 256 - 1) * (2 ^ 128 - 1) + OFF0.
Definition CHmax : Z := (2 ^ 256 - 1) * (2 ^ 128 - 1).
Definition C1max : Z := 2 * ((2 ^ 256 - 1) * (2 ^ 128 - 1)).
Definition C2max : Z := (2 ^ 128 - 1) * (2 ^ 128 - 1).
Definition TM : Z := (C0max + K128 * (p_s - 1) + (p_s - 1) * Q0) / p_s.
Definition T2M : Z := (C1max + K128 * (CHmax / p_s) + (p_s - 1) * Q1 + TM + (p_s - 1) * Q0) / p_s.
Definition ZM : Z := C2max + (p_s - 1) * Q1 + T2M.

Lemma plan_bounds : TM < n_s /\ T2M < n_s /\ ZM < 2 * q /\ 2 * q < CRT_RANGE /\ CHmax < CRT_RANGE.
Proof. repeat split; vm_compute; reflexivity. Qed.

Lemma OFF0_bounds : 0 <= OFF0 < q /\ (OFF0 + p_s * p_s * (E0 + E1 * p_s)) mod q = 0.
Proof. repeat split; vm_compute; congruence. Qed.

Section Eval.
  Variable w : env.

  Ltac out_of E := match type of E with _ = Some ?V => V end.
  Ltac stage E t inp := eassert (E : eval w t inp = Some _); [open_t t; unf_all; sym_eval; reflexivity|].

  (** The five products' words: (a0, bL), (a0, bH), (a0, b1), (a1, b0), (a1, b1). *)
  Lemma tree_eval a0 a1 b0 b1 :
    eval w tree_t (input a0 a1 b0 b1) =
    Some (VPair (VPair (VPair (VPair (encode 8 a0) (encode 8 (b0 mod 2 ^ 128)))
                              (VPair (encode 8 a0) (encode 8 ((b0 / modulus 7) mod 2 ^ 128))))
                       (VPair (encode 8 a0) (encode 8 b1)))
                (VPair (VPair (encode 8 a1) (encode 8 b0)) (VPair (encode 8 a1) (encode 8 b1)))).
  Proof.
    open_t tree_t. unfold input, elem, k2.
    rewrite (encode_S 7 b0). cbn [eval]. rewrite <- (encode_S 7 b0), !join7. reflexivity.
  Qed.

  (** The reduction's stages compute [reduce2_lanes], on any lanes, after any X that gives them. *)
  Lemma core_eval X v (c0p c0n hp hn c1p c1n c2p c2n zp zn : Z) :
    0 <= c0p < 2 ^ 256 -> 0 <= c0n < 2 ^ 256 -> 0 <= hp < 2 ^ 256 -> 0 <= hn < 2 ^ 256 ->
    0 <= c1p < 2 ^ 256 -> 0 <= c1n < 2 ^ 256 -> 0 <= c2p < 2 ^ 256 -> 0 <= c2n < 2 ^ 256 ->
    0 <= zp < 2 ^ 256 -> 0 <= zn < 2 ^ 256 ->
    eval w X v =
      Some (VPair (VPair (VPair (VPair (VPair (encode 8 c0p) (encode 8 c0n)) (VPair (encode 8 hp) (encode 8 hn)))
                                (VPair (encode 8 c1p) (encode 8 c1n))) (VPair (encode 8 c2p) (encode 8 c2n)))
                  (VPair (encode 8 zp) (encode 8 zn))) ->
    let R := reduce2_lanes c0p c0n hp hn c1p c1n c2p c2n zp zn in
    eval w (Comp (Comp (Comp (Comp X s1_t) s2_t) s3_t) s4_t) v = Some (VPair (encode 8 (fst R)) (encode 8 (snd R))).
  Proof.
    intros. subst R.
    stage Hs1 s1_t (VPair (VPair (VPair (VPair (VPair (encode 8 c0p) (encode 8 c0n)) (VPair (encode 8 hp) (encode 8 hn)))
                               (VPair (encode 8 c1p) (encode 8 c1n))) (VPair (encode 8 c2p) (encode 8 c2n)))
                    (VPair (encode 8 zp) (encode 8 zn))).
    let V := out_of Hs1 in stage Hs2 s2_t V.
    let V := out_of Hs2 in stage Hs3 s3_t V.
    let V := out_of Hs3 in stage Hs4 s4_t V.
    eapply eval_comp_chain;
      [eapply eval_comp_chain; [eapply eval_comp_chain; [eapply eval_comp_chain; [eassumption | exact Hs1] | exact Hs2]
                               | exact Hs3] |].
    rewrite Hs4. unfold reduce2_lanes, fadd, fmul, sadd, smul, sneg. cbn [fst snd]. reflexivity.
  Qed.

  (** The lanes of the five products: the columns c0 = a0 bL + OFF0, h = a0 bH, c1 = a0 b1 + a1 b0, c2 = a1 b1. *)
  Lemma lanes_eval a0 a1 b0 b1 :
    0 <= a0 < 2 ^ 256 -> 0 <= a1 < 2 ^ 256 -> 0 <= b0 < 2 ^ 256 -> 0 <= b1 < 2 ^ 256 ->
    0 <= (b0 / modulus 7) mod 2 ^ 128 < 2 ^ 256 ->
    eval w lanes_t
      (VPair (VPair (VPair (VPair (encode 8 a0) (encode 8 (b0 mod 2 ^ 128)))
                           (VPair (encode 8 a0) (encode 8 ((b0 / modulus 7) mod 2 ^ 128))))
                    (VPair (encode 8 a0) (encode 8 b1)))
             (VPair (VPair (encode 8 a1) (encode 8 b0)) (VPair (encode 8 a1) (encode 8 b1)))) =
    Some (lanes_val (a0 * (b0 mod 2 ^ 128) + OFF0) (a0 * ((b0 / modulus 7) mod 2 ^ 128)) (a0 * b1 + a1 * b0) (a1 * b1)).
  Proof.
    intros. pose proof ps_pos. pose proof ns_pos. open_t lanes_t. unf_all. sym_eval. unfold lanes_val.
    rewrite (Z.add_mod (a0 * (b0 mod 2 ^ 128)) OFF0 p_s), (Z.add_mod (a0 * (b0 mod 2 ^ 128)) OFF0 n_s),
      OFF0_p, OFF0_n, (Z.add_mod (a0 * b1) (a1 * b0) p_s), (Z.add_mod (a0 * b1) (a1 * b0) n_s) by lia.
    reflexivity.
  Qed.

  (** The lanes of z = sum(plus) − sum(minus) + nz: here E − E, so 0. *)
  Lemma zl_eval v : eval w zl_t v = Some (VPair (encode 8 0) (encode 8 0)).
  Proof. open_t zl_t. unf_all. vm_compute. reflexivity. Qed.

  (** The zero flag. *)
  Lemma zf_eval Z0 Z1 :
    0 <= Z0 < 2 ^ 256 -> 0 <= Z1 < 2 ^ 256 ->
    eval w zf_t (VPair (encode 8 Z0) (encode 8 Z1)) = Some (bit (zero_flag (Z0, Z1))).
  Proof. intros. open_t zf_t. unf_all. sym_eval. reflexivity. Qed.

  Lemma vf_eval b : eval w vf_t (bit b) = if b then Some VUnit else None.
  Proof. open_t vf_t. cbn [eval]. apply verify_bit. Qed.

  (** The product check accepts exactly when the reduced Z is 0 or q. *)
  Lemma n86_eval a0 a1 b0 b1 :
    0 <= a0 < 2 ^ 256 -> 0 <= a1 < 2 ^ 256 -> 0 <= b0 < 2 ^ 256 -> 0 <= b1 < 2 ^ 256 ->
    eval w n86 (input a0 a1 b0 b1) =
    if zero_flag (reduce2 (a0 * (b0 mod 2 ^ 128) + OFF0) (a0 * ((b0 / modulus 7) mod 2 ^ 128))
                          (a0 * b1 + a1 * b0) (a1 * b1) 0)
    then Some VUnit else None.
  Proof.
    intros Ha0 Ha1 Hb0 Hb1. assert (HbH : 0 <= (b0 / modulus 7) mod 2 ^ 128 < 2 ^ 256)
      by (pose proof (Z.mod_pos_bound (b0 / modulus 7) (2 ^ 128) ltac:(lia)); lia).
    set (C0 := a0 * (b0 mod 2 ^ 128) + OFF0). set (CH := a0 * ((b0 / modulus 7) mod 2 ^ 128)).
    set (C1 := a0 * b1 + a1 * b0). set (C2 := a1 * b1).
    assert (HS0 : eval w (Pair (Comp tree_t lanes_t) zl_t) (input a0 a1 b0 b1) =
                  Some (VPair (lanes_val C0 CH C1 C2) (VPair (encode 8 0) (encode 8 0)))).
    { cbn [eval]. rewrite tree_eval. cbv beta iota. rewrite lanes_eval by assumption. rewrite zl_eval. reflexivity. }
    unfold lanes_val in HS0.
    pose proof (core_eval _ _ _ _ _ _ _ _ _ _ 0 0 (mod_p_s_word C0) (mod_n_s_word C0) (mod_p_s_word CH)
                  (mod_n_s_word CH) (mod_p_s_word C1) (mod_n_s_word C1) (mod_p_s_word C2) (mod_n_s_word C2)
                  ltac:(lia) ltac:(lia) HS0) as H4.
    cbv zeta in H4.
    destruct (reduce2_lanes_range (C0 mod p_s) (C0 mod n_s) (CH mod p_s) (CH mod n_s) (C1 mod p_s) (C1 mod n_s)
                (C2 mod p_s) (C2 mod n_s) 0 0) as [HZ0 HZ1].
    rewrite n86_parts. rewrite (eval_comp_eq w _ vf_t _ (bit (zero_flag (reduce2 C0 CH C1 C2 0)))).
    - apply vf_eval.
    - rewrite (eval_comp_eq w _ zf_t _ _ H4). rewrite zf_eval by assumption.
      rewrite <- surjective_pairing. reflexivity.
  Qed.
  (** The 2^384 checks of a and of b. *)
  Lemma n71_eval a0 a1 b0 b1 :
    0 <= a1 < 2 ^ 256 -> eval w n71 (input a0 a1 b0 b1) = if a1 <? 2 ^ 128 then Some VUnit else None.
  Proof.
    intros Ha1. unfold n71, n70, n68, n69, input, elem.
    rewrite (encode_S 7 a1), (encode_S 6 (a1 / modulus 7)). cbn [eval].
    rewrite !is_zero_64_any, and_1_bits, verify_bit, topz_bits by assumption. reflexivity.
  Qed.

  Lemma n75_eval a0 a1 b0 b1 :
    0 <= b1 < 2 ^ 256 -> eval w n75 (input a0 a1 b0 b1) = if b1 <? 2 ^ 128 then Some VUnit else None.
  Proof.
    intros Hb1. unfold n75, n74, n72, n73, input, elem.
    rewrite (encode_S 7 b1), (encode_S 6 (b1 / modulus 7)). cbn [eval].
    rewrite !is_zero_64_any, and_1_bits, verify_bit, topz_bits by assumption. reflexivity.
  Qed.

  (** If [fe_multiply] ran, its operands were words. *)
  Lemma fe_mul_inv x y r :
    jet_sem FeMultiply (VPair x y) = Some r ->
    exists X Y, 0 <= X < 2 ^ 256 /\ 0 <= Y < 2 ^ 256 /\ x = encode 8 X /\ y = encode 8 Y.
  Proof.
    cbn [jet_sem]. unfold word_op2. intros H.
    destruct (decode 8 x) as [X|] eqn:EX, (decode 8 y) as [Y|] eqn:EY; try discriminate H.
    pose proof (decode_range _ _ _ EX). pose proof (decode_range _ _ _ EY). rewrite modulus_8 in *.
    exists X, Y. split; [lia|]. split; [lia|].
    split; symmetry; apply encode_decode; assumption.
  Qed.

  (** Whatever the product check accepts is two elements of two words: the products a1 b0 and a0 b1 ([n7])
      read all four. *)
  Lemma body_input v r : eval w n86 v = Some r ->
    exists a0 a1 b0 b1, v = input a0 a1 b0 b1 /\
      0 <= a0 < 2 ^ 256 /\ 0 <= a1 < 2 ^ 256 /\ 0 <= b0 < 2 ^ 256 /\ 0 <= b1 < 2 ^ 256.
  Proof.
    rewrite n86_parts. intros H.
    do 6 (apply eval_comp_some in H; destruct H as (? & H & _)).
    apply eval_pair_some in H as (c1 & c2 & H & _ & _).
    apply eval_comp_some in H as (T & Ht & Hl).
    change tree_t with (ltac:(let x := eval cbv delta [tree_t parts n86] beta iota in tree_t in exact x)) in Ht.
    unfold k2 in Ht.
    destruct v as [| | | va vb]; [cbn [eval] in Ht; discriminate Ht .. |].
    destruct va as [| | | u0 u1]; [cbn [eval] in Ht; discriminate Ht .. |].
    destruct vb as [| | | t0 t1]; [cbn [eval] in Ht; discriminate Ht .. |].
    destruct t0 as [| | | t0h t0l]; [cbn [eval] in Ht; discriminate Ht .. |].
    cbn [eval] in Ht. injection Ht as <-.
    change lanes_t with (ltac:(let x := eval cbv delta [lanes_t parts n86] beta iota in lanes_t in exact x)) in Hl.
    apply eval_pair_some in Hl as (d1 & d2 & Hl & _ & _).
    apply eval_pair_some in Hl as (e1 & e2 & _ & Hl & _).
    apply eval_pair_some in Hl as (f1 & f2 & Hl & _ & _).
    unfold n7 in Hl. apply eval_comp_some in Hl as (g & Hl & _).
    apply eval_pair_some in Hl as (g1 & g2 & HA & HB & _).
    cbn [eval] in HA, HB.
    destruct (fe_mul_inv _ _ _ HA) as (A0 & B1 & HA0 & HB1 & -> & ->).
    destruct (fe_mul_inv _ _ _ HB) as (A1 & B0 & HA1 & HB0 & -> & EB0).
    exists A0, A1, B0, B1. split; [|lia]. unfold input, elem. rewrite <- EB0. reflexivity.
  Qed.
End Eval.

(** ** What the zero flag says *)

(** (a b + OFF0) R^-1 = a b R^-1 − E in F_q. *)
Lemma off0_shift X : ((X + OFF0) * R_inv) mod q = (X * R_inv - (E0 + E1 * p_s)) mod q.
Proof.
  pose proof q_pos as Hq. destruct OFF0_bounds as [_ Hoff].
  apply Z.mod_divide in Hoff; [|lia]. destruct Hoff as [k Hk].
  set (E := E0 + E1 * p_s) in *.
  replace ((X + OFF0) * R_inv) with (X * R_inv - E * R_inv * (p_s * p_s) + (k * R_inv) * q) by nia.
  rewrite Z.mod_add by lia.
  rewrite Zminus_mod, Rinv_cancel, <- Zminus_mod. reflexivity.
Qed.

(** Z, the two words, is 0 or q exactly when it is 0 mod q, below 2q. *)
Lemma zero_flag_words Z0 Z1 :
  0 <= Z0 < p_s -> 0 <= Z1 -> Z0 + Z1 * p_s < 2 * q ->
  zero_flag (Z0, Z1) = true <-> (Z0 + Z1 * p_s) mod q = 0.
Proof.
  intros H0 H1 Hb. pose proof ps_pos. pose proof q_pos.
  assert (Hq0 : q mod p_s = Q0) by (vm_compute; reflexivity).
  assert (Hq1 : q / p_s = Q1) by (vm_compute; reflexivity).
  assert (HZ1 : 0 <= Z1 * p_s) by (apply Z.mul_nonneg_nonneg; lia).
  unfold zero_flag. cbn [fst snd]. rewrite orb_true_iff, !andb_true_iff, !Z.eqb_eq. split.
  - intros [[-> ->] | [-> ->]].
    + reflexivity.
    + rewrite <- q_split. apply Z.mod_same. lia.
  - intros Hm. apply Z.mod_divide in Hm; [|lia]. destruct Hm as [k Hk].
    assert (Hk01 : k = 0 \/ k = 1) by nia.
    destruct Hk01 as [-> | ->].
    + left. assert (Z1 * p_s = 0) by lia. apply Z.mul_eq_0 in H3. lia.
    + right. rewrite Z.mul_1_l in Hk.
      assert (Ed : Z1 = q / p_s) by (apply (Z.div_unique_pos q p_s Z1 Z0); lia).
      assert (Em : Z0 = q mod p_s) by (apply (Z.mod_unique_pos q p_s Z1 Z0); lia).
      lia.
Qed.

(** The product check's flag: a b R^-1 = E in F_q, that is fe(a) fe(b) = fe(E). *)
Theorem zero_flag_spec a0 a1 b0 b1 :
  0 <= a0 < 2 ^ 256 -> 0 <= a1 < 2 ^ 128 -> 0 <= b0 < 2 ^ 256 -> 0 <= b1 < 2 ^ 128 ->
  zero_flag (reduce2 (a0 * (b0 mod 2 ^ 128) + OFF0) (a0 * ((b0 / modulus 7) mod 2 ^ 128))
                     (a0 * b1 + a1 * b0) (a1 * b1) 0) = true
  <-> (fe2 a0 a1 * fe2 b0 b1) mod q = fe2 E0 E1.
Proof.
  intros Ha0 Ha1 Hb0 Hb1. pose proof ps_pos. pose proof ns_pos. pose proof q_pos.
  change (modulus 7) with (2 ^ 128).
  assert (HbH : (b0 / 2 ^ 128) mod 2 ^ 128 = b0 / 2 ^ 128)
    by (apply Z.mod_small; split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia).
  rewrite HbH.
  pose proof (Z.div_mod b0 (2 ^ 128) ltac:(lia)) as Hb0s. pose proof (Z.mod_pos_bound b0 (2 ^ 128) ltac:(lia)).
  assert (HbHb : 0 <= b0 / 2 ^ 128 < 2 ^ 128) by (split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia).
  set (bL := b0 mod 2 ^ 128) in *. set (bH := b0 / 2 ^ 128) in *.
  destruct OFF0_bounds as [HO _].
  set (C0 := a0 * bL + OFF0). set (CH := a0 * bH). set (C1 := a0 * b1 + a1 * b0). set (C2 := a1 * b1).
  assert (HC0 : 0 <= C0 <= C0max) by (unfold C0, C0max; nia).
  assert (HCH : 0 <= CH <= CHmax) by (unfold CH, CHmax; nia).
  assert (HC1 : 0 <= C1 <= C1max) by (unfold C1, C1max; nia).
  assert (HC2 : 0 <= C2 <= C2max) by (unfold C2, C2max; nia).
  destruct plan_bounds as (HTM & HT2M & HZM & H2q & HCHm).
  pose proof Q0_bounds. pose proof Q1_bounds.
  assert (HT : red_tmax C0 CH <= TM).
  { unfold red_tmax, TM. apply Z.div_le_mono; [lia|].
    pose proof (Z.mod_pos_bound CH p_s ltac:(lia)). unfold K128. nia. }
  assert (HT2 : red_t2max C0 CH C1 <= T2M).
  { unfold red_t2max, T2M. apply Z.div_le_mono; [lia|].
    assert (CH / p_s <= CHmax / p_s) by (apply Z.div_le_mono; lia). unfold K128. nia. }
  assert (HZ : red_zmax C0 CH C1 C2 0 <= ZM) by (unfold red_zmax, ZM; lia).
  assert (HCHr : 0 <= CH < CRT_RANGE) by lia.
  pose proof (reduce2_words C0 CH C1 C2 0 ltac:(lia) HCHr ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(lia) ltac:(lia) ltac:(lia)) as (HZ0 & HZ1 & HZb).
  pose proof (reduce2_mod_q C0 CH C1 C2 0 ltac:(lia) HCHr ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(lia) ltac:(lia) ltac:(lia)) as Hmod.
  cbv zeta in HZ0, HZ1, HZb, Hmod.
  rewrite (surjective_pairing (reduce2 C0 CH C1 C2 0)), zero_flag_words by lia.
  rewrite Hmod, Z.add_0_r.
  replace (C0 + K128 * CH + p_s * C1 + p_s * p_s * C2) with ((a0 + a1 * p_s) * (b0 + b1 * p_s) + OFF0)
    by (unfold C0, CH, C1, C2, K128; rewrite Hb0s; ring).
  rewrite off0_shift, <- mod_eq_sub.
  unfold fe2. rewrite <- Z.mul_mod by lia.
  replace ((a0 + a1 * p_s) * R_inv * ((b0 + b1 * p_s) * R_inv))
    with ((a0 + a1 * p_s) * (b0 + b1 * p_s) * R_inv * R_inv) by ring.
  split; intros Hx.
  - rewrite <- Z.mul_mod_idemp_l, Hx, Z.mul_mod_idemp_l by lia. reflexivity.
  - apply mulR_inj. exact Hx.
Qed.

(** ** The theorem *)

Theorem fp_mul_correct (w : env) :
  eval w main VUnit = Some VUnit <->
  exists a0 a1 b0 b1, w "w_in"%string = Some (input a0 a1 b0 b1) /\
    0 <= a0 < 2 ^ 256 /\ 0 <= a1 < 2 ^ 128 /\ 0 <= b0 < 2 ^ 256 /\ 0 <= b1 < 2 ^ 128 /\
    (fe2 a0 a1 * fe2 b0 b1) mod q = fe2 E0 E1.
Proof.
  unfold main, w_in. cbn [eval]. destruct (w "w_in"%string) as [v|] eqn:Ew.
  2: { split; [intros H; discriminate H | intros (? & ? & ? & ? & H & _); discriminate H]. }
  split.
  - intros H. destruct (eval w n86 v) as [r|] eqn:E86.
    2: { destruct (eval w n71 v), (eval w n75 v); discriminate H. }
    destruct (body_input w v r E86) as (a0 & a1 & b0 & b1 & -> & Ha0 & Ha1 & Hb0 & Hb1).
    rewrite n71_eval, n75_eval in H by assumption. rewrite n86_eval in E86 by assumption.
    destruct (a1 <? 2 ^ 128) eqn:E1; [|discriminate H]. destruct (b1 <? 2 ^ 128) eqn:E2; [|discriminate H].
    apply Z.ltb_lt in E1, E2.
    destruct (zero_flag _) eqn:Ez in E86; [|discriminate E86].
    exists a0, a1, b0, b1. repeat split; try lia. apply zero_flag_spec; assumption || lia.
  - intros (a0 & a1 & b0 & b1 & Hv & Ha0 & Ha1 & Hb0 & Hb1 & Hp). injection Hv as Hv. subst v.
    rewrite n71_eval, n75_eval, n86_eval by lia.
    replace (a1 <? 2 ^ 128) with true by (symmetry; apply Z.ltb_lt; lia).
    replace (b1 <? 2 ^ 128) with true by (symmetry; apply Z.ltb_lt; lia).
    rewrite (proj2 (zero_flag_spec a0 a1 b0 b1 Ha0 Ha1 Hb0 Hb1) Hp). reflexivity.
Qed.

(** ** The witness [tools/fp_mul.py] uses is accepted *)

Definition a0w : Z := 0x6f08b76f8ff77e3d7fd75fd99ca8e93a424be8010c710039d259678a40a176ad.
Definition a1w : Z := 0x14e55f0fb428bcae3169c3258dd6cf8e.
Definition b0w : Z := 0x8cd357a8ad6ca4c707fae77f14aa66cf4325367036588872d8249e2c507a1ade.
Definition b1w : Z := 0xe75ab29ecb8dad8bb657b0f09c2acfa.

Definition w0 : env := fun n => if String.eqb n "w_in" then Some (input a0w a1w b0w b1w) else None.

Example fp_mul_accepts_w0 : eval w0 main VUnit = Some VUnit.
Proof. vm_compute. reflexivity. Qed.

(** and the theorem says why: its elements multiply to E. *)
Example fp_mul_w0_product : (fe2 a0w a1w * fe2 b0w b1w) mod q = fe2 E0 E1.
Proof. vm_compute. reflexivity. Qed.
