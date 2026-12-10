(** * Pilot: one BLS12-381 field product of the generator is correct, for every witness (A4, in progress)

    Copied from groth16-bn254/theories/Examples/FpMulCorrect.v (commit a0290b7).  Changed: the program is
    written by [tools/fp_mul.py] with [fp.py]'s two-word blocks ([Generated/FpMul.v]); an element is two words;
    the product is checked by a reduction without fold and the zero check, not by a word comparison.

    The witness w_in is two elements a = (a0, a1), b = (b0, b1).  The program ([main]) checks a1, b1 < 2^128
    ([n71], [n75]: the 2^384 checks), and that a b R^-1 − E ≡ 0 (mod q) ([n86]): the five word products of a b
    (b0 cut in its halves bL, bH), the CRT lanes of the columns c0 = a0 bL + OFF0, h = a0 bH, c1 = a0 b1 + a1 b0,
    c2 = a1 b1 and of z = 0 (E subtracted, OFF0 ≡ −ρ² E), the two Montgomery steps, and Z compared with 0 and q.

    So far: n86's stages ([n86_parts]), the tree of products ([tree_eval]), and [core_eval]: on any ten lane
    words, the reduction's stages compute [reduce2_lanes] (by conversion, after evaluating the jets).  Next: the
    lanes are the columns' residues, the zero flag, and the theorem in both directions. *)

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

  (** The reduction's stages compute [reduce2_lanes], on any lanes. *)
  Lemma core_eval (c0p c0n hp hn c1p c1n c2p c2n zp zn : Z) :
    0 <= c0p < 2 ^ 256 -> 0 <= c0n < 2 ^ 256 -> 0 <= hp < 2 ^ 256 -> 0 <= hn < 2 ^ 256 ->
    0 <= c1p < 2 ^ 256 -> 0 <= c1n < 2 ^ 256 -> 0 <= c2p < 2 ^ 256 -> 0 <= c2n < 2 ^ 256 ->
    0 <= zp < 2 ^ 256 -> 0 <= zn < 2 ^ 256 ->
    let V0 := VPair (VPair (VPair (VPair (VPair (encode 8 c0p) (encode 8 c0n)) (VPair (encode 8 hp) (encode 8 hn)))
                               (VPair (encode 8 c1p) (encode 8 c1n))) (VPair (encode 8 c2p) (encode 8 c2n)))
                    (VPair (encode 8 zp) (encode 8 zn)) in
    let R := reduce2_lanes c0p c0n hp hn c1p c1n c2p c2n zp zn in
    match eval w s1_t V0 with
    | Some V1 => match eval w s2_t V1 with
                 | Some V2 => match eval w s3_t V2 with
                              | Some V3 => eval w s4_t V3
                              | None => None end
                 | None => None end
    | None => None
    end = Some (VPair (encode 8 (fst R)) (encode 8 (snd R))).
  Proof.
    intros. subst V0 R.
    stage E1 s1_t (VPair (VPair (VPair (VPair (VPair (encode 8 c0p) (encode 8 c0n)) (VPair (encode 8 hp) (encode 8 hn)))
                               (VPair (encode 8 c1p) (encode 8 c1n))) (VPair (encode 8 c2p) (encode 8 c2n)))
                    (VPair (encode 8 zp) (encode 8 zn))).
    rewrite E1. let V := out_of E1 in stage E2 s2_t V.
    rewrite E2. let V := out_of E2 in stage E3 s3_t V.
    rewrite E3. let V := out_of E3 in stage E4 s4_t V.
    rewrite E4. clear E1 E2 E3 E4.
    unfold reduce2_lanes, fadd, fmul, sadd, smul, sneg. cbn [fst snd]. reflexivity.
  Qed.
End Eval.
