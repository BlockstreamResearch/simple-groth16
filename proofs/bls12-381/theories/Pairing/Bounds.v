(** * The generator's bounds ([bls12_381/pairing.py])

    Copied from groth16-bn254/theories/Pairing/Bounds.v (commit a0290b7).  Changed: an element is two words, so a
    bound is a pair (b0, b1), inclusive, for its first and second word ([fp.W]'s b0, b1); the BN254 bounds (F_HI,
    one word each) are replaced by [pairing.py]'s [folded], [KB], [GB], [R2B], [TOP], [RAW] and [B_STATE].

    [folded k h] = (k FOLD0, h (FOLD1 + 2 K128)): k times a folded first word ([fp.Field.FOLD0]), h times what a
    fold adds to the second word.  The loop state's bounds [B_STATE] are a fixed point of the step functions; the
    proofs check that each step function keeps them (the generator's own check is [PairingCheck.fits]). *)

From Stdlib Require Import ZArith List.
Import ListNotations.
From Common Require Import Simplicity.Jets.
From BLS12381 Require Import Arith.Constants.
Open Scope Z_scope.

Definition folded (k h : Z) : Z * Z := (k * FOLD0, h * (FOLD1 + 2 * K128)).

(** A witness element or a constant: any first word, a second word below 2^128 ([PairingCheck.U]). *)
Definition TOP : Z := 2 ^ 128 - 1.
Definition WORD_MAX : Z := 2 ^ 256 - 1.
Definition UB : Z * Z := (WORD_MAX, TOP).

(** A run value; a factor g given to a step, and a(z) ± z; the combiner r2 (one word below 2^128). *)
Definition KB : Z * Z := folded 1 2.
Definition GB : Z * Z := folded 3 4.
Definition R2B : Z * Z := (2 ^ 128 - 1, 0).

(** A value left as its reduction gives it: any first word below ρ ([pairing.RAW]). *)
Definition RAW (h : Z) : Z * Z := (p_s - 1, snd (folded 1 h)).

(** The loop state's bounds ([pairing.B_STATE]). *)
Definition bD : Z * Z := GB.
Definition bfe : Z * Z := KB.
Definition bfo : Z * Z := KB.
Definition bse : Z * Z := RAW 8.
Definition bx : Z * Z := folded 1 3.
Definition by_ : Z * Z := folded 1 3.
Definition bso : Z * Z := RAW 2.
Definition bqz : Z * Z := KB.

(** The generator's values, by computation. *)
Lemma bounds_values :
  KB = (0x13ba5c279c2895fb398695088590438cb20a2bf36c75d4750eaddb729e7268d3, 0x1370a2a31223f0eb9c986b9437f4ee9fe4) /\
  GB = (0x3b2f1476d479c1f1ac93bf1990b0caa6161e83da45617d5f2c099257db573a79, 0x26e145462447e1d73930d7286fe9dd3fc8) /\
  bse = (0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2e, 0x4dc28a8c488fc3ae7261ae50dfd3ba7f90) /\
  bx = (0x13ba5c279c2895fb398695088590438cb20a2bf36c75d4750eaddb729e7268d3, 0x1d28f3f49b35e9616ae4a15e53ef65efd6) /\
  bso = (0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2e, 0x1370a2a31223f0eb9c986b9437f4ee9fe4).
Proof. repeat split; vm_compute; reflexivity. Qed.

(** Every bound is a pair of words. *)
Lemma bounds_words :
  forall b, In b [KB; GB; R2B; UB; bse; bx; bso] -> 0 <= fst b < 2 ^ 256 /\ 0 <= snd b < 2 ^ 256.
Proof. intros b Hb. repeat (destruct Hb as [<- | Hb]; [split; split; vm_compute; congruence |]). destruct Hb. Qed.
