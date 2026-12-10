(** * The jets, and what they compute (level 0: assumed)

    A jet is a primitive that the node runs as C code.  Each [jet_sem] case below is what
    Simplicity's specification of that jet says it computes (Haskell [Simplicity.Programs.*],
    C [jets_secp256k1.c], [jets.c]).  These definitions are assumptions of every proof: they are
    checked against the real jets by running programs (see [README.md]), not proven.

    Only the jets the translated programs use are here, and [tools/simpl2rocq.py] refuses any
    other.  The SHA-256 jets are in [Sha256.v].

    [sig_all_hash] (ONE -> TWO^256) reads the transaction, so it is not a constructor here: on its only
    input it gives one word, the transaction's hash, so [simpl2rocq.py] writes it as [Const 8 sighash]
    inside a section with [Variable sighash : Z].  A program that uses it is a function of the hash, and
    a theorem about it holds for every transaction. *)

From Stdlib Require Import ZArith Bool Lia.
From Common Require Import Simplicity.Value Simplicity.Sha256.
Open Scope Z_scope.

Inductive jet : Type :=
| FeAdd | FeMultiply | FeNegate | FeSquare
| ScalarAdd | ScalarMultiply | ScalarSquare
| Eq64 | Eq256 | Lt64
| And1 | Or1 | Complement1
| Verify
| Sha256Ctx8Init
| Sha256Ctx8Add (n : nat)  (* sha_256_ctx_8_add_(2^n): adds 2^n bytes *)
| Sha256Ctx8Finalize
| Sha256Block              (* sha_256_block: TWO^256 × TWO^512 -> TWO^256, one compression *)
| ScalarNegate | ScalarIsZero | FeIsZero
| IsZero64 | And8
| Sha256Iv.                (* sha_256_iv: ONE -> TWO^256, SHA-256's initial midstate *)

(** The secp256k1 field prime and group order: the moduli of the [fe_*] and [scalar_*] jets. *)
Definition p_s : Z := 2 ^ 256 - 2 ^ 32 - 977.
Definition n_s : Z := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141.

(** A jet on one word, or on a pair of words, of level k. *)
Definition word_op1 (k : nat) (f : Z -> value) (v : value) : option value :=
  match decode k v with
  | Some a => Some (f a)
  | None => None
  end.

Definition word_op2 (k : nat) (f : Z -> Z -> value) (v : value) : option value :=
  match v with
  | VPair x y =>
      match decode k x, decode k y with
      | Some a, Some b => Some (f a b)
      | _, _ => None
      end
  | _ => None
  end.

(** A field or scalar jet reads any 256-bit word, reduces it, and writes a reduced result:
    [fe_multiply a b = a b mod p_s] for every a, b below 2^256. *)
Definition jet_sem (j : jet) : value -> option value :=
  match j with
  | FeAdd => word_op2 8 (fun a b => encode 8 ((a + b) mod p_s))
  | FeMultiply => word_op2 8 (fun a b => encode 8 ((a * b) mod p_s))
  | FeNegate => word_op1 8 (fun a => encode 8 ((- a) mod p_s))
  | FeSquare => word_op1 8 (fun a => encode 8 ((a * a) mod p_s))
  | ScalarAdd => word_op2 8 (fun a b => encode 8 ((a + b) mod n_s))
  | ScalarMultiply => word_op2 8 (fun a b => encode 8 ((a * b) mod n_s))
  | ScalarSquare => word_op1 8 (fun a => encode 8 ((a * a) mod n_s))
  | Eq64 => word_op2 6 (fun a b => bit (a =? b))
  | Eq256 => word_op2 8 (fun a b => bit (a =? b))
  | Lt64 => word_op2 6 (fun a b => bit (a <? b))
  | And1 => word_op2 0 (fun a b => bit ((a =? 1) && (b =? 1)))
  | Or1 => word_op2 0 (fun a b => bit ((a =? 1) || (b =? 1)))
  | Complement1 => word_op1 0 (fun a => bit (a =? 0))
  (* verify : 2 -> 1 fails on 0: the only jet here that can fail *)
  | Verify => fun v => match v with VInr VUnit => Some VUnit | _ => None end
  | Sha256Ctx8Init => sha_init
  | Sha256Ctx8Add n => sha_add n
  | Sha256Ctx8Finalize => sha_finalize
  | Sha256Block => fun v =>
      match v with
      | VPair hv bv => match decode 8 hv, decode 9 bv with Some h, Some b => Some (encode 8 (compress h b)) | _, _ => None end
      | _ => None
      end
  | ScalarNegate => word_op1 8 (fun a => encode 8 ((- a) mod n_s))
  | ScalarIsZero => word_op1 8 (fun a => bit (a mod n_s =? 0))
  | FeIsZero => word_op1 8 (fun a => bit (a mod p_s =? 0))
  | IsZero64 => word_op1 6 (fun a => bit (a =? 0))
  | And8 => word_op2 3 (fun a b => encode 3 (Z.land a b))
  | Sha256Iv => fun v => match v with VUnit => Some (encode 8 IV) | _ => None end
  end.

(** ** The jets on words *)

Lemma p_s_bounds : 0 < p_s < 2 ^ 256.
Proof. split; reflexivity. Qed.

Lemma n_s_bounds : 0 < n_s < 2 ^ 256.
Proof. split; reflexivity. Qed.

Section Words.
  Variables x y : Z.
  Hypothesis Hx : 0 <= x < 2 ^ 256.
  Hypothesis Hy : 0 <= y < 2 ^ 256.

  Let w2 f : word_op2 8 f (VPair (encode 8 x) (encode 8 y)) = Some (f x y).
  Proof. unfold word_op2. rewrite !decode_encode_small by (rewrite modulus_8; lia). reflexivity. Qed.

  Let w1 f : word_op1 8 f (encode 8 x) = Some (f x).
  Proof. unfold word_op1. rewrite decode_encode_small by (rewrite modulus_8; lia). reflexivity. Qed.

  Lemma fe_multiply_words :
    jet_sem FeMultiply (VPair (encode 8 x) (encode 8 y)) = Some (encode 8 ((x * y) mod p_s)).
  Proof. apply w2. Qed.

  Lemma fe_add_words :
    jet_sem FeAdd (VPair (encode 8 x) (encode 8 y)) = Some (encode 8 ((x + y) mod p_s)).
  Proof. apply w2. Qed.

  Lemma fe_negate_word : jet_sem FeNegate (encode 8 x) = Some (encode 8 ((- x) mod p_s)).
  Proof. apply w1. Qed.

  Lemma fe_square_word : jet_sem FeSquare (encode 8 x) = Some (encode 8 ((x * x) mod p_s)).
  Proof. apply w1. Qed.

  Lemma scalar_multiply_words :
    jet_sem ScalarMultiply (VPair (encode 8 x) (encode 8 y)) = Some (encode 8 ((x * y) mod n_s)).
  Proof. apply w2. Qed.

  Lemma scalar_add_words :
    jet_sem ScalarAdd (VPair (encode 8 x) (encode 8 y)) = Some (encode 8 ((x + y) mod n_s)).
  Proof. apply w2. Qed.

  Lemma scalar_square_word : jet_sem ScalarSquare (encode 8 x) = Some (encode 8 ((x * x) mod n_s)).
  Proof. apply w1. Qed.

  Lemma eq_256_words : jet_sem Eq256 (VPair (encode 8 x) (encode 8 y)) = Some (bit (x =? y)).
  Proof. apply w2. Qed.

  Lemma scalar_negate_word : jet_sem ScalarNegate (encode 8 x) = Some (encode 8 ((- x) mod n_s)).
  Proof. apply w1. Qed.

  Lemma scalar_is_zero_word : jet_sem ScalarIsZero (encode 8 x) = Some (bit (x mod n_s =? 0)).
  Proof. apply w1. Qed.

  Lemma fe_is_zero_word : jet_sem FeIsZero (encode 8 x) = Some (bit (x mod p_s =? 0)).
  Proof. apply w1. Qed.
End Words.

Lemma is_zero_64_word x : 0 <= x < 2 ^ 64 -> jet_sem IsZero64 (encode 6 x) = Some (bit (x =? 0)).
Proof.
  intros Hx. cbn [jet_sem]. unfold word_op1. rewrite decode_encode_small by (cbn; lia). reflexivity.
Qed.

Lemma and_8_words x y :
  0 <= x < 2 ^ 8 -> 0 <= y < 2 ^ 8 ->
  jet_sem And8 (VPair (encode 3 x) (encode 3 y)) = Some (encode 3 (Z.land x y)).
Proof.
  intros Hx Hy. cbn [jet_sem]. unfold word_op2. rewrite !decode_encode_small by (cbn; lia). reflexivity.
Qed.

Lemma sha_256_iv_unit : jet_sem Sha256Iv VUnit = Some (encode 8 IV).
Proof. reflexivity. Qed.

(** ** The jets on bits *)

Lemma or_1_bits b c : jet_sem Or1 (VPair (bit b) (bit c)) = Some (bit (b || c)).
Proof. destruct b, c; reflexivity. Qed.

Lemma and_1_bits b c : jet_sem And1 (VPair (bit b) (bit c)) = Some (bit (b && c)).
Proof. destruct b, c; reflexivity. Qed.

Lemma complement_1_bit b : jet_sem Complement1 (bit b) = Some (bit (negb b)).
Proof. destruct b; reflexivity. Qed.

Lemma verify_bit b : jet_sem Verify (bit b) = if b then Some VUnit else None.
Proof. destruct b; reflexivity. Qed.
