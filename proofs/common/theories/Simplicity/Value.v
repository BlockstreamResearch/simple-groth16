(** * Simplicity values and words

    A Simplicity value is the unit, a left or a right injection, or a pair: the values of the
    types [1], [A + B] and [A × B].  A word of 2^k bits is a value of the type 2^(2^k): a bit
    (k = 0) is a value of [1 + 1] (left is 0, right is 1), and a longer word is the pair of its
    high and its low half, as Simplicity writes words (big-endian).

    [encode k x] is the word of x modulo 2^(2^k), and [decode k] reads a word back.  They
    split and join words with shifts, which Rocq computes much faster than divisions (programs
    are also run inside Rocq); [encode_S] and [decode_S] state them with divisions. *)

From Stdlib Require Import ZArith Lia.
Open Scope Z_scope.

Inductive value : Type :=
| VUnit : value
| VInl : value -> value
| VInr : value -> value
| VPair : value -> value -> value.

(** The bits of a word of level k, and the number of words of level k. *)
Definition bits (k : nat) : Z := 2 ^ Z.of_nat k.
Definition modulus (k : nat) : Z := 2 ^ bits k.

Definition bit (b : bool) : value := if b then VInr VUnit else VInl VUnit.

Fixpoint encode (k : nat) (x : Z) : value :=
  match k with
  | O => bit (Z.odd x)
  | S k' => VPair (encode k' (Z.shiftr x (bits k'))) (encode k' x)
  end.

Fixpoint decode (k : nat) (v : value) : option Z :=
  match k with
  | O => match v with
         | VInl VUnit => Some 0
         | VInr VUnit => Some 1
         | _ => None
         end
  | S k' => match v with
            | VPair h l =>
                match decode k' h, decode k' l with
                | Some a, Some b => Some (Z.shiftl a (bits k') + b)
                | _, _ => None
                end
            | _ => None
            end
  end.

(** ** Arithmetic of the sizes *)

Lemma bits_pos k : 0 < bits k.
Proof. unfold bits. apply Z.pow_pos_nonneg; lia. Qed.

Lemma bits_S k : bits (S k) = 2 * bits k.
Proof. unfold bits. rewrite Nat2Z.inj_succ, Z.pow_succ_r; lia. Qed.

Lemma modulus_pos k : 0 < modulus k.
Proof. unfold modulus. pose proof (bits_pos k). apply Z.pow_pos_nonneg; lia. Qed.

Lemma modulus_S k : modulus (S k) = modulus k * modulus k.
Proof.
  unfold modulus. pose proof (bits_pos k).
  rewrite bits_S, <- Z.pow_add_r by lia. f_equal. lia.
Qed.

Lemma modulus_0 : modulus 0 = 2.
Proof. reflexivity. Qed.

Lemma modulus_8 : modulus 8 = 2 ^ 256.
Proof. reflexivity. Qed.

(** ** Words *)

Lemma encode_S k x : encode (S k) x = VPair (encode k (x / modulus k)) (encode k x).
Proof.
  pose proof (bits_pos k). cbn [encode]. rewrite Z.shiftr_div_pow2 by lia. reflexivity.
Qed.

Lemma decode_S k v : decode (S k) v =
  match v with
  | VPair h l =>
      match decode k h, decode k l with
      | Some a, Some b => Some (a * modulus k + b)
      | _, _ => None
      end
  | _ => None
  end.
Proof.
  pose proof (bits_pos k). cbn [decode].
  destruct v as [| | | h l]; try reflexivity.
  destruct (decode k h), (decode k l); try reflexivity.
  rewrite Z.shiftl_mul_pow2 by lia. reflexivity.
Qed.

Lemma encode_0 x : encode 0 x = bit (Z.odd x).
Proof. reflexivity. Qed.

(** A word depends only on x modulo 2^(2^k). *)
Lemma encode_add_mul k x c : encode k (x + c * modulus k) = encode k x.
Proof.
  revert x c; induction k as [|k IH]; intros x c.
  - rewrite !encode_0, modulus_0, Z.mul_comm, Z.odd_add_mul_2. reflexivity.
  - rewrite !encode_S. pose proof (modulus_pos k).
    rewrite modulus_S, Z.mul_assoc, Z.div_add by lia.
    rewrite (IH (x / modulus k)), (IH x). reflexivity.
Qed.

Lemma encode_mod k x : encode k (x mod modulus k) = encode k x.
Proof.
  pose proof (modulus_pos k).
  rewrite (Z.div_mod x (modulus k)) at 2 by lia.
  rewrite Z.add_comm, Z.mul_comm, encode_add_mul. reflexivity.
Qed.

Lemma decode_bit b : decode 0 (bit b) = Some (Z.b2z b).
Proof. destruct b; reflexivity. Qed.

Lemma decode_encode k x : decode k (encode k x) = Some (x mod modulus k).
Proof.
  revert x; induction k as [|k IH]; intros x.
  - rewrite encode_0, decode_bit, modulus_0, Zmod_odd. destruct (Z.odd x); reflexivity.
  - rewrite encode_S, decode_S. rewrite !IH. cbn beta iota. f_equal.
    pose proof (modulus_pos k). rewrite modulus_S, Z.rem_mul_r by lia. ring.
Qed.

Lemma decode_encode_small k x : 0 <= x < modulus k -> decode k (encode k x) = Some x.
Proof. intros. rewrite decode_encode, Z.mod_small; auto. Qed.

Lemma decode_range k v x : decode k v = Some x -> 0 <= x < modulus k.
Proof.
  revert v x; induction k as [|k IH]; intros v x H.
  - rewrite modulus_0.
    destruct v as [| [] | [] |]; cbn [decode] in H; try discriminate; injection H as <-; lia.
  - rewrite decode_S in H. destruct v as [| | | h l]; try discriminate.
    destruct (decode k h) as [a|] eqn:Ha; [|discriminate].
    destruct (decode k l) as [b|] eqn:Hb; [|discriminate].
    injection H as <-. apply IH in Ha. apply IH in Hb. rewrite modulus_S. nia.
Qed.

(** A value that decodes as a word is that word. *)
Lemma encode_decode k v x : decode k v = Some x -> encode k x = v.
Proof.
  revert v x; induction k as [|k IH]; intros v x H.
  - destruct v as [| [] | [] |]; cbn [decode] in H; try discriminate; injection H as <-; reflexivity.
  - rewrite decode_S in H. destruct v as [| | | h l]; try discriminate.
    destruct (decode k h) as [a|] eqn:Ha; [|discriminate].
    destruct (decode k l) as [b|] eqn:Hb; [|discriminate].
    injection H as <-. pose proof (decode_range _ _ _ Ha). pose proof (decode_range _ _ _ Hb).
    rewrite encode_S, Z.div_add_l, (Z.div_small b), Z.add_0_r by lia.
    rewrite Z.add_comm, encode_add_mul. f_equal; auto.
Qed.

Arguments encode : simpl never.
Arguments decode : simpl never.
