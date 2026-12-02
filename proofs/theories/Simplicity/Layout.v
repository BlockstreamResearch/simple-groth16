(** * Layout: the patterns the generator builds programs from (level 0)

    simple-groth16's generator ([groth/core/sym.py]) writes every program from a few patterns:
    projections of the environment along a path of [take]/[drop], sub-words and bits of a word,
    unit-typed checks joined in one node ([checks], [seq]), and case trees on a digit
    ([curve.py]: [select_const]).  Each pattern's lemma here is proven once, for every input, and
    the proofs about the generated functions use only these statements. *)

From Stdlib Require Import ZArith Bool List Lia.
From Groth16 Require Import Simplicity.Value Simplicity.Jets Simplicity.Term.
Import ListNotations.
Open Scope Z_scope.

(** ** Paths

    A path is the generator's string of O and I letters: [false] is O ([take], the left
    component), [true] is I ([drop], the right one). *)

Fixpoint get_path (p : list bool) (v : value) : option value :=
  match p with
  | [] => Some v
  | b :: p' =>
      match v with
      | VPair x y => get_path p' (if b then y else x)
      | _ => None
      end
  end.

(** [s] applied to the component at [p]: [take]/[drop] wrapped around [s] ([Sym.proj] with
    [s = Iden], [Sym.jet_at] with [s] a jet). *)
Fixpoint at_path (p : list bool) (s : term) : term :=
  match p with
  | [] => s
  | b :: p' => (if b then Drop else Take) (at_path p' s)
  end.

Lemma eval_at_path w p s v :
  eval w (at_path p s) v = match get_path p v with Some u => eval w s u | None => None end.
Proof.
  revert v; induction p as [|b p IH]; intros v; [reflexivity|].
  destruct v, b; cbn [at_path get_path eval]; try reflexivity; apply IH.
Qed.

Lemma get_path_app p q v :
  get_path (p ++ q) v = match get_path p v with Some u => get_path q u | None => None end.
Proof.
  revert v; induction p as [|b p IH]; intros v; [reflexivity|].
  destruct v; cbn [app get_path]; try reflexivity; apply IH.
Qed.

(** ** Sub-words and bits

    A word of 2^(j+m) bits is a balanced tree of 2^j words of 2^m bits, most significant first.
    [low p] is the number of those words below the one at [p] (of length j). *)

Fixpoint low (p : list bool) : Z :=
  match p with
  | [] => 0
  | b :: p' => (if b then 0 else 2 ^ Z.of_nat (length p')) + low p'
  end.

Lemma low_nonneg p : 0 <= low p.
Proof.
  induction p as [|b p IH]; cbn [low]; [lia|].
  destruct b; [lia|]. pose proof (Z.pow_nonneg 2 (Z.of_nat (length p)) ltac:(lia)). lia.
Qed.

Lemma modulus_add a m : modulus (a + m) = modulus m ^ (2 ^ Z.of_nat a).
Proof.
  unfold modulus, bits. rewrite <- Z.pow_mul_r by (try apply Z.pow_nonneg; lia).
  f_equal. rewrite Nat2Z.inj_add, Z.pow_add_r by lia. ring.
Qed.

(** A wide word is its tree of words ([Sym.words_const]), and a sub-word is a path ([Sym.sub]). *)
Lemma get_path_word p m x :
  get_path p (encode (length p + m) x) = Some (encode m (x / modulus m ^ low p)).
Proof.
  revert x; induction p as [|b p IH]; intros x.
  - cbn [get_path low length Nat.add]. rewrite Z.pow_0_r, Z.div_1_r. reflexivity.
  - cbn [length Nat.add]. rewrite encode_S. cbn [get_path low]. destruct b.
    + rewrite IH. reflexivity.
    + rewrite IH, modulus_add. pose proof (modulus_pos m). pose proof (low_nonneg p).
      pose proof (Z.pow_nonneg 2 (Z.of_nat (length p)) ltac:(lia)).
      assert (0 < modulus m ^ 2 ^ Z.of_nat (length p)) by (apply Z.pow_pos_nonneg; lia).
      assert (0 < modulus m ^ low p) by (apply Z.pow_pos_nonneg; lia).
      rewrite Z.div_div, <- Z.pow_add_r by lia. reflexivity.
Qed.

(** Bit [low p] of a word, as a value of type 2 ([Sym.bit]). *)
Lemma get_path_bit p k x :
  length p = k -> get_path p (encode k x) = Some (bit (Z.odd (x / 2 ^ low p))).
Proof.
  intros <-. pose proof (get_path_word p 0 x) as H.
  rewrite Nat.add_0_r, modulus_0, encode_0 in H. exact H.
Qed.

Lemma eval_bit w p k x :
  length p = k -> eval w (at_path p Iden) (encode k x) = Some (bit (Z.odd (x / 2 ^ low p))).
Proof. intros Hk. rewrite eval_at_path, (get_path_bit p k x Hk). reflexivity. Qed.

(** ** Checks

    A check is a unit-typed expression that fails or returns the unit.  [Sym.pairs] nests
    expressions to the right, and [Sym.checks] runs several checks as one: [comp (pairs us) unit].
    It succeeds exactly when every check does. *)

Fixpoint pairs (us : list term) : term :=
  match us with
  | [] => Unit
  | [u] => u
  | u :: us' => Pair u (pairs us')
  end.

Definition succeeds w u a : Prop := eval w u a <> None.

Lemma succeeds_pairs w us a : succeeds w (pairs us) a <-> Forall (fun u => succeeds w u a) us.
Proof.
  unfold succeeds. induction us as [|u us IH].
  - split; [constructor | discriminate].
  - rewrite Forall_cons_iff, <- IH. destruct us as [|u' us'].
    + cbn [pairs eval]. split; [intros H; split; [exact H | discriminate] | tauto].
    + change (pairs (u :: u' :: us')) with (Pair u (pairs (u' :: us'))). cbn [eval].
      destruct (eval w u a), (eval w (pairs (u' :: us')) a);
        split; intros H; try (destruct H as [H1 H2]); try split; congruence.
Qed.

Lemma eval_checks w us a :
  eval w (Comp (pairs us) Unit) a = Some VUnit <-> Forall (fun u => succeeds w u a) us.
Proof.
  rewrite <- succeeds_pairs. unfold succeeds. cbn [eval].
  destruct (eval w (pairs us) a); split; congruence.
Qed.

(** [Sym.seq]: run a check, then return [e]. *)
Lemma eval_seq w c e a :
  eval w (Comp (Pair c e) (Drop Iden)) a =
  match eval w c a with Some _ => eval w e a | None => None end.
Proof. cbn [eval]. destruct (eval w c a), (eval w e a); reflexivity. Qed.

(** ** Digits and case trees

    [curve.py: select_const] picks a table entry by an 8-bit digit of a word: [BITS8] turns the
    digit into its bits [(b7, (b6, ... (b0, 1)))], [DIGIT8] turns those into a nested sum
    [T_8] ([T_0 = 1], [T_k = T_(k-1) + T_(k-1)], the most significant bit outermost), and a case
    tree of depth 8 on it reaches the entry. *)

(** The bits of x below 2^n, most significant first. *)
Fixpoint bitlist (n : nat) (x : Z) : value :=
  match n with
  | O => VUnit
  | S n' => VPair (bit (Z.odd (x / 2 ^ Z.of_nat n'))) (bitlist n' x)
  end.

(** x mod 2^k as a nested sum of depth k. *)
Fixpoint nsum (k : nat) (x : Z) : value :=
  match k with
  | O => VUnit
  | S k' => if Z.odd (x / 2 ^ Z.of_nat k') then VInr (nsum k' x) else VInl (nsum k' x)
  end.

(** The case tree of [DIGIT<k>] ([curve.py: digit_fn]): the bit picks the side. *)
Fixpoint digit_tree (k : nat) : term :=
  match k with
  | O => Unit
  | S k' => Case (InjL (Drop (digit_tree k'))) (InjR (Drop (digit_tree k')))
  end.

Lemma eval_digit_tree w k x : eval w (digit_tree k) (bitlist k x) = Some (nsum k x).
Proof.
  induction k as [|k IH]; [reflexivity|].
  cbn [digit_tree bitlist nsum]. destruct (Z.odd (x / 2 ^ Z.of_nat k));
    cbn [bit eval]; rewrite IH; reflexivity.
Qed.

(** The case tree of [select_const], with the entry for the digit d at [leaf d]. *)
Fixpoint ctree (k : nat) (leaf : Z -> term) (pre : Z) : term :=
  match k with
  | O => leaf pre
  | S k' => Case (ctree k' leaf (2 * pre)) (ctree k' leaf (2 * pre + 1))
  end.

Lemma eval_ctree w k leaf pre x c :
  eval w (ctree k leaf pre) (VPair (nsum k x) c) =
  eval w (leaf (pre * 2 ^ Z.of_nat k + x mod 2 ^ Z.of_nat k)) (VPair VUnit c).
Proof.
  revert pre; induction k as [|k IH]; intros pre.
  - cbn. rewrite Z.mod_1_r, Z.mul_1_r, Z.add_0_r. reflexivity.
  - assert (Hk : 0 < 2 ^ Z.of_nat k) by (apply Z.pow_pos_nonneg; lia).
    assert (Hm : x mod 2 ^ Z.of_nat (S k) =
                 x mod 2 ^ Z.of_nat k + 2 ^ Z.of_nat k * ((x / 2 ^ Z.of_nat k) mod 2)).
    { rewrite Nat2Z.inj_succ, Z.pow_succ_r, Z.mul_comm by lia. apply Z.rem_mul_r; lia. }
    rewrite Hm, Zmod_odd. cbn [ctree nsum].
    destruct (Z.odd (x / 2 ^ Z.of_nat k)); cbn [eval]; rewrite IH; f_equal; f_equal;
      rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia; ring.
Qed.
