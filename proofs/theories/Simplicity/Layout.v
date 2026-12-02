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

(** ** A word below 2^254

    [pairing.py: top2_zero], also in [examples/fp_mul.py]: the [or_1] of the word's two top
    bits is 0.  [p] is the path to the word. *)

Definition top2_check (p : list bool) : term :=
  Comp (Comp (Comp (at_path (p ++ repeat false 7) Iden) (Jet Or1)) (Jet Complement1)) (Jet Verify).

Lemma top2_bits y : 0 <= y < 4 -> (Z.odd (y / 2) || Z.odd y)%bool = negb (y =? 0).
Proof. intros Hy. assert (y = 0 \/ y = 1 \/ y = 2 \/ y = 3) as [-> | [-> | [-> | ->]]] by lia; reflexivity. Qed.

Lemma top2_check_succeeds w p v x :
  get_path p v = Some (encode 8 x) -> 0 <= x < 2 ^ 256 ->
  succeeds w (top2_check p) v <-> x < 2 ^ 254.
Proof.
  intros Hp Hx. unfold succeeds, top2_check. cbn [eval].
  rewrite eval_at_path, get_path_app, Hp.
  change (encode 8 x) with (encode (length (repeat false 7) + 1) x).
  rewrite get_path_word.
  replace (modulus 1 ^ low (repeat false 7)) with (2 ^ 254) by reflexivity.
  set (y := x / 2 ^ 254).
  assert (Hy : 0 <= y < 4).
  { split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]. }
  cbn [eval]. rewrite encode_S, modulus_0, !encode_0. cbn [eval].
  rewrite or_1_bits. cbn [eval]. rewrite complement_1_bit. cbn [eval].
  rewrite verify_bit, top2_bits by exact Hy.
  destruct (Z.ltb_spec x (2 ^ 254)) as [Hlt | Hge].
  - assert (y = 0) as -> by (apply Z.div_small; lia). cbn. split; [lia | discriminate].
  - assert (1 <= y) by (apply Z.div_le_lower_bound; lia).
    replace (y =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn. split; [congruence | lia].
Qed.

Section Trees.
Local Open Scope nat_scope.

(** ** Balanced trees ([dsl.balanced], [dsl.balanced_paths])

    The generator packs n values into a balanced tree of pairs, the left half holding
    ceil(n/2) of them.  [bal_fuel] is that tree, recursing on a fuel of at least n. *)

Section Balanced.
  Context {A : Type} (pr : A -> A -> A) (d : A).

  Fixpoint bal_fuel (fuel : nat) (xs : list A) : A :=
    match fuel with
    | O => d
    | S f =>
        match xs with
        | [] => d
        | [x] => x
        | _ => pr (bal_fuel f (firstn (Nat.div2 (S (length xs))) xs))
                  (bal_fuel f (skipn (Nat.div2 (S (length xs))) xs))
        end
    end.

  Definition balanced (xs : list A) : A := bal_fuel (length xs) xs.
End Balanced.

Fixpoint bpaths (fuel n : nat) : list (list bool) :=
  match fuel with
  | O => [[]]
  | S f =>
      if n <=? 1 then [[]]
      else map (cons false) (bpaths f (Nat.div2 (S n))) ++
           map (cons true) (bpaths f (n - Nat.div2 (S n)))
  end.

Definition balanced_paths (n : nat) : list (list bool) := bpaths n n.

Lemma Forall2_firstn {X Y} (R : X -> Y -> Prop) n xs ys :
  Forall2 R xs ys -> Forall2 R (firstn n xs) (firstn n ys).
Proof.
  intros H. revert n. induction H as [|x y xs ys Hxy H IH]; intros [|n]; cbn; constructor; auto.
Qed.

Lemma Forall2_skipn {X Y} (R : X -> Y -> Prop) n xs ys :
  Forall2 R xs ys -> Forall2 R (skipn n xs) (skipn n ys).
Proof.
  intros H. revert n. induction H as [|x y xs ys Hxy H IH]; intros [|n]; cbn; auto.
Qed.

Lemma div2_half n : 2 <= n -> 1 <= Nat.div2 (S n) <= n - 1.
Proof. intros H. pose proof (Nat.div2_odd (S n)). destruct (Nat.odd (S n)); cbn in *; lia. Qed.

(** The tree of the values that the terms compute is what the tree of the terms computes. *)
Lemma eval_bal w v fuel ts xs :
  Forall2 (fun t x => eval w t v = Some x) ts xs ->
  eval w (bal_fuel Pair Unit fuel ts) v = Some (bal_fuel VPair VUnit fuel xs).
Proof.
  revert ts xs; induction fuel as [|f IH]; intros ts xs H; [reflexivity|].
  pose proof (Forall2_length H) as Hl.
  destruct H as [|t x ts xs Ht H]; [reflexivity|].
  destruct H as [|t' x' ts xs Ht' H]; [exact Ht|].
  cbn [bal_fuel length] in *. injection Hl as Hl. rewrite Hl.
  set (h := Nat.div2 (S (S (S (length xs))))).
  assert (H2 : Forall2 (fun t x => eval w t v = Some x) (t :: t' :: ts) (x :: x' :: xs))
    by (repeat constructor; assumption).
  cbn [eval]. rewrite (IH _ (firstn h (x :: x' :: xs))), (IH _ (skipn h (x :: x' :: xs))).
  - reflexivity.
  - apply Forall2_skipn, H2.
  - apply Forall2_firstn, H2.
Qed.

(** [balanced_paths n] reach the n leaves, in order. *)
Lemma bpaths_get fuel xs :
  1 <= length xs <= fuel ->
  Forall2 (fun p x => get_path p (bal_fuel VPair VUnit fuel xs) = Some x) (bpaths fuel (length xs)) xs.
Proof.
  revert xs; induction fuel as [|f IH]; intros xs Hl; [lia|].
  destruct xs as [|x [|x' xs]]; [cbn in Hl; lia | repeat constructor |].
  set (ys := x :: x' :: xs) in *. set (n := length ys) in *.
  assert (Hn : 2 <= n) by (subst n ys; cbn; lia).
  pose proof (div2_half n Hn) as Hh. set (h := Nat.div2 (S n)) in *.
  replace (bal_fuel VPair VUnit (S f) ys)
    with (VPair (bal_fuel VPair VUnit f (firstn h ys)) (bal_fuel VPair VUnit f (skipn h ys)))
    by reflexivity.
  replace (bpaths (S f) n) with (map (cons false) (bpaths f h) ++ map (cons true) (bpaths f (n - h)))
    by (cbn [bpaths]; replace (n <=? 1) with false by (symmetry; apply Nat.leb_gt; lia); reflexivity).
  set (L := bal_fuel VPair VUnit f (firstn h ys)). set (R := bal_fuel VPair VUnit f (skipn h ys)).
  assert (G1 : Forall2 (fun p x => get_path p (VPair L R) = Some x)
                       (map (cons false) (bpaths f h)) (firstn h ys)).
  { assert (Hf : length (firstn h ys) = h) by (rewrite length_firstn; lia).
    specialize (IH (firstn h ys) ltac:(lia)). rewrite Hf in IH.
    clear -IH. induction IH; constructor; auto. }
  assert (G2 : Forall2 (fun p x => get_path p (VPair L R) = Some x)
                       (map (cons true) (bpaths f (n - h))) (skipn h ys)).
  { assert (Hs : length (skipn h ys) = n - h) by (rewrite length_skipn; lia).
    specialize (IH (skipn h ys) ltac:(lia)). rewrite Hs in IH.
    clear -IH. induction IH; constructor; auto. }
  pose proof (Forall2_app G1 G2) as G. rewrite firstn_skipn in G. exact G.
Qed.

Lemma balanced_paths_get xs :
  xs <> [] ->
  Forall2 (fun p x => get_path p (balanced VPair VUnit xs) = Some x) (balanced_paths (length xs)) xs.
Proof.
  intros H. apply bpaths_get. destruct xs; [congruence | cbn; lia].
Qed.

(** ** Sums level by level ([dsl.pairwise_sum])

    Neighbours are added, and an odd last item is carried up, until one is left. *)

Section PairwiseSum.
  Context {A : Type} (add : A -> A -> A) (d : A).

  Fixpoint pair_up (xs : list A) : list A :=
    match xs with
    | x :: y :: r => add x y :: pair_up r
    | _ => xs
    end.

  Fixpoint psum_fuel (fuel : nat) (xs : list A) : A :=
    match fuel with
    | O => d
    | S f =>
        match xs with
        | [] => d
        | [x] => x
        | _ => psum_fuel f (pair_up xs)
        end
    end.

  Definition pairwise_sum (xs : list A) : A := psum_fuel (length xs) xs.

  Lemma pair_up_length xs : 2 <= length xs -> 1 <= length (pair_up xs) < length xs.
  Proof.
    intros H. assert (G : forall ys, length (pair_up ys) <= length ys /\
                                       (2 <= length ys -> length (pair_up ys) < length ys)).
    { fix IH 1. intros [|y [|y' ys]]; cbn; [lia | lia |]. specialize (IH ys). cbn in IH. lia. }
    destruct xs as [|x [|x' xs]]; cbn in *; [lia | lia |].
    specialize (G (x :: x' :: xs)). cbn in G. lia.
  Qed.
End PairwiseSum.

(** [pair_up] on the terms and on what they compute, for a binary operation [op] that the term
    combinator [add] computes. *)
Lemma pair_up_forall2 {X Y} (R : X -> Y -> Prop) (add : X -> X -> X) (op : Y -> Y -> Y) :
  (forall a b A B, R a A -> R b B -> R (add a b) (op A B)) ->
  forall ts xs, Forall2 R ts xs -> Forall2 R (pair_up add ts) (pair_up op xs).
Proof.
  intros Hadd. fix IH 3. intros ts xs H.
  destruct H as [|t x ts xs Ht H]; [constructor|].
  destruct H as [|t' x' ts xs Ht' H]; [repeat constructor; assumption|].
  cbn. constructor; [apply Hadd; assumption | apply IH; assumption].
Qed.

Lemma psum_forall2 {X Y} (R : X -> Y -> Prop) (add : X -> X -> X) (op : Y -> Y -> Y) dx dy fuel :
  (forall a b A B, R a A -> R b B -> R (add a b) (op A B)) ->
  forall ts xs, Forall2 R ts xs -> 1 <= length ts <= fuel ->
  R (psum_fuel add dx fuel ts) (psum_fuel op dy fuel xs).
Proof.
  intros Hadd. induction fuel as [|f IH]; intros ts xs H Hl; [lia|].
  pose proof (Forall2_length H) as Hlen.
  destruct H as [|t x ts xs Ht H]; [cbn in Hl; lia|].
  destruct H as [|t' x' ts xs Ht' H]; [exact Ht|].
  cbn [psum_fuel]. apply IH.
  - apply (pair_up_forall2 R add op Hadd). repeat constructor; assumption.
  - pose proof (pair_up_length add (t :: t' :: ts) ltac:(cbn; lia)). cbn [length] in *. lia.
Qed.

End Trees.
