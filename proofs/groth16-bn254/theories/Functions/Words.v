(** * The key-independent functions [BITS8], [DIGIT8] and [TOP2] (level 0)

    Three of the nine functions the pairing check defines once per program, with the same
    text for every key: [BITS8] and [DIGIT8] read an 8-bit digit for a table lookup
    ([curve.py: select_const]), and [TOP2] checks that six committed words are below 2^254
    ([pairing.py: top2_6]).  Each theorem holds for every input. *)

From Stdlib Require Import ZArith Bool List Lia.
From Common Require Import Simplicity.Value Simplicity.Jets Simplicity.Term.
From Common Require Import Simplicity.Layout.
From BN254 Require Import Generated.Functions.
Import ListNotations.
Open Scope Z_scope.

(** ** [BITS8]: a byte becomes its bits, most significant first *)

Theorem BITS8_eval w x : eval w BITS8 (encode 3 x) = Some (bitlist 8 x).
Proof.
  change BITS8 with (pairs [
    at_path [false; false; false] Iden; at_path [false; false; true] Iden;
    at_path [false; true; false] Iden; at_path [false; true; true] Iden;
    at_path [true; false; false] Iden; at_path [true; false; true] Iden;
    at_path [true; true; false] Iden; at_path [true; true; true] Iden; Unit]).
  cbn [pairs eval]. rewrite !(eval_bit w _ 3 x) by reflexivity. reflexivity.
Qed.

(** ** [DIGIT8]: a byte becomes its value as a nested sum *)

Theorem DIGIT8_eval w x : eval w DIGIT8 (encode 3 x) = Some (VPair (nsum 8 x) VUnit).
Proof.
  change DIGIT8 with (Pair (Comp (Comp Iden BITS8) (digit_tree 8)) Unit).
  cbn [eval]. rewrite BITS8_eval, eval_digit_tree. reflexivity.
Qed.

(** [select_const] on an aligned 8-bit digit: the case tree on [DIGIT8] of the byte at [p]
    reaches the entry of that byte. *)
Theorem eval_select w p v x leaf :
  get_path p v = Some (encode 3 x) ->
  eval w (Comp (Comp (at_path p Iden) DIGIT8) (ctree 8 leaf 0)) v =
  eval w (leaf (x mod 256)) (VPair VUnit VUnit).
Proof.
  intros Hp. cbn [eval]. rewrite eval_at_path, Hp. cbn [eval].
  rewrite DIGIT8_eval, eval_ctree. reflexivity.
Qed.

(** ** [TOP2]: six words are below 2^254 *)

Theorem TOP2_correct w a b c d e f :
  Forall (fun x => 0 <= x < 2 ^ 256) [a; b; c; d; e; f] ->
  eval w TOP2 (VPair (VPair (VPair (encode 8 a) (encode 8 b)) (VPair (encode 8 c) (encode 8 d)))
                     (VPair (encode 8 e) (encode 8 f))) = Some VUnit <->
  Forall (fun x => x < 2 ^ 254) [a; b; c; d; e; f].
Proof.
  intros Hw. repeat rewrite Forall_cons_iff in Hw.
  destruct Hw as (Ha & Hb & Hc & Hd & He & Hf & _).
  change TOP2 with (Comp (pairs [
    top2_check [false; false; false]; top2_check [false; false; true];
    top2_check [false; true; false]; top2_check [false; true; true];
    top2_check [true; false]; top2_check [true; true]]) Unit).
  rewrite eval_checks. repeat rewrite Forall_cons_iff.
  rewrite !(top2_check_succeeds w) by (reflexivity || assumption).
  rewrite !Forall_nil_iff.
  reflexivity.
Qed.
