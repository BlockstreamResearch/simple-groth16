(** * The results, and what they rest on

    [just prove] builds this file, which needs every proof below, and prints for each theorem
    the axioms it depends on.  "Closed under the global context" means none: the theorem
    follows from the definitions alone (the model of [Simplicity/], whose jets are the
    level-0 assumptions, see [README.md]). *)

From Groth16 Require Import Arith.Montgomery Examples.FpMulCorrect Tests.Sha256Tests.
From Groth16 Require Import Functions.Words.

Goal True. Proof. idtac "reduce_exact (level 1): the CRT-Montgomery reduction is exact below CRT_MAX". Abort.
Print Assumptions reduce_exact.

Goal True. Proof. idtac "reduce_mod_p (level 1): in F_p, the reduction is S R^-1". Abort.
Print Assumptions reduce_mod_p.

Goal True. Proof. idtac "fp_mul_correct (pilot): fp_mul.simpl accepts exactly the right witnesses". Abort.
Print Assumptions fp_mul_correct.

Goal True. Proof. idtac "BITS8_eval, DIGIT8_eval (level 0): a byte becomes its bits, and its value as a nested sum". Abort.
Print Assumptions BITS8_eval.
Print Assumptions DIGIT8_eval.

Goal True. Proof. idtac "eval_select (level 0): the case tree on DIGIT8 reaches the table entry of the byte". Abort.
Print Assumptions eval_select.

Goal True. Proof. idtac "TOP2_correct (level 0): TOP2 accepts six words exactly when each is below 2^254". Abort.
Print Assumptions TOP2_correct.
