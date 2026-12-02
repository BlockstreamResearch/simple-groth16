(** * The results, and what they rest on

    [just prove] builds this file, which needs every proof below, and prints for each theorem
    the axioms it depends on.  "Closed under the global context" means none: the theorem
    follows from the definitions alone (the model of [Simplicity/], whose jets are the
    level-0 assumptions, see [README.md]). *)

From Groth16 Require Import Arith.Montgomery Examples.FpMulCorrect Tests.Sha256Tests.
From Groth16 Require Import Functions.Words Functions.Eval Arith.Blocks Tests.BlocksExport Cert.IR
  Functions.StepD.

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
Goal True. Proof. idtac "acheck_sound (level 1): the block IR's checker is sound, for every input". Abort.
Print Assumptions acheck_sound.
Goal True. Proof. idtac "EVAL_spec (level 1): EVAL returns a word within EVAL_HI whose field element is a(t), by Horner". Abort.
Print Assumptions EVAL_spec.
Goal True. Proof. idtac "guards_sound (level 1): a run that succeeds has passed its top-2-bit checks". Abort.
Print Assumptions guards_sound.
Goal True. Proof. idtac "STEP_D__spec (level 1): STEP_D_ gives the next loop state, within the loop's bounds, as the doubling step in F_p". Abort.
Print Assumptions STEP_D__spec.

Goal True. Proof. idtac "Blocks (level 1): each F_p block of fp.py and curve.py: its word, bound and value in F_p". Abort.
Print Assumptions mul_spec.
Print Assumptions sqr_spec.
Print Assumptions mul_const_spec.
Print Assumptions reduce_dot_spec.
Print Assumptions lin_const_spec.
Print Assumptions add_spec.
Print Assumptions neg_spec.
Print Assumptions sub_spec.
Print Assumptions assert_eq_const_spec.
Print Assumptions zero_check_spec.
Print Assumptions eq_check_spec.
Print Assumptions lt_const_spec.
