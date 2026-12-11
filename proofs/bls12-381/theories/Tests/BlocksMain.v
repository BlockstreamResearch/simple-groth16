(** * main's functions are the blocks (A5)

    Copied in spirit from groth16-bn254/theories/Tests/BlocksExport.v (commit a0290b7).  Changed: instead of
    sample definitions cut from the program, whole functions: the block IR [tools/ir2rocq.py] writes for each
    ([Generated/IRFuncs.v]) compiles to the function's text, by conversion.  So every [Fp.dot] and [Fp.lin] in
    them is [Arith/Dot.v]'s [dot_t] / [lin_t] of its parameters. *)

From Stdlib Require Import ZArith List.
From Common Require Import Simplicity.Term.
From BLS12381 Require Import Cert.IR Generated.IRFuncs Generated.Functions.

Lemma ir_STEP_D__text : compile ir_STEP_D_ = STEP_D_.
Proof. vm_compute. reflexivity. Qed.
