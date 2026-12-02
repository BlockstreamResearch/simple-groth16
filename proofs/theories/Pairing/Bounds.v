(** * The generator's bounds ([pairing.py])

    [F_HI] bounds a committed word (its top two bits are checked to be 0), [KB] every run value
    carried through the loop.  [bN] .. [bso], [bqz] bound the loop state (and Q's Horner sum): [pairing.bounds()], a fixed
    point of the step functions found by [sample_bounds] on the numeric backend.  The proofs
    check that each step function keeps them (the generator's own check is [ensure] in Python). *)

From Stdlib Require Import ZArith.
From Groth16 Require Import Arith.Constants.
Open Scope Z_scope.

Definition F_HI : Z := 2 ^ 254 - 1.
Definition KB : Z := 130 * p / 100.

Definition bN : Z := 0x7cd0d65372dd1825eec991c68a7e923b98d8defde551e0cc4ff5003d5e7fc2b9.
Definition bD : Z := 0x69b05bef0d99b55f73fd84bb33795a469a8b3635ec102c5172375f1fe33460d8.
Definition bse : Z := 0xdea48d686f16d6333d65aff1eb988d6f4f3c7c530bc83e249fd424d7cd726599.
Definition bx : Z := 0x8a19dcc6010823ce428b6755f24c285ca6d1f4fe47853aedf68ca950da787557.
Definition by_ : Z := 0x800b8e126a2a5df654c7d3137b84442a5665189840d7a4c401e18cdd4f8ac45b.
Definition bqz : Z := 0xd99e79bf03bd8f816264d369db15bab879f6b1e8275b28ccc8c5ee372c962011.
Definition bso : Z := 0x9d65288640aafe17253c12a329f41fe23d2076de036ea8d0aa3918a3a93c6f71.

Lemma KB_word : 0 <= KB < 2 ^ 256.
Proof. split; vm_compute; congruence. Qed.
