(** * The port of [pairing.relations] against the generator

    Copied from groth16-bn254/theories/Tests/RelationsTest.v (commit a0290b7).  Changed: the BLS12-381 fixture
    (examples/multiplier_bls12381), 68 steps, [combine_rels] with r2, and the schedule's shape against the
    generator's N_RELS and DEG_S.

    [Generated/RelTest.v] (written by [tools/rel2rocq.py]) holds the fixture's witness values, and the
    generator's relations at z and their combination S.  [Pairing/Relations.v] must give the same numbers, and
    the same 68 steps and committed steps. *)

From Stdlib Require Import ZArith List.
From BLS12381 Require Import Base.Params Pairing.Relations Generated.RelTest.
Import ListNotations.
Open Scope Z_scope.

Lemma steps_fixture : length STEPS = 68%nat /\ rt_commit = COMMIT /\ shape COMMIT = (rt_n_rels, rt_deg_s).
Proof. vm_compute. repeat split. Qed.

(** The kernel checks it once ([vm_cast_no_check] skips the tactic's own run). *)
Lemma relations_fixture : relations (num_ring rt_z) rt_values rt_lines rt_commit = rt_rels.
Proof. vm_cast_no_check (eq_refl rt_rels). Qed.

Lemma relations_fixture_length : length rt_rels = rt_n_rels.
Proof. vm_compute. reflexivity. Qed.

Lemma combine_fixture :
  combine_rels (num_ring rt_z) (relations (num_ring rt_z) rt_values rt_lines rt_commit) (parities rt_commit)
    rt_r rt_r2 = rt_S.
Proof. rewrite relations_fixture. vm_compute. reflexivity. Qed.
