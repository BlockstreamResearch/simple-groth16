(** * The port of [pairing.relations] against the generator

    [Generated/RelTest.v] (written by [tools/rel2rocq.py]) holds the fixture's witness values, and
    the generator's relations at z and their combination S.  [Pairing/Relations.v] must give the
    same numbers, and the same 88 steps. *)

From Stdlib Require Import ZArith List.
From Groth16 Require Import Pairing.Relations Generated.RelTest.
Import ListNotations.
Open Scope Z_scope.

Lemma steps_count : length STEPS = 88%nat /\ length (filter (fun kd => match kd with KD => true | _ => false end) STEPS) = 65%nat.
Proof. vm_compute. split; reflexivity. Qed.

(** About 15 s: each step reduces a few dozen products modulo p, and [Z]'s division is bitwise in
    the VM.  So the kernel checks it once ([vm_cast_no_check] skips the tactic's own run). *)
Lemma relations_fixture : relations (num_ring rt_z) rt_values rt_lines rt_commit = rt_rels.
Proof. vm_cast_no_check (eq_refl rt_rels). Qed.

Lemma combine_fixture :
  combine_rels (num_ring rt_z) (relations (num_ring rt_z) rt_values rt_lines rt_commit) (parities rt_commit) rt_r = rt_S.
Proof. rewrite relations_fixture. vm_compute. reflexivity. Qed.
