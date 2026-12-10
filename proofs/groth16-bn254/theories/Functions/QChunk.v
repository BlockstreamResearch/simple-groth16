(** * [QCHUNK]: one chunk of the quotient's Horner sum (level 1)

    [pairing.py: qchunk_body].  The input is ((qz, z^16), (z^2, z^4 .. z^14)), q_0 .. q_7: the sum
    so far, the run's powers of z, and 8 words of Q.  [QCHUNK] checks that the 8 words are below
    2^254 and returns qz z^16 + q_0 + q_1 z^2 + ... + q_7 z^14, one step of Q'(z^2) from the top
    chunk down.

    [QCHUNK_spec]: on every input within the loop's bounds, if [QCHUNK] succeeds, the 8 words are
    below 2^254, and it returns a word within the bound of qz again (the invariant of the Horner
    sum) whose field element is [qchunk_spec] of the input's. *)

From Stdlib Require Import ZArith List Ring ZArithRing.
From Common Require Import Simplicity.Value Simplicity.Term Simplicity.Layout.
From BN254 Require Import Arith.Constants Arith.Blocks.
From BN254 Require Import Cert.Zp Cert.IR Cert.Decompile Pairing.Bounds Generated.Functions.
Import ListNotations.
Open Scope Z_scope.

Definition qchunk_ir : blk :=
  Eval vm_compute in match decompile QCHUNK with Some x => x | None => BUnit end.

Lemma QCHUNK_ir : compile qchunk_ir = QCHUNK.
Proof. reflexivity. Qed.

(** The variables: qz is 0, z^16 is 1, z^2 .. z^14 are 2 to 8, q_0 .. q_7 are 9 to 16.  The words
    of Q are any 256-bit words; [qchunk_tight] has them below 2^254, as [QCHUNK]'s checks give. *)
Definition qchunk_in : aval :=
  APair (APair (ws [bqz; KB] 0) (ws (repeat KB 7) 2)) (ws (repeat (2 ^ 256 - 1) 8) 9).

Definition qchunk_tight : aval :=
  APair (APair (ws [bqz; KB] 0) (ws (repeat KB 7) 2)) (ws (repeat F_HI 8) 9).

Lemma qchunk_tighten : fold_right tighten qchunk_in (guards qchunk_ir) = qchunk_tight.
Proof. vm_compute. reflexivity. Qed.

Definition qchunk_out : aval :=
  Eval vm_compute in match acheck qchunk_ir qchunk_tight with Some R => R | None => AUnit end.

Lemma qchunk_check : acheck qchunk_ir (fold_right tighten qchunk_in (guards qchunk_ir)) = Some qchunk_out.
Proof. rewrite qchunk_tighten. vm_compute. reflexivity. Qed.

(** ** The spec, in F_p *)

Definition qchunk_spec (v : nat -> Z) : list Z :=
  [v 0%nat * v 1%nat + v 9%nat
   + fold_right Z.add 0 (map (fun k => v (9 + k)%nat * v (1 + k)%nat) (seq 1 7))].

(** The sum: one word within the bound of qz, the variable 0. *)
Definition qchunk_state : aval := ws [bqz] 0.

Section Spec.
  Add Ring Zp : Zp_ring (setoid eqp_equiv Zp_ext, morphism Zp_morph, constants [Zcst]).

  Lemma qchunk_next rho : weaken_ok rho (fun i => nth i (qchunk_spec rho) 0) qchunk_out qchunk_state.
  Proof.
    unfold qchunk_out, qchunk_state, ws.
    cbv [balanced bal_fuel combine seq map length firstn skipn Nat.div2 fst snd Nat.add weaken_ok].
    split.
    - vm_compute. congruence.
    - cbn [pden nth qchunk_spec seq map fold_right Nat.add]. ring.
  Qed.
End Spec.

Theorem QCHUNK_spec w rho v r :
  matches rho v qchunk_in -> eval w QCHUNK v = Some r ->
  matches rho v qchunk_tight /\ matches (fun i => nth i (qchunk_spec rho) 0) r qchunk_state.
Proof.
  intros Hm He. destruct (cert_guarded rho w qchunk_ir QCHUNK _ _ v r QCHUNK_ir qchunk_check Hm He) as [Ht HR].
  rewrite qchunk_tighten in Ht. split; [exact Ht|]. exact (matches_weaken _ _ _ _ _ HR (qchunk_next rho)).
Qed.
