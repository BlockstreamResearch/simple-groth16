(** * [STEP_D_]: a doubling step of the loop, committing nothing (level 1, bounds)

    [pairing.py: step_body('D', False)].  The input is (((N, D, se, x, y), run), lambda), d: the
    loop state, the 9 run values ([RUN_ANY], within [KB]), the step's slope hint lambda (two
    words, any), and the step's 4 line constants of delta (below p).  [STEP_D_] returns the next
    (N, D, se, x, y).

    Here: the export's [STEP_D_] is the IR [decompile] reads from it, and on every input within
    the loop's bounds it returns words within bounds that are again within the loop's bounds.
    So the step keeps the loop's invariant.  What the words are in F_p (the step's relations) is
    M4's. *)

From Stdlib Require Import ZArith List Lia.
From Groth16 Require Import Simplicity.Value Simplicity.Term Arith.Constants Arith.Blocks.
From Groth16 Require Import Cert.IR Cert.Decompile Pairing.Bounds Generated.Functions.
Import ListNotations.
Open Scope Z_scope.

Definition stepd_ir : blk :=
  Eval vm_compute in match decompile STEP_D_ with Some x => x | None => BUnit end.

Lemma STEP_D__ir : compile stepd_ir = STEP_D_.
Proof. reflexivity. Qed.

(** The variables: N, D, se, x, y are 0 to 4; the run values 5 to 13; lambda 14, 15; d 16 to 19. *)
Definition stepd_in : aval :=
  APair (APair (APair (ws [bN; bD; bse; bx; by_] 0) (ws (repeat KB 9) 5))
               (ws [2 ^ 256 - 1; 2 ^ 256 - 1] 14))
        (ws (repeat (p - 1) 4) 16).

Definition stepd_out : aval :=
  Eval vm_compute in match acheck stepd_ir stepd_in with Some R => R | None => AUnit end.

Lemma stepd_check : acheck stepd_ir stepd_in = Some stepd_out.
Proof. vm_compute. reflexivity. Qed.

(** The output's five words are within the loop's bounds again. *)
Lemma stepd_within : Forall2 Z.le (his stepd_out) [bN; bD; bse; bx; by_].
Proof. vm_compute. repeat constructor; discriminate. Qed.

Theorem STEP_D__bounds w rho v :
  matches rho v stepd_in -> exists r, eval w STEP_D_ v = Some r /\ matches rho r stepd_out.
Proof. exact (cert_sound rho w stepd_ir STEP_D_ _ _ v STEP_D__ir stepd_check). Qed.
