(** * Hasse's bound (M6a): the labelled axiom of the trusted base, item 2 ([roadmap.md]) *)

From Stdlib Require Import ZArith.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq choice fintype finset ssralg finalg.
From Groth16 Require Import Math.PointGroup.
Local Open Scope ring_scope.

(** Hasse's bound (labelled axiom, trusted base item 2): over a finite field F with 2, 3, b nonzero,
    #E(F) = #{(x, y) | y^2 = x^3 + b} + 1 satisfies |#E(F) - (#F + 1)| <= 2 sqrt(#F). *)
Axiom hasse : forall (F : finFieldType) (b : F), (2%:R : F) != 0 -> (3%:R : F) != 0 -> b != 0 ->
  ((Z.of_nat #|[set P : option (F * F) | ocb b P]| - Z.of_nat #|F| - 1) ^ 2 <= 4 * Z.of_nat #|F|)%Z.
