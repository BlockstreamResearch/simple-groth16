(** * The curve equations, as integers modulo p (G0, frozen)

    Copied from groth16-bn254/theories/Main/SetupChecks.v (commit a0290b7), lines 17–30.  Changed: b = 4 (BN254:
    3), and b' = [Base.Params.TWIST_B] = 4ξ, an M-type twist (BN254: 3 / ξ, D-type); [TWIST_B] and its lemma
    [twist_b_xi] are in [Base/Params.v].

    E: y^2 = x^3 + 4 over F_p; E': y^2 = x^3 + 4ξ over F_p2 ([ref.g1_on_curve], [ref.g2_on_curve]).  These are
    equations on integers, not groups: track A reads them off the program's checks, track B relates them to its
    curves. *)

From Stdlib Require Import ZArith.
From BLS12381 Require Import Base.Params Base.Zp.
Open Scope Z_scope.

Definition on_g1 (x y : Z) : Prop := eqp (y * y) (x * x * x + 4).
Definition on_g2 (x y : fp2) : Prop :=
  eqp (fst (f2mul y y)) (fst (f2mul (f2mul x x) x) + fst TWIST_B) /\
  eqp (snd (f2mul y y)) (snd (f2mul (f2mul x x) x) + snd TWIST_B).
