(** * [main]'s range check: the public input below r

    [n10965] ([Generated/MainRange.v]) is [curve.py: lt_const_check] of main's public input word (at [false] of
    main's input, beside setup and final in [X]) against r, the order of BN254's groups ([FR]): [n10965_eq], by
    computation.  [main_range]: a run of it that succeeds has W 0 < r ([lt_const_spec]). *)

From Stdlib Require Import List ZArith Lia.
From Common Require Import Simplicity.Value Simplicity.Term Simplicity.Layout.
From BN254 Require Import Arith.Blocks.
From BN254 Require Import Generated.Functions Generated.MainLoop Generated.MainRange Main.Start Math.BN254.
Import ListNotations. Open Scope Z_scope.

(** r: the scalar field's modulus, F_r of the public inputs. *)
Definition FR : Z := 0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000001.

(** It is BN254's r from x ([Math/BN254.v]: [r_of_x]; prime: [Math/Primes.v]). *)
Lemma FR_eq : FR = BN_R.
Proof. reflexivity. Qed.

Lemma n10965_eq : n10965 = lt_const_t [false] FR.
Proof. vm_compute. reflexivity. Qed.

Theorem main_range W w u : words_ok W -> eval w n10965 (input_of W) = Some u -> W 0%nat < FR.
Proof.
  intros HW H. apply (lt_const_spec w (input_of W) [false] (W 0%nat) FR).
  - reflexivity.
  - apply HW. lia.
  - unfold FR. lia.
  - rewrite <- n10965_eq. unfold succeeds. rewrite H. discriminate.
Qed.
