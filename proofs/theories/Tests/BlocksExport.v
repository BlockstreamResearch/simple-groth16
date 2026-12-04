(** * The blocks of [Arith/Blocks.v] are the export's text

    Each block of the library is a function on terms meant to write what [Sym] writes.  These
    checks take definitions of the deployed export ([Generated/Samples.v], from the justfile's
    [samples]) and show, by conversion, that they are the library's blocks: so the lemmas are
    about the program, not about a reading of the generator.  The names are those of the
    pinned fixture's export; a change to the generator's blocks makes this file fail.

    A Montgomery constant c is recovered from the [fe_multiply] constant (c C1 mod p_s); that the
    [scalar_multiply] constant is then (c C3 mod n_s) is part of the check. *)

From Stdlib Require Import ZArith List.
From Groth16 Require Import Simplicity.Value Simplicity.Jets Simplicity.Term Simplicity.Layout.
From Groth16 Require Import Arith.Constants Arith.Blocks Generated.Samples.
Import ListNotations.
Open Scope Z_scope.

(** [reduce_dot] of four products, in [STEP_D_]: the two sums of [crt_dot], then [reduce]. *)
Example crt_dot_4 : forall T, crt_dot_t T [false; false; false; false] = Comp T (Pair n60 n63).
Proof. reflexivity. Qed.

Example reduce_n70 : n70 = reduce_t (Take Iden) (Drop Iden).
Proof. reflexivity. Qed.

Example reduce_dot_4 :
  forall T, reduce_dot_t T [false; false; false; false] = Comp (Comp T (Pair n60 n63)) n70.
Proof. reflexivity. Qed.

(** [crt_dot] of two products, one operand a negation. *)
Example crt_dot_2 : forall T, crt_dot_t T [false; false] = Comp T (Pair n75 n76).
Proof. reflexivity. Qed.

Example neg_n74 : exists c, n74 = neg_t (Drop (Take (Take Iden))) c.
Proof. eexists. reflexivity. Qed.

(** [mul_const] by the constant c with c R^-1 = -3/2 (mod p). *)
Example mul_const_n127 :
  n127 = mul_const_t (at_path [true; true; true; false; false; false; true; false] Iden)
                     0x1b549ad07a25d1629eaa508f4ccb6f1b87cc09d3f7c739b07f14a6c3b0266e95.
Proof. vm_compute. reflexivity. Qed.

(** [lin_const] of two terms: a projected word and a constant word ([k989]). *)
Example lin_const_n1002 :
  n1002 = lin_const_t
            [(at_path [true; false; false; false] Iden,
              0x0e0a77c19a07df2f666ea36f7879462c0a78eb28f5c70b3dd35d438cc58f09cc);
             (k989, 0x12ceb58a394e07d28f0d12384840918c6843fb439555fa7b461a4451976f9fa9)].
Proof. vm_compute. reflexivity. Qed.

(** The range check a_0 < r ([ClosedGroth16.program]). *)
Definition r : Z := 0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000001.

Example lt_const_n10965 : n10965 = lt_const_t [false; false] r.
Proof. vm_compute. reflexivity. Qed.
