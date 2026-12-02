(** * The constants of BN254's field arithmetic on the secp256k1 jets

    simple-groth16 ([groth/core/fp.py]) keeps an element x of BN254's base field F_p as a word
    X = x R mod p in Montgomery form, with the radix R = p_s (the secp256k1 field prime), and
    multiplies with the [fe_*] jets (mod p_s) and the [scalar_*] jets (mod n_s).  These are the
    constants the generated programs contain; each fact below is checked by computation. *)

From Stdlib Require Import ZArith Lia.
From Groth16 Require Import Simplicity.Jets.
Open Scope Z_scope.

(** BN254's base field prime. *)
Definition p : Z := 0x30644e72e131a029b85045b68181585d97816a916871ca8d3c208c16d87cfd47.

(** -p^-1 mod p_s, p_s^-1 mod n_s, and R^-1 = p_s^-1 mod p. *)
Definition C1 : Z := 0x41a381d4fbc422ef8d23ee383ae5cee9fc0acb6563f84bcb7fc6e686fcd81f60.
Definition C3 : Z := 0xa57bdc004d93728c4bc18a61f6631708569fa14fe13edb7f8f3107a7a3e12be1.
Definition R_inv : Z := 0x0c686053ec8343315ea900610db22287ec6f80746d4a6ce48558a62f303c692f.

(** The exclusive bound on a product (a CRT accumulator) that keeps the reduction exact. *)
Definition CRT_MAX : Z := (n_s - p) * p_s.

Lemma C1_spec : (p * C1) mod p_s = p_s - 1.
Proof. vm_compute. reflexivity. Qed.

Lemma C3_spec : (p_s * C3) mod n_s = 1.
Proof. vm_compute. reflexivity. Qed.

Lemma R_inv_spec : (p_s * R_inv) mod p = 1.
Proof. vm_compute. reflexivity. Qed.

Lemma p_bounds : 0 < p < n_s.
Proof. split; vm_compute; reflexivity. Qed.

Lemma p_lt_ps : p < p_s.
Proof. vm_compute. reflexivity. Qed.

(** The constants are words. *)
Lemma p_word : 0 <= p < 2 ^ 256.
Proof. split; vm_compute; congruence. Qed.

Lemma C1_word : 0 <= C1 < 2 ^ 256.
Proof. split; vm_compute; congruence. Qed.

Lemma C3_word : 0 <= C3 < 2 ^ 256.
Proof. split; vm_compute; congruence. Qed.

Lemma mod_p_s_word x : 0 <= x mod p_s < 2 ^ 256.
Proof. pose proof p_s_bounds. pose proof (Z.mod_pos_bound x p_s). lia. Qed.

Lemma mod_n_s_word x : 0 <= x mod n_s < 2 ^ 256.
Proof. pose proof n_s_bounds. pose proof (Z.mod_pos_bound x n_s). lia. Qed.
