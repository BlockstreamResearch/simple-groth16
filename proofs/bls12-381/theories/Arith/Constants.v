(** * The constants of BLS12-381's field arithmetic on the secp256k1 jets

    Copied from groth16-bn254/theories/Arith/Constants.v (commit a0290b7).  Changed: q has 381 bits, so an
    element is two words in base ρ = p_s with R = ρ^2; q = Q0 + Q1 ρ, C1 = −q^-1 mod ρ, R^-1 mod q, the CRT range,
    and the fold table (A_t, B_t).

    simple-groth16 ([groth/bls12_381/fp.py]) keeps an element x of F_q as the integer X = x R mod q in Montgomery
    form, written X = X0 + X1 ρ (two words, not reduced), and multiplies with the [fe_*] jets (mod ρ) and the
    [scalar_*] jets (mod n_s).  These are the constants the generated programs contain, as [fp.Field(ref.P)]
    computes them; each fact below is checked by computation. *)

From Stdlib Require Import ZArith List Lia.
From Common Require Import Simplicity.Jets.
From BLS12381 Require Import Base.Params.
Import ListNotations.
Open Scope Z_scope.

(** BLS12-381's base field prime, [fp.Field.P]: the p of [Base.Params]. *)
Definition q : Z :=
  0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab.

Lemma q_eq : q = p.
Proof. reflexivity. Qed.

(** q = Q0 + Q1 ρ. *)
Definition Q0 : Z := 0x64774b84f38512bf6730d2a110b208719641457e6d8eba8ea1d5bb6dd3ce4b32.
Definition Q1 : Z := 0x1a0111ea397fe69a4b1ba7b6434bacd7.

(** −q^-1 mod ρ, ρ^-1 mod n_s, and R^-1 = ρ^-2 mod q. *)
Definition C1 : Z := 0x40ec56f0d0fc174f86244fb46ed827f8a190e0c04c76d1ed17da3c085729e586.
Definition C3 : Z := 0xa57bdc004d93728c4bc18a61f6631708569fa14fe13edb7f8f3107a7a3e12be1.
Definition R_inv : Z :=
  0x171663912bf98a38f626f8c4d198fd4fb76dc4001a0862377a39db10aabb6f1193b90c976b3b36b759917c812447d178.

Definition K128 : Z := 2 ^ 128.

(** The exclusive bound of an integer held in CRT form (its residues mod ρ and mod n_s). *)
Definition CRT_RANGE : Z := p_s * n_s.

Lemma q_split : q = Q0 + Q1 * p_s.
Proof. vm_compute. reflexivity. Qed.

Lemma Q0_bounds : 0 <= Q0 < p_s.
Proof. split; vm_compute; congruence. Qed.

Lemma Q1_bounds : 0 <= Q1 < 2 ^ 125.
Proof. split; vm_compute; congruence. Qed.

Lemma C1_spec : (Q0 * C1) mod p_s = p_s - 1.
Proof. vm_compute. reflexivity. Qed.

Lemma C3_spec : (p_s * C3) mod n_s = 1.
Proof. vm_compute. reflexivity. Qed.

Lemma R_inv_spec : (p_s * p_s * R_inv) mod q = 1.
Proof. vm_compute. reflexivity. Qed.

Lemma q_bounds : p_s < q < p_s * p_s.
Proof. split; vm_compute; reflexivity. Qed.

Lemma q_pos : 0 < q.
Proof. vm_compute. reflexivity. Qed.

(** n_s < ρ (secp256k1's group order is below its field prime). *)
Lemma ns_lt_ps : n_s < p_s.
Proof. vm_compute. reflexivity. Qed.

(** The constants are words. *)
Lemma Q0_word : 0 <= Q0 < 2 ^ 256.
Proof. split; vm_compute; congruence. Qed.

Lemma Q1_word : 0 <= Q1 < 2 ^ 256.
Proof. split; vm_compute; congruence. Qed.

Lemma C1_word : 0 <= C1 < 2 ^ 256.
Proof. split; vm_compute; congruence. Qed.

Lemma C3_word : 0 <= C3 < 2 ^ 256.
Proof. split; vm_compute; congruence. Qed.

Lemma K128_word : 0 <= K128 < 2 ^ 256.
Proof. split; vm_compute; congruence. Qed.

Lemma mod_p_s_word x : 0 <= x mod p_s < 2 ^ 256.
Proof. pose proof p_s_bounds. pose proof (Z.mod_pos_bound x p_s). lia. Qed.

Lemma mod_n_s_word x : 0 <= x mod n_s < 2 ^ 256.
Proof. pose proof n_s_bounds. pose proof (Z.mod_pos_bound x n_s). lia. Qed.

(** ** The fold ([fp.Field._fold_table])

    A reduction ends with a fold: t, the top 4 bits of the first word Z0, has t 2^252 replaced by the pair
    (A_t, B_t), A_t + B_t ρ ≡ t 2^252 (mod q): Z0' = (Z0 mod 2^252) + A_t, Z1' = Z1 + B_t. *)

Definition FOLD_UNIT : Z := 2 ^ 252.

Definition FOLD : list (Z * Z) := [
  (0x0, 0x0);
  (0x360bc2364276aac4d4b26c326f316a45e69f54c1f660c62dc8d29354d97e30f, 0x35a234f31697cb9e3ae909e7eacc147c4);
  (0x2fd6cca44cc19370bdc576ffa6e7ea7cdd312686b5cee5b7b85fb7569167ed4, 0x186100cb95e7e830a669ed3adf16f209f);
  (0x36a6b784b8190d2a27e87d0f4da81b89b60a188865f62580b73a4b8e13ec556, 0x7b851518911f875ce4c35ca1bfa774ff2);
  (0x3071c1f2c263f5d610fb87dc855e9bc0ac9bea4d2564450aa6c76f8fcbd611b, 0x5e43e0f1106fa3ef50443ff4b3f2528cd);
  (0x2a3ccc60ccaede81fa0e92a9bd151bf7a32dbc11e4d264949654939183bfce0, 0x4102acc98fbfc081bbc52347a83d301a8);
  (0x2407d6ced6f9c72de3219d76f4cb9c2e99bf8dd6a440841e85e1b7933ba98a5, 0x23c178a20f0fdd142746069a9c880da83);
  (0x1dd2e13ce144afd9cc34a8442c821c6590515f9b63aea3a8756edb94f39346a, 0x680447a8e5ff9a692c6e9ed90d2eb35e);
  (0x24a2cc1d4c9c29933657ae53d3424d72692a519d13d5e37174496fcc7617aec, 0x69a458c7899798d2d120595471636e2b1);
  (0x1e6dd68b56e7123f1f6ab9210af8cda95fbc2361d34402fb63d693ce2e016b1, 0x4c6324a008e7b5653ca13ca765ae4bb8c);
  (0x1838e0f96131faeb087dc3ee42af4de0564df52692b222855363b7cfe5eb276, 0x2f21f0788837d1f7a8221ffa59f929467);
  (0x1203eb676b7ce396f190cebb7a65ce174cdfc6eb5220420f42f0dbd19dd4e3b, 0x11e0bc510787ee8a13a3034d4e4406d42);
  (0x18d3d647d6d45d505bb3d4cb2125ff2425b8b8ed024781d841cb700920594bd, 0x7504d09e02bf8db651fc72b42ed489c95);
  (0x129ee0b5e11f45fc44c6df9858dc7f5b1c4a8ab1c1b5a1623158940ad843082, 0x57c39c76820faa48bd7d5607231f67570);
  (0x3ba5c279c2895fb398695088590438cb20a2bf36c75d4750eaddb729e7268d4, 0xd0088f51cbff34d258dd3db21a5d66bc);
  (0x634f591f5b5175416ecf532c8497fc9096e2e3b4091e0761072dc0e481680c, 0x1d41342780afe36d947f1cad0bb522726)].

(** The bound of a folded first word, and the most a fold adds to the second ([fp.Field.FOLD0], [FOLD1]). *)
Definition FOLD0 : Z := 0x13ba5c279c2895fb398695088590438cb20a2bf36c75d4750eaddb729e7268d3.
Definition FOLD1 : Z := 0x7b851518911f875ce4c35ca1bfa774ff2.

(** Entry t is (A_t, B_t): 0 <= A_t < 2^250, FOLD0 = 2^252 − 1 + A_t at most, 0 <= B_t <= FOLD1, and
    A_t + B_t ρ ≡ t 2^252 (mod q). *)
Definition fold_entry_ok (t : Z) (ab : Z * Z) : bool :=
  (0 <=? fst ab) && (fst ab <? 2 ^ 250) && (FOLD_UNIT - 1 + fst ab <=? FOLD0) &&
  (0 <=? snd ab) && (snd ab <=? FOLD1) && ((fst ab + snd ab * p_s - t * FOLD_UNIT) mod q =? 0).

Lemma fold_table_ok t : (t < 16)%nat -> fold_entry_ok (Z.of_nat t) (nth t FOLD (0, 0)) = true.
Proof.
  intros Ht. do 16 (destruct t as [|t]; [vm_compute; reflexivity|]). lia.
Qed.

Lemma fold_length : length FOLD = 16%nat.
Proof. reflexivity. Qed.

Lemma FOLD0_bounds : FOLD_UNIT <= FOLD0 < 2 ^ 253.
Proof. split; vm_compute; congruence. Qed.

Lemma FOLD1_bounds : 0 <= FOLD1 < 2 ^ 132.
Proof. split; vm_compute; congruence. Qed.

(** ρ = 2^256 − 2^32 − 977, so the top 4 bits of a word below ρ are a number below 16. *)
Lemma FOLD_UNIT_16 : 16 * FOLD_UNIT = 2 ^ 256.
Proof. reflexivity. Qed.

Lemma fold_room : FOLD_UNIT + 2 ^ 250 < p_s.
Proof. vm_compute. reflexivity. Qed.
