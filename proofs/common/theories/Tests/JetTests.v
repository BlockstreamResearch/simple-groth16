(** * Tests of the jets BLS12-381's program added, against Python

    [scalar_negate], [scalar_is_zero], [fe_is_zero], [is_zero_64], [and_8] and [sha_256_iv] ([Jets.v]) on
    edge cases and random words, as Simplicity's C computes them ([jets-secp256k1.c]: the input is read reduced,
    mod n_s or p_s; [jets.c]).  Each expected value is Python's ([tools/gen_tests.py --jets] writes this file).
    [sha_256_iv] is checked against its definition in FIPS 180-4: the first 32 bits of the fractional parts of
    the square roots of the first 8 primes. *)

From Stdlib Require Import ZArith.
From Common Require Import Simplicity.Value Simplicity.Sha256 Simplicity.Jets.
Open Scope Z_scope.

Example scalar_negate_0 : jet_sem ScalarNegate (encode 8 0x0) = Some (encode 8 0x0).
Proof. vm_compute. reflexivity. Qed.

Example scalar_is_zero_0 : jet_sem ScalarIsZero (encode 8 0x0) = Some (bit true).
Proof. vm_compute. reflexivity. Qed.

Example fe_is_zero_0 : jet_sem FeIsZero (encode 8 0x0) = Some (bit true).
Proof. vm_compute. reflexivity. Qed.

Example scalar_negate_1 : jet_sem ScalarNegate (encode 8 0x1) = Some (encode 8 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364140).
Proof. vm_compute. reflexivity. Qed.

Example scalar_is_zero_1 : jet_sem ScalarIsZero (encode 8 0x1) = Some (bit false).
Proof. vm_compute. reflexivity. Qed.

Example fe_is_zero_1 : jet_sem FeIsZero (encode 8 0x1) = Some (bit false).
Proof. vm_compute. reflexivity. Qed.

Example scalar_negate_2 : jet_sem ScalarNegate (encode 8 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364140) = Some (encode 8 0x1).
Proof. vm_compute. reflexivity. Qed.

Example scalar_is_zero_2 : jet_sem ScalarIsZero (encode 8 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364140) = Some (bit false).
Proof. vm_compute. reflexivity. Qed.

Example fe_is_zero_2 : jet_sem FeIsZero (encode 8 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364140) = Some (bit false).
Proof. vm_compute. reflexivity. Qed.

Example scalar_negate_3 : jet_sem ScalarNegate (encode 8 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141) = Some (encode 8 0x0).
Proof. vm_compute. reflexivity. Qed.

Example scalar_is_zero_3 : jet_sem ScalarIsZero (encode 8 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141) = Some (bit true).
Proof. vm_compute. reflexivity. Qed.

Example fe_is_zero_3 : jet_sem FeIsZero (encode 8 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141) = Some (bit false).
Proof. vm_compute. reflexivity. Qed.

Example scalar_negate_4 : jet_sem ScalarNegate (encode 8 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364142) = Some (encode 8 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364140).
Proof. vm_compute. reflexivity. Qed.

Example scalar_is_zero_4 : jet_sem ScalarIsZero (encode 8 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364142) = Some (bit false).
Proof. vm_compute. reflexivity. Qed.

Example fe_is_zero_4 : jet_sem FeIsZero (encode 8 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364142) = Some (bit false).
Proof. vm_compute. reflexivity. Qed.

Example scalar_negate_5 : jet_sem ScalarNegate (encode 8 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2e) = Some (encode 8 0xfffffffffffffffffffffffffffffffd755db9cd5e9140777fa4bd1aa06c8654).
Proof. vm_compute. reflexivity. Qed.

Example scalar_is_zero_5 : jet_sem ScalarIsZero (encode 8 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2e) = Some (bit false).
Proof. vm_compute. reflexivity. Qed.

Example fe_is_zero_5 : jet_sem FeIsZero (encode 8 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2e) = Some (bit false).
Proof. vm_compute. reflexivity. Qed.

Example scalar_negate_6 : jet_sem ScalarNegate (encode 8 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f) = Some (encode 8 0xfffffffffffffffffffffffffffffffd755db9cd5e9140777fa4bd1aa06c8653).
Proof. vm_compute. reflexivity. Qed.

Example scalar_is_zero_6 : jet_sem ScalarIsZero (encode 8 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f) = Some (bit false).
Proof. vm_compute. reflexivity. Qed.

Example fe_is_zero_6 : jet_sem FeIsZero (encode 8 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f) = Some (bit true).
Proof. vm_compute. reflexivity. Qed.

Example scalar_negate_7 : jet_sem ScalarNegate (encode 8 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc30) = Some (encode 8 0xfffffffffffffffffffffffffffffffd755db9cd5e9140777fa4bd1aa06c8652).
Proof. vm_compute. reflexivity. Qed.

Example scalar_is_zero_7 : jet_sem ScalarIsZero (encode 8 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc30) = Some (bit false).
Proof. vm_compute. reflexivity. Qed.

Example fe_is_zero_7 : jet_sem FeIsZero (encode 8 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc30) = Some (bit false).
Proof. vm_compute. reflexivity. Qed.

Example scalar_negate_8 : jet_sem ScalarNegate (encode 8 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) = Some (encode 8 0xfffffffffffffffffffffffffffffffd755db9cd5e9140777fa4bd19a06c8283).
Proof. vm_compute. reflexivity. Qed.

Example scalar_is_zero_8 : jet_sem ScalarIsZero (encode 8 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) = Some (bit false).
Proof. vm_compute. reflexivity. Qed.

Example fe_is_zero_8 : jet_sem FeIsZero (encode 8 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) = Some (bit false).
Proof. vm_compute. reflexivity. Qed.

Example scalar_negate_9 : jet_sem ScalarNegate (encode 8 0x5c6e433715ba2bdd177219d30e7a269fd95bafc8f2a4d27bdcf4bb99f4bea973) = Some (encode 8 0xa391bcc8ea45d422e88de62cf185d95ee1532d1dbca3cdbfe2dda2f2db7797ce).
Proof. vm_compute. reflexivity. Qed.

Example scalar_is_zero_9 : jet_sem ScalarIsZero (encode 8 0x5c6e433715ba2bdd177219d30e7a269fd95bafc8f2a4d27bdcf4bb99f4bea973) = Some (bit false).
Proof. vm_compute. reflexivity. Qed.

Example fe_is_zero_9 : jet_sem FeIsZero (encode 8 0x5c6e433715ba2bdd177219d30e7a269fd95bafc8f2a4d27bdcf4bb99f4bea973) = Some (bit false).
Proof. vm_compute. reflexivity. Qed.

Example scalar_negate_10 : jet_sem ScalarNegate (encode 8 0x4067c3584ee207f8da94e3e8ab73738fcf1822ffbc6887782b491044d5e34124) = Some (encode 8 0xbf983ca7b11df807256b1c17548c8c6eeb96b9e6f2e018c394894e47fa53001d).
Proof. vm_compute. reflexivity. Qed.

Example scalar_is_zero_10 : jet_sem ScalarIsZero (encode 8 0x4067c3584ee207f8da94e3e8ab73738fcf1822ffbc6887782b491044d5e34124) = Some (bit false).
Proof. vm_compute. reflexivity. Qed.

Example fe_is_zero_10 : jet_sem FeIsZero (encode 8 0x4067c3584ee207f8da94e3e8ab73738fcf1822ffbc6887782b491044d5e34124) = Some (bit false).
Proof. vm_compute. reflexivity. Qed.

Example scalar_negate_11 : jet_sem ScalarNegate (encode 8 0xffed9235288bc781ae66267594c9c9500925e4749b575bd13653f8dd9b1f282e) = Some (encode 8 0x126dcad774387e5199d98a6b3636aeb188f87213f1446a897e65af35171913).
Proof. vm_compute. reflexivity. Qed.

Example scalar_is_zero_11 : jet_sem ScalarIsZero (encode 8 0xffed9235288bc781ae66267594c9c9500925e4749b575bd13653f8dd9b1f282e) = Some (bit false).
Proof. vm_compute. reflexivity. Qed.

Example fe_is_zero_11 : jet_sem FeIsZero (encode 8 0xffed9235288bc781ae66267594c9c9500925e4749b575bd13653f8dd9b1f282e) = Some (bit false).
Proof. vm_compute. reflexivity. Qed.

Example scalar_negate_12 : jet_sem ScalarNegate (encode 8 0x82523e86feac7eb7dc38f519b91751dacdbd47d364be8049a372db8f6e405d93) = Some (encode 8 0x7dadc1790153814823c70ae646e8ae23ecf195134a8a1ff21c5f82fd61f5e3ae).
Proof. vm_compute. reflexivity. Qed.

Example scalar_is_zero_12 : jet_sem ScalarIsZero (encode 8 0x82523e86feac7eb7dc38f519b91751dacdbd47d364be8049a372db8f6e405d93) = Some (bit false).
Proof. vm_compute. reflexivity. Qed.

Example fe_is_zero_12 : jet_sem FeIsZero (encode 8 0x82523e86feac7eb7dc38f519b91751dacdbd47d364be8049a372db8f6e405d93) = Some (bit false).
Proof. vm_compute. reflexivity. Qed.

Example is_zero_64_0 : jet_sem IsZero64 (encode 6 0x0) = Some (bit true).
Proof. vm_compute. reflexivity. Qed.

Example is_zero_64_1 : jet_sem IsZero64 (encode 6 0x1) = Some (bit false).
Proof. vm_compute. reflexivity. Qed.

Example is_zero_64_2 : jet_sem IsZero64 (encode 6 0x8000000000000000) = Some (bit false).
Proof. vm_compute. reflexivity. Qed.

Example is_zero_64_3 : jet_sem IsZero64 (encode 6 0xffffffffffffffff) = Some (bit false).
Proof. vm_compute. reflexivity. Qed.

Example is_zero_64_4 : jet_sem IsZero64 (encode 6 0x5f3f57ebf30b94fa) = Some (bit false).
Proof. vm_compute. reflexivity. Qed.

Example and_8_0 : jet_sem And8 (VPair (encode 3 0x8b) (encode 3 0xef)) = Some (encode 3 0x8b).
Proof. vm_compute. reflexivity. Qed.

Example and_8_1 : jet_sem And8 (VPair (encode 3 0x71) (encode 3 0x80)) = Some (encode 3 0x0).
Proof. vm_compute. reflexivity. Qed.

Example and_8_2 : jet_sem And8 (VPair (encode 3 0x44) (encode 3 0xe6)) = Some (encode 3 0x44).
Proof. vm_compute. reflexivity. Qed.

Example and_8_3 : jet_sem And8 (VPair (encode 3 0x9) (encode 3 0xde)) = Some (encode 3 0x8).
Proof. vm_compute. reflexivity. Qed.

Example and_8_4 : jet_sem And8 (VPair (encode 3 0x7) (encode 3 0x5d)) = Some (encode 3 0x5).
Proof. vm_compute. reflexivity. Qed.

Example and_8_5 : jet_sem And8 (VPair (encode 3 0x77) (encode 3 0xee)) = Some (encode 3 0x66).
Proof. vm_compute. reflexivity. Qed.

Example sha_256_iv_0 : jet_sem Sha256Iv VUnit = Some (encode 8 0x6a09e667bb67ae853c6ef372a54ff53a510e527f9b05688c1f83d9ab5be0cd19).
Proof. vm_compute. reflexivity. Qed.
