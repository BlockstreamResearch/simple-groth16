#!/usr/bin/env python3
"""Write theories/Tests/Sha256Tests.v: SHA-256 (theories/Simplicity/Sha256.v) and the
sha_256_ctx_8_* jets checked against Python's hashlib; or, with --jets, theories/Tests/JetTests.v: the jets
that BLS12-381's program added to theories/Simplicity/Jets.v, checked against Python's integers.

    gen_tests.py theories/Tests/Sha256Tests.v
    gen_tests.py --jets theories/Tests/JetTests.v

The random values use a fixed seed, so each file is the same on every run.
"""

from __future__ import annotations

import hashlib
import math
import random
import sys

HEADER = '''(** * Tests of the level-0 model against Python's hashlib

    SHA-256 ([Sha256.v]) on known messages, and the [sha_256_ctx_8_*] jets on sequences of adds
    of every size, which cross block boundaries with every buffer length.  Each expected digest
    is hashlib's ([tools/gen_tests.py] writes this file). *)

From Stdlib Require Import ZArith List.
From Common Require Import Simplicity.Value Simplicity.Sha256 Simplicity.Jets Simplicity.Term.
Import ListNotations.
Open Scope Z_scope.
'''

RUN_ADDS = '''(** [run_adds [(n, x); ...]]: init, add_(2^n) x for each, finalize. *)
Fixpoint adds (ctx : option value) (xs : list (nat * Z)) : option value :=
  match ctx, xs with
  | Some c, (n, x) :: xs' => adds (jet_sem (Sha256Ctx8Add n) (VPair c (encode (n + 3) x))) xs'
  | _, _ => ctx
  end.
Definition run_adds (xs : list (nat * Z)) : option value :=
  match adds (jet_sem Sha256Ctx8Init VUnit) xs with
  | Some c => jet_sem Sha256Ctx8Finalize c
  | None => None
  end.
'''


def z(b: bytes) -> str:
    return '0x' + (b.hex() or '0')


JET_HEADER = '''(** * Tests of the jets BLS12-381's program added, against Python

    [scalar_negate], [scalar_is_zero], [fe_is_zero], [is_zero_64], [and_8] and [sha_256_iv] ([Jets.v]) on
    edge cases and random words, as Simplicity's C computes them ([jets-secp256k1.c]: the input is read reduced,
    mod n_s or p_s; [jets.c]).  Each expected value is Python's ([tools/gen_tests.py --jets] writes this file).
    [sha_256_iv] is checked against its definition in FIPS 180-4: the first 32 bits of the fractional parts of
    the square roots of the first 8 primes. *)

From Stdlib Require Import ZArith.
From Common Require Import Simplicity.Value Simplicity.Sha256 Simplicity.Jets.
Open Scope Z_scope.
'''

P_S = 2**256 - 2**32 - 977
N_S = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141


def jet_tests(out: str) -> None:
    rng = random.Random(2)
    lines = [JET_HEADER]

    def ex(name: str, lhs: str, rhs: str) -> None:
        lines.append(f'Example {name} : {lhs} = {rhs}.\nProof. vm_compute. reflexivity. Qed.\n')

    def bit(b: bool) -> str:
        return f'Some (bit {"true" if b else "false"})'

    words = [0, 1, N_S - 1, N_S, N_S + 1, P_S - 1, P_S, P_S + 1, 2**256 - 1] + [rng.getrandbits(256) for _ in range(4)]
    for i, a in enumerate(words):
        ex(f'scalar_negate_{i}', f'jet_sem ScalarNegate (encode 8 {a:#x})', f'Some (encode 8 {(-a) % N_S:#x})')
        ex(f'scalar_is_zero_{i}', f'jet_sem ScalarIsZero (encode 8 {a:#x})', bit(a % N_S == 0))
        ex(f'fe_is_zero_{i}', f'jet_sem FeIsZero (encode 8 {a:#x})', bit(a % P_S == 0))
    for i, a in enumerate([0, 1, 2**63, 2**64 - 1, rng.getrandbits(64)]):
        ex(f'is_zero_64_{i}', f'jet_sem IsZero64 (encode 6 {a:#x})', bit(a == 0))
    for i in range(6):
        a, b = rng.getrandbits(8), rng.getrandbits(8)
        ex(f'and_8_{i}', f'jet_sem And8 (VPair (encode 3 {a:#x}) (encode 3 {b:#x}))', f'Some (encode 3 {a & b:#x})')
    primes = [2, 3, 5, 7, 11, 13, 17, 19]
    iv = 0
    for q in primes:  # floor(frac(sqrt(q)) 2^32) = floor(sqrt(q 2^64)) mod 2^32
        iv = (iv << 32) | (math.isqrt(q << 64) & 0xFFFFFFFF)
    ex('sha_256_iv_0', 'jet_sem Sha256Iv VUnit', f'Some (encode 8 {iv:#x})')
    with open(out, 'w') as f:
        f.write('\n'.join(lines))


def main(argv: list[str]) -> None:
    if len(argv) == 3 and argv[1] == '--jets':
        jet_tests(argv[2])
        return
    if len(argv) != 2:
        sys.exit(__doc__)
    rng = random.Random(1)
    lines = [HEADER]
    for i, msg in enumerate([b'abc', b'', bytes(64), bytes(range(200)), b'x' * 55, b'y' * 56]):
        digest = z(hashlib.sha256(msg).digest())
        lines.append(f'Example sha256_{i} : sha256 {z(msg)} {len(msg)} = {digest}.\nProof. vm_compute. reflexivity. Qed.\n')
    lines.append(RUN_ADDS)
    for t in range(6):
        ns = [rng.randrange(0, 10) for _ in range(rng.randrange(1, 9))]
        chunks = [bytes(rng.randrange(256) for _ in range(1 << n)) for n in ns]
        digest = hashlib.sha256(b''.join(chunks)).digest()
        xs = '; '.join(f'({n}%nat, {z(c)})' for n, c in zip(ns, chunks))
        lines.append(
            f'Example ctx8_{t} : run_adds [{xs}] = Some (encode 8 {z(digest)}).\nProof. vm_compute. reflexivity. Qed.\n'
        )
    # the contract's sha256_node on the fixture's leaves (fixtures/multiplier/leaves.json)
    sig = bytes.fromhex('1ecb73d4243684da26c6b81bcfe54081c4ef6b4ebdac19b47355f65b9889ada3')
    c = (21).to_bytes(32, 'big')
    root = z(hashlib.sha256(sig + c).digest())
    lines.append(
        "(** The contract's [sha256_node] on the fixture's leaves: its root. *)\n"
        f'Example node_root : run_adds [(5%nat, {z(sig)}); (5%nat, {z(c)})] = Some (encode 8 {root}).\n'
        'Proof. vm_compute. reflexivity. Qed.\n'
    )
    # sha_256_block: one block from the IV is SHA-256 of a message that fits in it, padded
    blk = b'abc' + b'\x80' + bytes(52) + (24).to_bytes(8, 'big')
    lines.append(
        '(** [sha_256_block] from the IV on the padded block of "abc": its SHA-256. *)\n'
        f'Example block_0 : jet_sem Sha256Block (VPair (encode 8 IV) (encode 9 {z(blk)})) = Some (encode 8 {z(hashlib.sha256(b"abc").digest())}).\n'
        'Proof. vm_compute. reflexivity. Qed.\n'
    )
    with open(argv[1], 'w') as f:
        f.write('\n'.join(lines))


if __name__ == '__main__':
    main(sys.argv)
