#!/usr/bin/env python3
"""Write theories/Tests/Sha256Tests.v: SHA-256 (theories/Simplicity/Sha256.v) and the
sha_256_ctx_8_* jets checked against Python's hashlib.

    gen_tests.py theories/Tests/Sha256Tests.v

The random adds use a fixed seed, so the file is the same on every run.
"""

from __future__ import annotations

import hashlib
import random
import sys

HEADER = '''(** * Tests of the level-0 model against Python's hashlib

    SHA-256 ([Sha256.v]) on known messages, and the [sha_256_ctx_8_*] jets on sequences of adds
    of every size, which cross block boundaries with every buffer length.  Each expected digest
    is hashlib's ([tools/gen_tests.py] writes this file). *)

From Stdlib Require Import ZArith List.
From Groth16 Require Import Simplicity.Value Simplicity.Sha256 Simplicity.Jets Simplicity.Term.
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


def main(argv: list[str]) -> None:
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
