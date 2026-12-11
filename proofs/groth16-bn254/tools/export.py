#!/usr/bin/env python3
"""The Groth16 verifier as a closed Simplicity function, `export : (main, hints) -> 1`, and its witness: the program
the proofs are about.

    export.py program verification_key.json out.simpl
    export.py witness <dir> out.wit

This is the export of simplicityhl-simple-groth16 (tools/groth16.py, from which ClosedSym and ClosedGroth16 are copied
unchanged), which SimplicityHL imports as `extern fn groth16_verify`: simple-groth16's verifier with its 89 witness
nodes (the Miller loop's 88 leaves and Q) read from the input instead, and without a transaction binding (the
contract's wrapper checks it).  <dir> holds verification_key.json, proof.json, public.json and leaves.json; the witness
file has the values MAIN, HINTS and SIBLING, as SimplicityHL's witness files do.
"""

from __future__ import annotations

import argparse
import json
import os
import sys
from typing import Any

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))))

from groth.core import binding, snarkjs  # noqa: E402
from groth.core import bn254 as B  # noqa: E402
from groth.core import fp as F  # noqa: E402
from groth.core import pairing as PC  # noqa: E402
from groth.core.dsl import CheckFailed, balanced, ensure, wbalanced, wpair  # noqa: E402
from groth.core.fp import Val  # noqa: E402
from groth.core.sym import E, Num, Sym, flat, words  # noqa: E402
from groth.groth16 import Groth16  # noqa: E402


class ClosedSym(Sym):
    """simple-groth16's program reads 89 witness nodes (the Miller loop's 88 leaves and Q), but `extern fn`
    takes closed functions only: here each witness node is a projection of the input instead."""

    def __init__(self, env_width: int) -> None:
        super().__init__(env_width)
        self.bound: dict[str, E] = {}
        self.read: set[str] = set()

    def witness(self, name: str, ty: str, width: int) -> E:
        ensure(name not in self.read and self.bound[name].w == width, f'witness {name}')
        self.read.add(name)
        return self.bound[name]


class ClosedGroth16(Groth16):
    """The Groth16 verifier of vk, unbound, as `export : (main, hints) -> 1`."""

    def __init__(self, fp: F.Fp, vk: dict[str, Any]) -> None:
        super().__init__(fp, vk, b=PC.bounds(), depth=0, sighash_input=False)
        self.q_shape = [words(k) for k in PC.blocks(self.pc.prover.n_q)]
        self.shape = [self.witness_shape()[0], [[PC.leaf_shape(c) for c in PC.COMMIT], self.q_shape]]

    def program(self) -> E:
        """PairingCheck.program, with the hints carried into the Miller loop's environment."""
        be, pc = self.be, self.pc
        be.env[0] = sum(e.w for e in flat(self.shape))

        (scalars, ((pts, ac), rz)), hints = be._unpack('', self.shape)
        s0 = pc.setup({'x': [Val(a, B.R - 1) for a in scalars], 'words': scalars}, pts, ac, rz)
        state = [pc.state_shape(), words(len(PC.END))]

        def loop(a: Any) -> E:
            (st0, end), rza, (leaves, q) = a
            be.bound = {**dict(zip(PC.LEAF_NAMES, map(be.subtree, leaves))), PC.Q_NAME: be.subtree(q)}

            st = pc.loop(be.subtree(st0), None)
            qa = be.witness(PC.Q_NAME, PC.q_type(pc.prover.n_q), 256 * pc.prover.n_q)
            env = be.pack([st, be.subtree(end), qa, be.subtree(rza)])
            return be.with_env(env, [*state, self.q_shape, words(2)], lambda a: pc.final(*a))

        env = be.pack([s0, be.subtree(rz), be.subtree(hints)])
        chk = be.with_env(env, [state, words(2), self.shape[1]], loop)
        return be.checks([chk] + [self.cv.lt_const_check(Val(a, 0), B.R).e for a in scalars])  # a_i < r

    def witness_file(self, wit: dict[str, Any], sibling: bytes) -> dict[str, Any]:
        nodes = PC.witness_nodes(wit)
        hints = wpair(wbalanced([nodes[nm] for nm in PC.LEAF_NAMES]), nodes[PC.Q_NAME])

        return {
            'MAIN': {'value': hl_value(self.witness_value(wit)['w_in']), 'type': hl_type(self.shape[0])},
            'HINTS': {'value': hl_value(hints), 'type': hl_type(self.shape[1])},
            'SIBLING': {'value': '0x' + sibling.hex(), 'type': 'u256'},
        }


def tree(shape: Any, leaf: str, pair: str) -> str:
    """A shape (a 256-bit word or a list) as the generator's balanced tree of nested pairs."""

    if isinstance(shape, E):
        return leaf
    return balanced([tree(s, leaf, pair) for s in shape], lambda a, b: pair.format(a, b))


def hl_type(shape: Any) -> str:
    return tree(shape, 'u256', '({}, {})')


def hl_value(spec: dict[str, Any]) -> str:
    if 'w' in spec:
        return '0x' + spec['w']
    return '({}, {})'.format(*map(hl_value, spec['p']))


def program(vk_path: str, simpl: str) -> None:
    be = ClosedSym(0)
    g = ClosedGroth16(F.Fp(be), snarkjs.groth16_key(snarkjs.load(vk_path)))

    body = g.program()
    ensure(be.read == set(PC.LEAF_NAMES) | {PC.Q_NAME}, 'every leaf and Q is read')
    ensure(all(expr not in ('witness', 'disconnect') for _, expr, _ in be.em.defs), 'the program is closed')

    be.em.define('export', body.t, f'{tree(g.shape, "2^256", "({} * {})")} -> 1')
    os.makedirs(os.path.dirname(simpl) or '.', exist_ok=True)
    with open(simpl, 'w') as f:
        f.write(be.em.text())

    print(f'wrote {simpl}')


def load(d: str) -> tuple[Any, ...]:
    """The key, proof, public inputs, sighash, public value c and its leaf, from <d>, checked."""
    vk, proof, public, leaves = (snarkjs.load(os.path.join(d, f'{n}.json')) for n in ('verification_key', 'proof', 'public', 'leaves'))
    vk = snarkjs.groth16_key(vk)
    proof = snarkjs.groth16_proof(proof)
    inputs = snarkjs.public_signals(public)

    sighash = bytes.fromhex(leaves['sighash'])
    (value,) = [int(v) for v in leaves['values']]
    sibling = binding.leaf(value)

    ensure(inputs == [binding.bound_signal(sighash, [sibling])], 'the leaves do not give the public signal')
    ensure(B.groth16_verify(vk, proof, inputs), 'the proof does not verify')

    return vk, proof, inputs, sighash, value, sibling


def witness(d: str, out: str) -> None:
    vk, proof, inputs, _, _, sibling = load(d)
    g = ClosedGroth16(F.Fp(Num()), vk)
    with open(out, 'w') as f:
        json.dump(g.witness_file(g.witness(proof, inputs), sibling), f, indent=1)
        f.write('\n')

    print(f'wrote {out}')


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest='command', required=True)

    p = sub.add_parser('program', help='the closed verifier')
    p.add_argument('vk', help="the circuit's verification_key.json (snarkjs)")
    p.add_argument('simpl', help='where to write the verifier, `export : (main, hints) -> 1`')

    p = sub.add_parser('witness', help='the witness file of a proof')
    p.add_argument('dir', help='a folder with verification_key.json, proof.json, public.json and leaves.json')
    p.add_argument('out', help='where to write the witness file: MAIN, HINTS and SIBLING')

    a = ap.parse_args()
    try:
        if a.command == 'program':
            program(a.vk, a.simpl)
        else:
            witness(a.dir, a.out)
    except CheckFailed as e:
        sys.exit(f'export.py: {e}')
