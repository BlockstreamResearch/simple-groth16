#!/usr/bin/env python3
"""The whole BLS12-381 verifier (groth/bls12_381/verifier.py) on a synthetic key.  A wrong public input and
a tampered proof must be rejected, with the challenges as they were and sealed again (anyone can recompute
r, Q and z), and so must an input above r that the tables alone cannot tell from the right one.  With the
padding `pad_for` gives, the budget of the input must cover the cost.

    python3 tests/test_bls_groth16.py             # one public input (SEED=7: the synthetic key)
    INPUTS=2 python3 tests/test_bls_groth16.py    # two
"""

import os
import sys
import time

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import harness

from groth.bls12_381 import fp as F
from groth.bls12_381 import ref as B
from groth.bls12_381.verifier import Groth16
from groth.core.budget import budget_ok
from groth.core.dsl import CheckFailed
from groth.core.sym import Num
from groth.fflonk.verifier import PAD_BLOCK


def sealed(g, values, xs, holds):
    """The witness of the values sealed for the inputs xs; `holds`: whether the relations hold."""
    pr = g.pc.prover
    try:
        pr.seal(values, xs, check=True)
        assert holds, 'the relations hold'
    except CheckFailed:
        assert not holds, 'the relations do not hold'
    w = pr.seal(values, xs, check=False)
    w['scalars'] = list(xs)
    return w


def main():
    n = int(os.environ.get('INPUTS', '1'))
    vk, proof, inputs = B.groth16_instance(n, seed=int(os.environ.get('SEED', '7')))
    assert B.groth16_verify(vk, proof, inputs)
    gn = Groth16(F.Fp(Num()), vk)
    t0 = time.time()
    wit = gn.witness(proof, inputs)
    print(f'witness in {time.time() - t0:.1f}s: {len(wit["leaves"])} leaves, {len(wit["q"])} elements of Q')
    assert gn.witness((proof[0], proof[1], B.g1_add(proof[2], B.G1_GEN)), inputs) is None, (
        'a wrong proof has no witness'
    )
    gn.verify(gn.num_input(wit))
    print('numeric model ok')
    t0 = time.time()
    text, g, estimate = Groth16.compile(vk)
    print(f'program generated in {time.time() - t0:.1f}s')
    # rejections, as in tests/test_groth16.py: not sealed again (the challenge rejects them), and sealed
    # again, so that the challenges pass: the wrong input (the tables give other factors: the identity),
    # the tampered proof (the identity), the input plus 2^255 (the tables read bits 0..254: only the range
    # check) and, when it fits in 255 bits, the input plus r (the same factors: only the range check).
    vals, x0 = wit['values'], inputs[0]
    pairs = [(B.g1_neg(proof[0]), proof[1]), (proof[2], vk['delta'])]
    wrong = [(x0 + 1) % B.R] + inputs[1:]
    C2 = B.g1_add(proof[2], B.G1_GEN)
    bad = [
        ('wrong input', dict(wit, scalars=wrong)),
        ('tampered proof', dict(wit, points=wit['points'][:6] + [F.to_mont(C2[0]), F.to_mont(C2[1])])),
        ('wrong input, sealed', sealed(gn, vals, wrong, True)),
        ('tampered proof, sealed', sealed(gn, dict(vals, C=C2), inputs, False)),
        ('input + 2^255, sealed', sealed(gn, vals, [x0 + 2**255] + inputs[1:], True)),
        # an element of the witness above 2^384: the same field element, plus 2^128 rho
        ('element above 2^384', dict(wit, ac=[wit['ac'][0] + (F.RHO << 128)] + wit['ac'][1:])),
    ]
    if x0 + B.R < 2**255:
        alias = [x0 + B.R] + inputs[1:]
        bad.append(('input + r, sealed', sealed(gn, gn.pc.prover.values(pairs, alias), alias, True)))
    for label, w in bad:
        expect = (
            'range check'
            if label.startswith('input +')
            else 'a witness element above 2^384'
            if label.startswith('element')
            else 'verify failed'
        )
        try:
            gn.verify(gn.num_input(w))
            raise AssertionError(f'the numeric model accepted the {label}')
        except CheckFailed as e:
            assert str(e) == expect, (label, str(e), expect)
    print('numeric model rejects the wrong witnesses')
    if os.environ.get('NUM_ONLY'):
        return
    t0 = time.time()
    name = f'bls_groth16_{n}'
    results = harness.run(name, text, g.witness_value(wit), multi=[g.witness_value(w) for _, w in bad])
    r = harness.expect_ok(results[0], 'groth16')
    assert r['cost'] == g.cost(estimate, 0), (r['cost'], g.cost(estimate, 0))
    for (label, _), res in zip(bad, results[1:]):
        harness.expect_rejected(res, label)
        print(f'{label:24} rejected as expected')
    print(
        f'groth16 on BLS12-381 ({n} input{"s" if n > 1 else ""}) cost {r["cost"]:,} before padding  '
        f'prog {r["program_bytes"]} B  witness {r["witness_bytes"]} B  cells {r.get("cells"):,}  '
        f'text {len(text) // 1024} KB  ({time.time() - t0:.0f}s for {len(results)} runs)'
    )
    for part, cst in g.parts.items():
        print(f'{part:48} {cst:>12,}')
    for fn, cst in g.pc.costs.items():
        print(f'  {fn:46} {cst:>12,}')
    # with padding, the budget of the input covers the cost
    pad = g.pad_for(estimate, r['program_bytes'], r['witness_bytes'])
    rp = harness.expect_ok(harness.run(name, text, g.witness_value(wit, pad)), 'padded')
    assert rp['cost'] == g.cost(estimate, pad), (rp['cost'], g.cost(estimate, pad))
    assert budget_ok(rp['cost'], rp['program_bytes'], rp['witness_bytes']), 'budget'
    weight = rp['program_bytes'] + rp['witness_bytes'] + 33 + 9
    print(
        f'with {pad} blocks of padding ({pad * PAD_BLOCK:,} B): cost {rp["cost"]:,} mWU, program '
        f'{rp["program_bytes"]:,} B + witness {rp["witness_bytes"]:,} B: the input weighs about {weight:,} WU '
        f'and its budget covers the cost'
    )


if __name__ == '__main__':
    main()
