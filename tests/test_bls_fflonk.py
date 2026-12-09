#!/usr/bin/env python3
"""The fflonk verifier on BLS12-381 (groth/bls12_381/fflonk.py) on the proofs in examples/fflonk_bls12381.

    python3 tests/test_bls_fflonk.py [quick]

As tests/test_fflonk.py.  The reference (groth/fflonk/reference.py on this curve) accepts each proof in
its transcript's mode only and rejects a tampered evaluation or public input; the key parser refuses a key
with BN254's constants (what snarkjs's own setup writes); the opening the program is generated from agrees
with the reference.  Then the program bound to the transaction runs in hand: the honest witness at the
estimated cost, the padded witness within its budget, and tampered witnesses, which must be rejected: an
evaluation, a challenge word, a public input, an inverse hint (changed, and with its top bit set), a
column word, the scalar v (the pairing check's public input), each hint of an MSM step, the inverse of its running product, a coordinate (changed, and plus p), the pairing check's
points and one of its committed values, and a valid proof for another sighash.  `quick` skips the program.

The proofs bind the harness's dummy sighash: circuits/multiplier_fflonk.circom with a = 3, b = 7, compiled
for BLS12-381 (circom -p bls12381) and proved by tools/snarkjs_bls12381.mjs.
"""

import copy
import json
import os
import sys
import time

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import harness

from groth.bls12_381 import fflonk as FF
from groth.bls12_381 import ref as B
from groth.bls12_381 import snarkjs
from groth.core.dsl import CheckFailed
from groth.fflonk import reference as ref
from groth.fflonk.verifier import N_INV_FIXED

EX = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'examples', 'fflonk_bls12381')
DUMMY_SIGHASH = bytes.fromhex('9ef140b9bd336a9c5f00476986ac6a42cbadba9edd3de4b7fe36b5490fd0754a')
QUICK = 'quick' in sys.argv[1:]


def load(name):
    with open(os.path.join(EX, name)) as f:
        return json.load(f)


VK = snarkjs.fflonk_key(load('verification_key.json'))
PUB = snarkjs.public_signals(load('public.json'))
PROOFS = {m: snarkjs.fflonk_proof(load(f'proof_{m}.json')) for m in ref.MODES}
PROOF = PROOFS[FF.MODE]


def reference():
    for m in ref.MODES:
        other = 'sha256' if m == 'keccak' else 'keccak'
        assert ref.verify(m, VK, PROOFS[m], PUB, FF.Bls12381)['ok'], m
        assert not ref.verify(other, VK, PROOFS[m], PUB, FF.Bls12381)['ok'], m
    bad = dict(PROOF)
    bad['a'] = (bad['a'] + 1) % B.R
    assert not FF.verify(VK, bad, PUB)['ok']
    assert not FF.verify(VK, PROOF, [PUB[0], PUB[1], PUB[2] + 1])['ok']
    # a key with BN254's cube roots, as snarkjs's own fflonk setup writes on every curve
    j = load('verification_key.json')
    for k, v in (('w3', 21888242871839275217838484774961031246154997185409878258781734729429964517155), ('wr', 1)):
        try:
            snarkjs.fflonk_key({**j, k: str(v)})
            raise AssertionError(f'a key with a wrong {k}')
        except CheckFailed:
            pass
    w = FF.witness(VK, PROOF, PUB)  # checks the opening against the reference, and the MSM against A1
    assert w is not None and len(w['inv']) == N_INV_FIXED + max(1, VK['nPublic'])
    print('reference: each proof verifies in its mode only; the opening and the MSM agree with it')


def tampered(w):
    """(label, witness) pairs, each of which the program must reject."""
    out = []

    def case(label, fn):
        w2 = copy.deepcopy(w)
        fn(w2)
        out.append((label, w2))

    case('an evaluation', lambda w2: w2['ev'].__setitem__(8, (w2['ev'][8] + 1) % B.R))
    case('a challenge word', lambda w2: w2['ch'].__setitem__(0, (w2['ch'][0] + 1) % B.R))
    case('a challenge word plus r', lambda w2: w2['ch'].__setitem__(4, w2['ch'][4] + B.R))
    case('a public input', lambda w2: w2['pub'].__setitem__(2, w2['pub'][2] + 1))
    case('an inverse hint', lambda w2: w2['inv'].__setitem__(3, (w2['inv'][3] + 1) % B.R))
    case('a column word', lambda w2: w2['cols'].__setitem__(1, w2['cols'][1] ^ 4))
    case('the scalar v', lambda w2: w2.__setitem__('v', (w2['v'] + 1) % B.R))
    step = lambda i: lambda w2: w2['var']['steps'][40][0].__setitem__(i, (w2['var']['steps'][40][0][i] + 1) % B.P)
    for i, what in enumerate(('d_1', 'lambda_2', 'lambda')):
        case(f"an MSM step's {what}", step(i))
    case(
        "the inverse of the MSM's running product",
        lambda w2: w2['var'].__setitem__('z', [(w2['var']['z'][0] + 1) % B.P]),
    )
    case('a coordinate', lambda w2: w2['pts'].__setitem__(1, (w2['pts'][1][0], w2['pts'][1][1] ^ 1)))
    # the same point with a coordinate that is not canonical: the transcript would hash other bytes
    case('a coordinate plus p', lambda w2: w2['pts'].__setitem__(2, (w2['pts'][2][0] + B.P, w2['pts'][2][1])))
    flip = lambda i: lambda w2: w2['pairing']['points'].__setitem__(i, w2['pairing']['points'][i] ^ 1)
    case("the pairing's -(T + var_offset)", flip(1))  # no longer the MSM's result
    case("the pairing's W2", flip(2))  # no longer on the curve
    case('a committed value', lambda w2: w2['pairing']['leaves'][-1].__setitem__(0, w2['pairing']['leaves'][-1][0] ^ 1))
    return out


def spec_bytes(spec):
    """The bytes of a witness value spec."""
    if 'w' in spec:
        return len(spec['w']) // 2
    return sum(spec_bytes(x) for x in spec['p'])


def hint_top_bit(value):
    """The witness values with the top bit of an inverse hint set: the same hint plus 2^255 (mod 2^256)."""
    v = copy.deepcopy(value)
    node = v['w_in']['p'][1]['p'][0]['p'][0]  # the inverses: part 4 of 8
    while 'p' in node:
        node = node['p'][0]
    node['w'] = f'{int(node["w"], 16) | 1 << 255:064x}'
    return v


def program():
    t0 = time.time()
    text, g, estimate = FF.Fflonk.compile(VK, bind=True)
    w = g.witness(PROOF, PUB, DUMMY_SIGHASH)
    try:
        g.witness(PROOF, PUB, bytes(32))
        raise AssertionError('a witness for the wrong sighash')
    except CheckFailed:
        pass
    plain = g.witness_value(w)
    values = [json.dumps(v, sort_keys=True) for v in plain.values()]
    assert len(values) == len(set(values)), 'two witness nodes with the same value'
    bad = [(label, g.witness_value(x)) for label, x in tampered(w)]
    bad.append(('an inverse hint with its top bit', hint_top_bit(plain)))
    other = snarkjs.fflonk_proof(load('proof_sha256_other_sighash.json'))
    pub2 = snarkjs.public_signals(load('public_other_sighash.json'))
    bad.append(('another sighash', g.witness_value(g.witness(other, pub2, bytes(reversed(DUMMY_SIGHASH))))))
    # padding as if the pruned program were 110 kB, less than it is: more padding than it needs (and
    # nearly all there is: the program offers 511 blocks)
    unpadded = sum(spec_bytes(v) for k, v in plain.items() if not k.startswith('wpad'))
    pad = g.pad_for(estimate, 110_000, unpadded)
    results = harness.run(
        'bls_fflonk', text, plain, multi=[g.witness_value(w, pad)] + [v for _, v in bad], timeout=4 * 3600
    )
    r = harness.expect_ok(results[0], 'fflonk')
    assert r['cost'] == g.cost(estimate, 0), (r['cost'], g.cost(estimate, 0))
    rp = harness.expect_ok(results[1], 'fflonk, padded')
    budget = (rp['program_bytes'] + rp['witness_bytes'] + 33 + 9 + 50) * 1000  # as budget.budget_ok counts it
    assert rp['cost'] == g.cost(estimate, pad) <= budget, (rp['cost'], g.cost(estimate, pad), budget)
    for (label, _), res in zip(bad, results[2:]):
        harness.expect_rejected(res, f'fflonk: {label}')
        print(f'  {label:32} rejected as expected')
    parts = ', '.join(f'{k} {v / 1e6:.1f} M' for k, v in g.parts.items() if k != 'padding')
    print(
        f'fflonk on BLS12-381: cost {r["cost"]:,} mWU ({parts}), program {r["program_bytes"]:,} B, '
        f'witness {r["witness_bytes"]:,} B, cells {r["cells"]:,}; with {pad} blocks of padding: cost '
        f'{rp["cost"]:,} mWU, budget {budget:,} mWU ({time.time() - t0:.0f}s)'
    )


def main():
    reference()
    if QUICK:
        return
    program()
    print('all ok')


if __name__ == '__main__':
    main()
