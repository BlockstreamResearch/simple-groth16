#!/usr/bin/env python3
"""The BLS12-381 Groth16 verifier on a circom circuit, through the tools as a user runs them
(examples/multiplier_bls12381: the key, proofs and leaves that tools/demo.py setup --curve bls12381 and
prove made with circom and snarkjs).

    python3 tests/test_bls_example.py [quick]

tools/groth16_snarkjs.py writes the program bound to the transaction, and the witness of the proof for the
harness's dummy sighash with the padding it measures by running the program.  hand then runs the bound
program: that witness is accepted at the cost the tool printed, within the budget of its input; the
witness of a valid proof for another sighash, which the tool makes as readily, is rejected by the program.
`quick` gives the padding instead of measuring it and skips hand.
"""

import contextlib
import importlib.util
import io
import json
import os
import re
import sys
import tempfile
import time

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import harness

from groth.bls12_381 import ref as B
from groth.bls12_381 import snarkjs as S
from groth.core import binding
from groth.core.budget import budget_ok

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')
EXAMPLE = os.path.join(ROOT, 'examples', 'multiplier_bls12381')
DUMMY_SIGHASH = '9ef140b9bd336a9c5f00476986ac6a42cbadba9edd3de4b7fe36b5490fd0754a'  # hand's (deploy sighash dummy)
QUICK = 'quick' in sys.argv[1:]
PAD = 134  # what the tool measures for this key (quick)


def load(name):
    spec = importlib.util.spec_from_file_location(name, os.path.join(ROOT, 'tools', name + '.py'))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def files(suffix=''):
    return [os.path.join(EXAMPLE, n) for n in ('verification_key.json', f'proof{suffix}.json', f'public{suffix}.json')]


def read(path):
    with open(path) as f:
        return json.load(f)


def tool(T, argv):
    """What the tool prints."""
    out = io.StringIO()
    with contextlib.redirect_stdout(out):
        T.main(argv)
    return out.getvalue()


def main():
    # the fixtures: each proof verifies, and its public signal is the root of its sighash and c
    key = S.groth16_key(read(files()[0]))
    for suffix in ('', '_other_sighash'):
        proof, inputs = S.groth16_proof(read(files(suffix)[1])), S.public_signals(read(files(suffix)[2]))
        leaves = read(os.path.join(EXAMPLE, f'leaves{suffix}.json'))
        assert B.groth16_verify(key, proof, inputs), suffix
        assert (leaves['sighash'] == DUMMY_SIGHASH) == (suffix == ''), 'the first proof is for the dummy sighash'
        root = binding.root([bytes.fromhex(leaves['sighash']), *(int(v) for v in leaves['values'])])
        assert inputs == [binding.public_signal(root, binding.SIGNAL_BITS)], suffix
    print('the proofs verify, and their signals are the roots of their leaves')
    T = load('groth16_snarkjs')
    with tempfile.TemporaryDirectory() as tmp:
        out, other = os.path.join(tmp, 'v'), os.path.join(tmp, 'other')
        t0 = time.time()
        said = tool(T, ['program', files()[0], '--values', '1', '--out', out])
        assert 'BLS12-381, 1 public input, bound to the transaction (tree depth 1)' in said, said
        leaves = ['--leaves', os.path.join(EXAMPLE, 'leaves.json')]
        said = tool(T, ['witness', *files(), *leaves, '--out', out] + (['--pad', str(PAD)] if QUICK else []))
        found = re.search(r'the proof verifies; (\d+) blocks of padding, cost ([\d,]+) mWU', said)
        assert found, said
        pad, cost = int(found.group(1)), int(found.group(2).replace(',', ''))
        print(f'the tool: {pad} blocks of padding, cost {cost:,} mWU ({time.time() - t0:.0f}s)')
        leaves = ['--leaves', os.path.join(EXAMPLE, 'leaves_other_sighash.json')]
        tool(T, ['witness', *files('_other_sighash'), *leaves, '--pad', str(pad), '--out', other])
        with open(out + '.simpl') as f:
            text = f.read()
        witness, replayed = read(out + '.w0.json'), read(other + '.w0.json')
    if QUICK:
        return
    t0 = time.time()
    results = harness.run('bls_example', text, witness, multi=[replayed])
    r = harness.expect_ok(results[0], 'the proof for the transaction')
    assert r['cost'] == cost, (r['cost'], cost)
    assert budget_ok(r['cost'], r['program_bytes'], r['witness_bytes']), 'budget'
    harness.expect_rejected(results[1], 'a proof for another sighash')
    print(
        f'the bound program accepts the proof: cost {r["cost"]:,} mWU, program {r["program_bytes"]:,} B + witness '
        f'{r["witness_bytes"]:,} B, within its budget; a proof for another sighash rejected as expected '
        f'({time.time() - t0:.0f}s)'
    )


if __name__ == '__main__':
    main()
    print('all ok')
