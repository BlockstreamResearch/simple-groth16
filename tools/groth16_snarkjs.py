#!/usr/bin/env python3
"""Verifier program from a snarkjs verification key, and witness from a snarkjs proof.

    python3 tools/groth16_snarkjs.py program verification_key.json --values N --out build/x
    python3 tools/groth16_snarkjs.py witness verification_key.json proof.json public.json --leaves leaves.json --out build/x
    python3 tools/groth16_snarkjs.py program|witness ... --sighash-input [--sighash <64 hex digits>] --out build/x

`program` writes x.simpl (then `deploy compile` makes x.uprog and `deploy address` the output to fund).
`witness` writes x.w0.json for `deploy spend`; it verifies the proof first.

--values N (N >= 0): the circuit follows circuits/public_merkle.circom with PublicMerkleRoot(N), so its
one public signal is the Merkle root of the sighash and N values, and the program binds the proof to the
spending transaction.  The witness needs --leaves, a JSON file {"sighash": "<64 hex digits>", "values":
["<decimal>", ...]}, which also gives N.

--sighash-input (in place of --values and --leaves): the circuit's first public signal is the sighash of
the spending transaction with its top three bits cleared (binding.public_signal, as for a root), which the
program compares with the transaction's, and every public signal is a verifier input (about 6 M mWU and
12 to 14 kB each).  For circuits that cannot compute the Merkle root, such as Noir circuits converted to R1CS
(tools/noir_r1cs.py, circuits/noir/multiplier).  `witness` needs the sighash itself (--sighash), since
the signal lacks its top three bits.

--unbound (in place of the others): every public signal is a verifier input (about 6 M mWU and
12 to 14 kB each).  Nothing binds the transaction: anyone who sees a spend can reuse its witness in another
transaction to the same output, and the public inputs are whatever the spender proves.

--fix K=VALUE (with any of the three, and as often as needed): public signal K, counted from 0 as
public.json lists them, has the value VALUE (decimal, or hex with 0x) in every proof the program accepts.
The signal is compiled into the key (its point times VALUE joins IC_0), so it is no verifier input and
costs nothing.  For signals that are constants of a deployment: the hash of the program a wrapper circuit
proves, a version, an exit code.  The signals left are the verifier's inputs, and the binding applies to
them: one signal, the root, with --values; the sighash first with --sighash-input, so signal 0 cannot be
fixed then.  `witness` takes the same --fix, and refuses a proof whose public.json has another value there.

--signal-bits N (with --values or --sighash-input, on program and on witness): the bound signal is the low
N bits of the root, or of the sighash, N a multiple of 8 from 184 to 248, where the default keeps 253.  The
circuit must expose the same bits (PublicMerkleRootBits(n, N) in circuits/public_merkle.circom).  The
verifier pays for every 8 bits of the signal, so a shorter one is lighter: 47.6 kWU with 200 bits where
253 take 50.7.  What it costs is margin.  Another transaction with the same signal takes 2^N work to find,
which is ample; two transactions with one signal take 2^(N/2), 2^100 for 200 bits where 253 give 2^126.
That second number matters when someone other than the prover has a say in the transaction or in the
values behind the root.  Below 184 bits a one-input verifier would cost more than its bytes pay for.

A key of BLS12-381 (snarkjs writes "curve": "bls12381"; circom -p bls12381) gets the BLS12-381 verifier
(groth/bls12_381), with the same options.  It costs several times what its bytes pay for, so `witness`
pads the witness with blocks of zeros: it runs the program once in hand (HAND, default
tools/harness/target/release/hand) to learn the pruned program's size and pads just enough; --pad N sets
the number of blocks instead.
"""

import argparse
import json
import os
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from groth.bls12_381 import fp as bls_fp
from groth.bls12_381 import ref as bls_ref
from groth.bls12_381 import snarkjs as bls_snarkjs
from groth.bls12_381 import verifier as bls_verifier
from groth.core import binding, snarkjs
from groth.core import bn254 as B
from groth.core import fp as F
from groth.core import pairing as PC
from groth.core.dsl import CheckFailed
from groth.core.sym import Num
from groth.groth16 import Groth16, fix_inputs

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
HAND = os.environ.get('HAND', os.path.join(ROOT, 'tools', 'harness', 'target', 'release', 'hand'))


class BN254:
    """The modules of the BN254 verifier (snarkjs: bn128)."""

    name, R, parser, padded = 'BN254', B.R, snarkjs, False
    verify, fix_inputs = staticmethod(B.groth16_verify), staticmethod(fix_inputs)

    @staticmethod
    def compile(vk, depth, by_input, bits, measure=False):
        return Groth16.compile(vk, depth, sighash_input=by_input, signal_bits=bits)

    @staticmethod
    def numeric(vk, depth, by_input, bits):
        return Groth16(F.Fp(Num()), vk, b=PC.bounds(), depth=depth, sighash_input=by_input, signal_bits=bits)


class BLS12381:
    """The modules of the BLS12-381 verifier (snarkjs: bls12381).  Its witness carries padding."""

    name, R, parser, padded = 'BLS12-381', bls_ref.R, bls_snarkjs, True
    verify, fix_inputs = staticmethod(bls_ref.groth16_verify), staticmethod(bls_verifier.fix_inputs)

    @staticmethod
    def compile(vk, depth, by_input, bits, measure=False):
        return bls_verifier.Groth16.compile(vk, depth, sighash_input=by_input, signal_bits=bits, measure=measure)

    @staticmethod
    def numeric(vk, depth, by_input, bits):
        return bls_verifier.Groth16(bls_fp.Fp(Num()), vk, depth=depth, sighash_input=by_input, signal_bits=bits)


CV = BN254  # the curve of the key at hand (main sets it)


def need(ok, msg):
    """Refuse with msg unless ok.  Not an assert, so python -O keeps the check."""
    if not ok:
        sys.exit(f'groth16_snarkjs.py: {msg}')


def refusing(f, path):
    """f(the JSON at path), with a failed check (the curve's snarkjs.py) as a refusal."""
    try:
        return f(snarkjs.load(path))
    except CheckFailed as e:
        sys.exit(f'groth16_snarkjs.py: {path}: {e}')


def load_json(path):
    with open(path) as f:
        return json.load(f)


def load_vk(path):
    return refusing(CV.parser.groth16_key, path)


def load_proof(path):
    return refusing(CV.parser.groth16_proof, path)


def load_public(path):
    return refusing(CV.parser.public_signals, path)


def load_leaves(path):
    j = load_json(path)
    sighash = bytes.fromhex(j['sighash'])
    need(len(sighash) == 32, 'the sighash is 32 bytes (64 hex digits)')
    values = [int(v) for v in j['values']]
    need(all(0 <= v < CV.R for v in values), 'a value is not below r')
    return sighash, values


def parse_fix(items, n):
    """--fix K=VALUE ...: {index: value} for a key with n public signals."""
    fixed = {}
    for item in items or []:
        k, eq, v = item.partition('=')
        try:
            k, v = int(k), int(v, 0)
        except ValueError:
            k = None
        need(eq == '=' and k is not None, f'--fix {item}: give K=VALUE, a public signal (from 0) and its value')
        need(0 <= k < n, f'--fix {item}: the key has public signals 0 to {n - 1}')
        need(0 <= v < CV.R, f'--fix {item}: the value is not below r')
        need(k not in fixed, f'--fix {item}: signal {k} is fixed twice')
        fixed[k] = v
    return fixed


def binding_depth(n, n_values, leaf_values, unbound):
    """The depth of the public-signal tree: binding.depth_of(N + 1) for a bound circuit with N values
    (--values N, or the values of --leaves), 0 only with an explicit --unbound.  n: the verifier's inputs,
    the public signals that are not fixed."""
    if leaf_values is not None:
        need(
            n_values is None or n_values == len(leaf_values),
            f'--values {n_values} but the leaves have {len(leaf_values)} values',
        )
        n_values = len(leaf_values)
    bound = n_values is not None
    need(bound != unbound, 'give --values N (or --leaves) or --sighash-input for a bound circuit, or --unbound')
    if not bound:
        return 0
    need(n_values >= 0, '--values is at least 0')
    need(n == 1, f'a bound circuit has one public signal, the key has {n} (not counting fixed ones)')
    return binding.depth_of(n_values + 1)


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('command', choices=['program', 'witness'])
    ap.add_argument('files', nargs='+', help='verification_key.json [proof.json public.json]')
    ap.add_argument('--out', required=True)
    ap.add_argument('--values', type=int, help='N: the circuit uses PublicMerkleRoot(N) (bound to the transaction)')
    ap.add_argument('--leaves', help='leaves.json, the leaves of the proof (witness of a bound circuit)')
    ap.add_argument('--unbound', action='store_true', help='no transaction binding: every public signal is an input')
    ap.add_argument('--sighash-input', action='store_true', help='bound by the first public signal, the sighash')
    ap.add_argument('--sighash', help="witness with --sighash-input: the transaction's sighash, 64 hex digits")
    ap.add_argument('--fix', action='append', metavar='K=VALUE', help='public signal K (from 0) is always VALUE')
    ap.add_argument(
        '--signal-bits',
        type=int,
        default=binding.SIGNAL_BITS,
        metavar='N',
        help='the bound signal is the low N bits of the root or sighash: 184 to 248 in bytes (default: 253)',
    )
    ap.add_argument('--pad', type=int, help='BLS12-381: blocks of padding (default: as many as the budget needs)')
    a = ap.parse_args(argv)
    global CV
    try:
        CV = BLS12381 if bls_snarkjs.is_bls(load_json(a.files[0])) else BN254
    except (OSError, ValueError) as e:
        sys.exit(f'groth16_snarkjs.py: {a.files[0]}: {e}')
    need(a.pad is None or CV.padded, '--pad is for a BLS12-381 key: the BN254 verifier needs no padding')
    key = load_vk(a.files[0])  # the key as snarkjs wrote it, which the proof is checked against
    by_input = a.sighash_input
    fixed = parse_fix(a.fix, len(key['ic']) - 1)
    need(not (by_input and 0 in fixed), '--fix: with --sighash-input, signal 0 is the sighash')
    need(not fixed or len(fixed) < len(key['ic']) - 1, '--fix: at least one public signal stays a verifier input')
    try:
        vk = CV.fix_inputs(key, fixed)  # the key the program is compiled for
    except CheckFailed as e:
        sys.exit(f'groth16_snarkjs.py: --fix: {e}')
    n = len(vk['ic']) - 1
    bits = a.signal_bits
    need(
        bits == binding.SIGNAL_BITS or (binding.MIN_BITS <= bits <= 248 and bits % 8 == 0),
        f'--signal-bits is a multiple of 8 from {binding.MIN_BITS} to 248 (the default signal has 253 bits)',
    )
    need(bits == binding.SIGNAL_BITS or not a.unbound, '--signal-bits is for a bound signal, not with --unbound')
    need(by_input or a.sighash is None, '--sighash goes with --sighash-input')
    if by_input:
        alone = a.values is None and not a.leaves and not a.unbound
        need(alone, '--sighash-input goes alone: no --values, --leaves or --unbound')
        sighash, values, depth = None, None, 0
        if a.command == 'witness':
            need(a.sighash is not None, 'witness with --sighash-input needs --sighash')
            sighash = bytes.fromhex(a.sighash)
            need(len(sighash) == 32, 'the sighash is 32 bytes (64 hex digits)')
    else:
        sighash, values = load_leaves(a.leaves) if a.leaves else (None, None)
        depth = binding_depth(n, a.values, values, a.unbound)
    t0 = time.time()
    os.makedirs(os.path.dirname(a.out) or '.', exist_ok=True)
    if a.command == 'program':
        text, g, cost = CV.compile(vk, depth, by_input, bits)
        with open(a.out + '.simpl', 'w') as f:
            f.write(text)
        cost_text = f'cost {g.cost(cost, 0):,} mWU before padding' if CV.padded else f'cost bound {cost:,} mWU'
        curve = f'{CV.name}, ' if CV.padded else ''
        short = '' if bits == binding.SIGNAL_BITS else f', a signal of {bits} bits'
        if by_input:
            bound = f'bound to the transaction (the first public signal is the sighash{short})'
        elif depth:
            bound = f'bound to the transaction (tree depth {depth}{short})'
        else:
            bound = 'NOT bound to the transaction (--unbound)'
        const = f' ({len(fixed)} more fixed in the key)' if fixed else ''
        print(
            f'wrote {a.out}.simpl: {curve}{n} public input{"s" if n > 1 else ""}{const}, {bound}, '
            f'{cost_text} ({time.time() - t0:.0f}s)'
        )
        return
    need(len(a.files) == 3, 'witness needs verification_key.json proof.json public.json')
    proof, inputs = load_proof(a.files[1]), load_public(a.files[2])
    need(len(inputs) == len(key['ic']) - 1, f'public.json has {len(inputs)} signals, the key {len(key["ic"]) - 1}')
    need(CV.verify(key, proof, inputs), 'the proof does not verify')
    for k, v in sorted(fixed.items()):
        need(inputs[k] == v, f'public signal {k} is {inputs[k]}, and the program fixes it to {v}')
    inputs = [x for k, x in enumerate(inputs) if k not in fixed]  # the verifier's inputs
    g = CV.numeric(vk, depth, by_input, bits)
    width = '' if bits == binding.SIGNAL_BITS else f' cut to {bits} bits (--signal-bits)'
    if by_input:
        need(
            binding.bound_signal(sighash, [], bits) == inputs[0], f'the first public signal is not this sighash{width}'
        )
        wit = g.witness(proof, inputs, sighash)
    elif depth:
        need(bool(a.leaves), '--leaves is needed for a bound circuit')
        sibs = binding.siblings([sighash] + values)
        need(binding.bound_signal(sighash, sibs, bits) == inputs[0], f'the leaves do not give the public signal{width}')
        wit = g.witness(proof, inputs, sighash, sibs)
    else:
        wit = g.witness(proof, inputs)
    need(wit is not None, 'no witness for this proof')
    g.verify(g.num_input(wit))
    if not CV.padded:
        with open(a.out + '.w0.json', 'w') as f:
            json.dump(g.witness_value(wit), f)
        print(f'wrote {a.out}.w0.json: the proof verifies ({time.time() - t0:.0f}s)')
        return
    # BLS12-381: the witness is padded until the input's budget covers the cost
    _, gs, estimate = CV.compile(vk, depth, by_input, bits)
    pad = a.pad
    if pad is None:
        pad = measured_pad(vk, bits, gs, estimate, wit)
    try:
        value = gs.witness_value(wit, pad)  # before the file is opened, so a bad --pad leaves it as it was
    except CheckFailed as e:
        sys.exit(f'groth16_snarkjs.py: {e}')
    with open(a.out + '.w0.json', 'w') as f:
        json.dump(value, f)
    print(
        f'wrote {a.out}.w0.json: the proof verifies; {pad} blocks of padding, cost {gs.cost(estimate, pad):,} mWU '
        f'({time.time() - t0:.0f}s)'
    )


def measured_pad(vk, bits, gs, estimate, wit):
    """The blocks of padding the budget needs.  The program is run once in hand to learn its pruned size.
    hand's dummy environment has another sighash, so the program measured is the one without a binding:
    smaller than the one spent, so the budget it predicts is a lower bound."""
    need(os.path.exists(HAND), f'{HAND} not found: build tools/harness (make harness), set HAND, or give --pad')
    text, gm, _ = CV.compile(vk, 0, False, bits, measure=True)
    with tempfile.TemporaryDirectory() as d:
        prog, wfile = os.path.join(d, 'p.simpl'), os.path.join(d, 'p.w0.json')
        with open(prog, 'w') as f:
            f.write(text)
        with open(wfile, 'w') as f:
            json.dump(gm.witness_value(wit, 0), f)
        out = subprocess.run([HAND, prog, wfile], capture_output=True, text=True, check=True).stdout
    r = json.loads(next(line for line in out.splitlines() if line.startswith('{')))
    need(r.get('ok'), f'the program rejects the witness: {r}')
    try:
        pad = gs.pad_for(estimate, r['program_bytes'], r['witness_bytes'])
    except CheckFailed as e:
        sys.exit(f'groth16_snarkjs.py: {e}')
    print(f'pruned program {r["program_bytes"]:,} B, witness {r["witness_bytes"]:,} B without padding')
    return pad


if __name__ == '__main__':
    main()
