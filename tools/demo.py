#!/usr/bin/env python3
"""The toy circuit end to end (the prover knows a, b with a b = c), for the Groth16 verifier
(circuits/multiplier.circom) or the fflonk verifier (circuits/multiplier_fflonk.circom), or, with
--frontend noir, the same statement in Noir (circuits/noir/multiplier) for the Groth16 verifier:

    python3 tools/demo.py setup --out build/multiplier [--frontend noir | --protocol fflonk [--transcript sha256]]
        circuit, verification key (verification_key.json) and verifier program (verifier.simpl)
    python3 tools/demo.py prove --out build/multiplier --sighash <64 hex digits> [--a 3 --b 7]
        proof.json, public.json and the verifier's witness verifier.w0.json (and leaves.json for the
        circom Groth16 circuit)

`setup --signal-bits N` (Groth16) cuts the bound signal to its low N bits, for a lighter verifier with
less margin (tools/groth16_snarkjs.py --signal-bits): the circom circuit is compiled with that width, and
the Noir one is given the sighash cut to it.

`setup --curve bls12381` (circom) makes the circuit, the key and the verifier on BLS12-381 (groth/bls12_381):
for Groth16 from circuits/multiplier_bls12381.circom, and with --protocol fflonk --transcript sha256 from
circuits/multiplier_fflonk.circom, whose key and proofs tools/snarkjs_bls12381.mjs makes (snarkjs's own
fflonk setup is wrong on this curve, and the verifier has the SHA-256 transcript only).  There is no
recorded powers-of-tau file for that curve: PTAU and PTAU_BLAKE2B must name one.  A file made on this machine (snarkjs powersoftau new bls12381
<power> ..., contribute, prepare phase2) serves for tests only: its maker can prove false statements.

`setup` records the frontend, the protocol, the curve, the transcript and the signal's bits in demo.json,
which `prove` reads.  The
circuits bind the transaction three ways: the circom one for Groth16 by the Merkle root of its public
values, the fflonk one by its first two public inputs (the sighash as two limbs), and the Noir one by its
first public input (the sighash with its top three bits cleared: the Groth16 tool's --sighash-input).
The Noir circuit is for Groth16, and goes through tools/noir_r1cs.py (nargo and noir-cli, NARGO and
NOIR_CLI), which refuses opcodes the R1CS cannot hold soundly; circom and circomlib are not needed
then.  fflonk's setup is universal: no ceremony for the circuit, only a powers-of-tau file.  With
--transcript sha256 the proofs are made by tools/snarkjs_sha256.mjs, snarkjs with a SHA-256 transcript,
which the verifier's SHA-256 mode checks at a fraction of the Keccak transcript's cost.

Needs circom (CIRCOM, default `circom`) and `npm ci --ignore-scripts` in circuits/ (snarkjs and circomlib;
NODE_MODULES to use another directory).  `setup` downloads a powers-of-tau file sized for the circuit
from the perpetual powers of tau (PTAU to use a local file) and refuses it unless its BLAKE2b-512 digest
is the one recorded below for its size (PTAU_BLAKE2B to give the digest of another file).  The key's
alpha, beta and IC points come from that file, so a substituted file with a known trapdoor would give a
key anyone can prove false statements for.  After `setup` and `deploy compile`, tools/regtest.sh runs
`prove` for real transactions on an Elements regtest node and spends the output.
"""

import argparse
import hashlib
import json
import math
import os
import re
import shutil
import subprocess
import sys
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT)
from groth.bls12_381 import ref as bls12_381
from groth.core import binding, bn254

CIRCOM = os.environ.get('CIRCOM', 'circom')
NODE_MODULES = os.environ.get('NODE_MODULES', os.path.join(ROOT, 'circuits', 'node_modules'))
SNARKJS = os.path.join(NODE_MODULES, '.bin', 'snarkjs')
CIRCUITS = {'groth16': 'multiplier', 'fflonk': 'multiplier_fflonk'}  # circom, by protocol
NOIR_CIRCUIT = os.path.join(ROOT, 'circuits', 'noir', 'multiplier')  # Noir, for Groth16
FIELD = {'bn254': bn254.R, 'bls12381': bls12_381.R}  # the circuit's field, by curve
BASE_FIELD = {'bn254': bn254.P, 'bls12381': bls12_381.P}  # the field of a powers-of-tau file's points
VALUES = 1  # the Groth16 circuit's public values behind the root: c
PTAU_URL = 'https://pse-trusted-setup-ppot.s3.eu-central-1.amazonaws.com/pot28_0080/ppot_0080_{power}.ptau'
# BLAKE2b-512 of ppot_0080_{power}.ptau, the prepared files of the perpetual powers of tau after 80
# contributions.  Recorded from the file PTAU_URL served on 2026-10-14; the ceremony's README
# (github.com/privacy-scaling-explorations/perpetualpowersoftau) lists the digests to compare with.
PTAU_BLAKE2B = {
    16: '9532c6c04a21335577713724b6d46c266a93aa621b78882b8b64b26f3080a8f0'
    'd974aded00c4d781adbdf493a45c51db455108f7aeedb49971569d57a56971c3',
}


def circuit_name(frontend, protocol, curve):
    """The circuit's file name without its extension, which names the build's files as well.  The fflonk
    circuit is the same file on both curves; the Groth16 one has a binding of its own on BLS12-381."""
    if frontend == 'noir':
        return 'multiplier'
    return CIRCUITS[protocol] + ('_bls12381' if curve == 'bls12381' and protocol == 'groth16' else '')


def fflonk_tool(curve, transcript):
    """The script that makes and checks fflonk proofs where snarkjs itself does not, or None: a SHA-256
    transcript on BN254, anything on BLS12-381; and the arguments that choose the transcript."""
    if curve == 'bls12381':
        return os.path.join(ROOT, 'tools', 'snarkjs_bls12381.mjs'), ['--transcript', transcript]
    if transcript == 'sha256':
        return os.path.join(ROOT, 'tools', 'snarkjs_sha256.mjs'), []
    return None, []


def run(cmd, **kw):
    print('+', ' '.join(cmd), flush=True)
    return subprocess.run(cmd, check=True, **kw)


def snarkjs(*args, **kw):
    return run([SNARKJS] + list(args), **kw)


def blake2b(path):
    h = hashlib.blake2b(digest_size=64)
    with open(path, 'rb') as f:
        for chunk in iter(lambda: f.read(1 << 20), b''):
            h.update(chunk)
    return h.hexdigest()


def ptau_header(path):
    """(the base field's prime, the power) a powers-of-tau file states in its header, or None if the file
    is not one: 'ptau', a version and the number of sections, then sections (a type, a length, the data),
    of which type 1 is the header: the prime's length in bytes, the prime, the power."""
    with open(path, 'rb') as f:
        if f.read(4) != b'ptau':
            return None
        sections = int.from_bytes(f.read(8)[4:], 'little')
        for _ in range(sections):
            head = f.read(12)
            if len(head) != 12:
                return None
            kind, size = int.from_bytes(head[:4], 'little'), int.from_bytes(head[4:], 'little')
            if kind != 1:
                f.seek(size, os.SEEK_CUR)
                continue
            n8 = int.from_bytes(f.read(4), 'little')
            data = f.read(n8 + 4) if 0 < n8 <= 128 else b''
            if len(data) != n8 + 4:
                return None
            return int.from_bytes(data[:n8], 'little'), int.from_bytes(data[n8:], 'little')
    return None


def ptau(out, r1cs, protocol='groth16', curve='bn254'):
    """A prepared powers-of-tau file for the circuit, checked against its recorded digest whether it is
    downloaded, cached or given with PTAU.  Groth16 needs 2^power > constraints + public signals
    (zkey_new.js); fflonk 9 times its domain (fflonk_setup.js), the domain about the constraints and public
    signals (a bound, with room for the gates of the linear combinations).  A larger file serves as well,
    so the size is the smallest one with a recorded digest."""
    info = snarkjs('r1cs', 'info', r1cs, capture_output=True, text=True).stdout
    constraints = int(re.search(r'# of Constraints: (\d+)', info).group(1))
    inputs = int(re.search(r'# of Public Inputs: (\d+)', info).group(1))
    outputs = int(re.search(r'# of Outputs: (\d+)', info).group(1))
    power = max(1, math.ceil(math.log2(constraints + inputs + outputs + 1)))
    if protocol == 'fflonk':
        power = max(8, math.ceil(math.log2(4 * (constraints + inputs + outputs) + 2)) + 4)
    if curve != 'bn254' and not ('PTAU' in os.environ and 'PTAU_BLAKE2B' in os.environ):
        sys.exit(
            f'no recorded powers of tau for {curve}: set PTAU and PTAU_BLAKE2B to a prepared file of size '
            f'2^{power} or more and its BLAKE2b-512 digest'
        )
    needed = power
    if 'PTAU_BLAKE2B' not in os.environ:
        power = min((p for p in PTAU_BLAKE2B if p >= power), default=power)
    expected = os.environ.get('PTAU_BLAKE2B', PTAU_BLAKE2B.get(power))
    if not expected:
        sys.exit(
            f'no recorded digest for the powers of tau of size 2^{power}: add it to PTAU_BLAKE2B or set PTAU_BLAKE2B'
        )
    path = os.environ.get('PTAU', os.path.join(out, f'pot{power}_final.ptau'))
    if curve != 'bn254' and not os.path.exists(path):
        sys.exit(f'{path}: no such powers-of-tau file')
    if os.path.exists(path):
        if blake2b(path) != expected:
            sys.exit(
                f'{path} is not the expected powers of tau (BLAKE2b-512 {expected[:16]}...): remove it or fix PTAU'
            )
        if 'PTAU' in os.environ:
            # a file of the user's: snarkjs's setup fails late and unclearly on one too small or of another curve
            header = ptau_header(path)
            if header is None:
                sys.exit(f'{path} is not a powers-of-tau file')
            if header[0] != BASE_FIELD[curve]:
                sys.exit(f'{path} is not a powers-of-tau file of {curve}')
            if header[1] < needed:
                sys.exit(f'{path} has size 2^{header[1]}: the circuit needs 2^{needed} or more')
        return path
    url = PTAU_URL.format(power=power)
    print(f'{constraints} constraints: downloading the powers of tau for 2^{power} from {url}', flush=True)
    part = path + '.part'
    try:
        run(['curl', '--fail', '--proto', '=https', '--proto-redir', '=https', '-sSL', '-o', part, url])
        got = blake2b(part)
        if got != expected:
            sys.exit(f'the downloaded powers of tau has BLAKE2b-512 {got[:16]}..., not {expected[:16]}...: not used')
        os.rename(part, path)
    finally:
        if os.path.exists(part):
            os.remove(part)
    return path


def check_tools(frontend='circom'):
    if frontend == 'noir':  # nargo and noir-cli: tools/noir_r1cs.py checks them
        if not os.path.exists(SNARKJS):
            sys.exit(
                f'snarkjs not found in {NODE_MODULES}: run `npm ci --ignore-scripts` in circuits/ (or set NODE_MODULES)'
            )
        return
    if not shutil.which(CIRCOM):
        sys.exit('circom not found: install circom 2 (https://github.com/iden3/circom/releases) or set CIRCOM')
    if not os.path.isdir(os.path.join(NODE_MODULES, 'circomlib')) or not os.path.exists(SNARKJS):
        sys.exit(
            f'snarkjs and circomlib not found in {NODE_MODULES}: run `npm ci --ignore-scripts` in circuits/ (or set NODE_MODULES)'
        )


def inputs_json(path, a, b, sighash, frontend, bits=binding.SIGNAL_BITS, curve='bn254'):
    """The circuit's inputs by name: the sighash as two limbs (circom), or as one signal of `bits` bits
    (Noir); returns c."""
    c = a * b % FIELD[curve]
    limbs = [str(v) for v in binding.sighash_limbs(sighash)]
    sig = str(binding.public_signal(sighash, bits)) if frontend == 'noir' else limbs
    with open(path, 'w') as f:
        json.dump({'a': str(a), 'b': str(b), 'c': str(c), 'sighash': sig}, f)
    return c


def circom_source(out, name, bits):
    """The circom circuit to compile: circuits/<name>.circom, or, for a signal of another width, a copy in
    `out` whose main component has that width."""
    src = os.path.join(ROOT, 'circuits', f'{name}.circom')
    if bits == binding.SIGNAL_BITS:
        return src
    with open(src) as f:
        text = f.read()
    main = f'component main = Multiplier({binding.SIGNAL_BITS});'
    if text.count(main) != 1:
        sys.exit(f'{src} has no `{main}` to change the signal width of')
    path = os.path.join(out, f'{name}.circom')
    with open(path, 'w') as f:
        f.write(text.replace(main, f'component main = Multiplier({bits});'))
    return path


def noir_r1cs(*args):
    run([sys.executable, os.path.join(ROOT, 'tools', 'noir_r1cs.py')] + list(args))


def setup(a):
    if a.frontend == 'noir' and a.protocol != 'groth16':
        sys.exit('the Noir circuit is for Groth16 (fflonk binds by two sighash limbs: see docs/noir.md)')
    bits = a.signal_bits
    if bits != binding.SIGNAL_BITS and (a.protocol != 'groth16' or bits % 8 or not binding.MIN_BITS <= bits <= 248):
        sys.exit(f'--signal-bits is for Groth16: a multiple of 8 from {binding.MIN_BITS} to 248')
    bls = a.curve == 'bls12381'
    if bls and a.frontend != 'circom':
        sys.exit('--curve bls12381 is for the circom circuits')
    if bls and a.protocol == 'fflonk' and a.transcript != 'sha256':
        sys.exit('fflonk on BLS12-381 has the SHA-256 transcript only: --transcript sha256')
    check_tools(a.frontend)
    out = a.out
    name = circuit_name(a.frontend, a.protocol, a.curve)
    os.makedirs(out, exist_ok=True)
    if a.frontend == 'noir':  # the R1CS of the compiled circuit, converted with any satisfying inputs
        sample = os.path.join(out, 'setup_input.json')
        inputs_json(sample, 3, 7, bytes(32), 'noir')
        noir_r1cs('compile', NOIR_CIRCUIT, sample, '--out', os.path.join(out, name))
    else:
        run(
            [
                CIRCOM,
                circom_source(out, name, bits),
                '--r1cs',
                '--wasm',
                '-o',
                out,
                '-l',
                NODE_MODULES,
                '-l',
                os.path.join(ROOT, 'circuits'),
            ]
            + (['-p', 'bls12381'] if bls else [])
        )
    r1cs, zkey0, zkey = (os.path.join(out, f) for f in (f'{name}.r1cs', f'{name}_0000.zkey', f'{name}.zkey'))
    vk = os.path.join(out, 'verification_key.json')
    pot = ptau(out, r1cs, a.protocol, a.curve)
    if a.protocol == 'groth16':
        snarkjs('groth16', 'setup', r1cs, pot, zkey0)
        # one phase-2 contribution; snarkjs mixes its own randomness into this entropy as well
        snarkjs('zkey', 'contribute', zkey0, zkey, '--name=demo', f'-e={os.urandom(32).hex()}')
        # check that the key comes from the circuit and the checked powers of tau; prints the contribution hash
        snarkjs('zkey', 'verify', r1cs, pot, zkey)
        bind = ['--sighash-input'] if a.frontend == 'noir' else ['--values', str(VALUES)]
        bind += ['--signal-bits', str(bits)] if bits != binding.SIGNAL_BITS else []
        tool = ['groth16_snarkjs.py', 'program', vk] + bind
    else:  # universal: the key comes from the powers of tau alone, with no contribution of its own
        if bls:  # snarkjs's fflonk setup writes constants of BN254's field into the key
            env = dict(os.environ, NODE_MODULES=NODE_MODULES)
            run(['node', fflonk_tool(a.curve, a.transcript)[0], 'setup', r1cs, pot, zkey], env=env)
        else:
            snarkjs('fflonk', 'setup', r1cs, pot, zkey)
        tool = ['fflonk_snarkjs.py', 'program', vk, '--transcript', a.transcript, '--bind']
    snarkjs('zkey', 'export', 'verificationkey', zkey, vk)
    with open(os.path.join(out, 'demo.json'), 'w') as f:
        demo = {'frontend': a.frontend, 'protocol': a.protocol, 'transcript': a.transcript, 'signal_bits': bits}
        demo['curve'] = a.curve
        json.dump(demo, f)
    run([sys.executable, os.path.join(ROOT, 'tools', tool[0])] + tool[1:] + ['--out', os.path.join(out, 'verifier')])


def prove(a):
    out = a.out
    with open(os.path.join(out, 'demo.json')) as f:
        demo = json.load(f)
    frontend, protocol, transcript = demo.get('frontend', 'circom'), demo['protocol'], demo['transcript']
    bits = demo.get('signal_bits', binding.SIGNAL_BITS)
    width = ['--signal-bits', str(bits)] if bits != binding.SIGNAL_BITS else []
    check_tools(frontend)
    curve = demo.get('curve', 'bn254')
    name = circuit_name(frontend, protocol, curve)
    by_root = frontend == 'circom' and protocol == 'groth16'  # bound by the Merkle root, not by the inputs
    a.a, a.b = a.a % FIELD[curve], a.b % FIELD[curve]  # the circuit's field is the curve's scalar field
    sighash = bytes.fromhex(a.sighash)
    limbs = binding.sighash_limbs(sighash)
    c = inputs_json(os.path.join(out, 'input.json'), a.a, a.b, sighash, frontend, bits, curve)
    print(f'a = {a.a}\nb = {a.b}\nc = a b mod r = {c}')
    if by_root:
        with open(os.path.join(out, 'leaves.json'), 'w') as f:
            json.dump({'sighash': a.sighash, 'values': [str(c)]}, f)
    t0 = time.time()
    if frontend == 'noir':  # the witness of the compiled circuit, whose R1CS must not have changed
        noir_r1cs('witness', os.path.join(out, 'input.json'), '--out', os.path.join(out, name))
    else:
        js = os.path.join(out, f'{name}_js')
        run(
            ['node', os.path.join(js, 'generate_witness.js'), os.path.join(js, f'{name}.wasm')]
            + [os.path.join(out, 'input.json'), os.path.join(out, f'{name}.wtns')]
        )
    zkey, wtns, vk = (os.path.join(out, f) for f in (f'{name}.zkey', f'{name}.wtns', 'verification_key.json'))
    proof, public = os.path.join(out, 'proof.json'), os.path.join(out, 'public.json')
    tool_js, mode = fflonk_tool(curve, transcript) if protocol == 'fflonk' else (None, [])
    if tool_js:
        env = dict(os.environ, NODE_MODULES=NODE_MODULES)
        run(['node', tool_js, 'prove', zkey, wtns, proof, public] + mode, env=env)
        print(f'proved in {time.time() - t0:.0f}s', flush=True)
        run(['node', tool_js, 'verify', vk, public, proof] + mode, env=env)
    else:
        snarkjs(protocol, 'prove', zkey, wtns, proof, public)
        print(f'proved in {time.time() - t0:.0f}s', flush=True)
        snarkjs(protocol, 'verify', vk, public, proof)
    with open(public) as f:
        signals = [int(v) for v in json.load(f)]
    if by_root:
        if signals[0] != binding.public_signal(binding.root([sighash, c]), bits):
            sys.exit('the circuit and groth/core/binding.py disagree on the root')
        print(
            f'the public signal is the Merkle root of the sighash and c = {c} (its low {bits} bits), '
            'as groth/core/binding.py computes it'
        )
        tool = ['groth16_snarkjs.py', 'witness', vk, proof, public, '--leaves', os.path.join(out, 'leaves.json')]
        tool += width
    elif frontend == 'noir':
        if signals != [binding.public_signal(sighash, bits), c]:
            sys.exit(f'the public signals are not the sighash and c: {signals}')
        print(f'the public signals are the sighash (its low {bits} bits) and c = {c}')
        tool = ['groth16_snarkjs.py', 'witness', vk, proof, public, '--sighash-input', '--sighash', a.sighash]
        tool += width
    else:
        if signals != limbs + [c]:
            sys.exit(f'the public signals are not the sighash limbs and c: {signals}')
        print(f'the public signals are the sighash (two limbs) and c = {c}')
        tool = ['fflonk_snarkjs.py', 'witness', vk, proof, public, '--transcript', transcript, '--bind']
    run([sys.executable, os.path.join(ROOT, 'tools', tool[0])] + tool[1:] + ['--out', os.path.join(out, 'verifier')])


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('command', choices=['setup', 'prove'])
    ap.add_argument('--out', default='build/multiplier')
    ap.add_argument('--sighash', help='the sig_all_hash of the spending transaction (deploy sighash)')
    ap.add_argument('--a', type=int, default=3, help='a factor (reduced mod r)')
    ap.add_argument('--b', type=int, default=7)
    ap.add_argument('--frontend', choices=['circom', 'noir'], default='circom', help='setup: the circuit language')
    ap.add_argument('--protocol', choices=sorted(CIRCUITS), default='groth16', help='setup: the proof system')
    ap.add_argument('--curve', choices=sorted(FIELD), default='bn254', help='setup: the curve (circom)')
    ap.add_argument('--transcript', choices=['keccak', 'sha256'], default='keccak', help='setup: fflonk transcript')
    ap.add_argument(
        '--signal-bits',
        type=int,
        default=binding.SIGNAL_BITS,
        metavar='N',
        help='setup, Groth16: the bound signal is cut to N bits, 184 to 248 in bytes (default: 253)',
    )
    a = ap.parse_args()
    if a.command == 'setup':
        setup(a)
    else:
        assert a.sighash and len(a.sighash) == 64, '--sighash <64 hex digits>'
        prove(a)


if __name__ == '__main__':
    main()
