#!/usr/bin/env node
// snarkjs 0.7.6's fflonk on BLS12-381.  snarkjs's fflonk setup writes two constants of the BN254 scalar
// field into the key whatever the curve: w3, a primitive cube root of unity, and wr, a cube root of the
// domain's generator.  On BLS12-381 neither is one, the setup still ends, and the prover then stops at
// "Polynomial is not divisible".  Here both are computed in the curve's own field:
//
//   w3 = g^((r - 1) / 3)                for the first g = 2, 3, ... that is not a cube
//   wr = w^(3^-1 mod 2^power)           w the generator of the domain of size 2^power
//
// Nothing else changes: the prover, the verifier and the key's other fields are snarkjs's.
//
//   node tools/snarkjs_bls12381.mjs setup <circuit.r1cs> <powers.ptau> <circuit.zkey>
//   node tools/snarkjs_bls12381.mjs prove <circuit.zkey> <witness.wtns> <proof.json> <public.json> [--transcript sha256]
//   node tools/snarkjs_bls12381.mjs verify <verification_key.json> <public.json> <proof.json> [--transcript sha256]
//
// The verification key is exported by snarkjs itself (snarkjs zkey export verificationkey).  With
// --transcript sha256 the Fiat-Shamir transcript hashes with SHA-256 instead of Keccak-256, as
// tools/snarkjs_sha256.mjs does for BN254.
//
// On each run it copies snarkjs's src/ afresh to src-bls12381/ inside the snarkjs package
// ($NODE_MODULES/snarkjs) and runs the patched copy.  NODE_MODULES: the node_modules that holds snarkjs
// 0.7.6 (default: circuits/node_modules).
import fs from 'fs';
import path from 'path';
import { fileURLToPath, pathToFileURL } from 'url';

const ROOT = path.dirname(path.dirname(fileURLToPath(import.meta.url)));
const NODE_MODULES = process.env.NODE_MODULES || path.join(ROOT, 'circuits', 'node_modules');
const SNARKJS = path.join(NODE_MODULES, 'snarkjs');
const VERSION = '0.7.6';

const PATCHES = [
    // [file, the text to replace (exactly once), its replacement]
    [
        'fflonk_setup.js',
        `        let generator = Fr.e(31624);

        // Exponent is order(r - 1) / 3
        let orderRsub1 = 3648040478639879203707734290876212514758060733402672390616367364429301415936n;
        let exponent = Scalar.div(orderRsub1, Scalar.e(3));

        return Fr.exp(generator, exponent);`,
        `        // in the curve's own field: g^((r - 1) / 3) for the first g that is not a cube
        const exponent = Scalar.div(Scalar.sub(Fr.p, Scalar.e(1)), Scalar.e(3));
        for (let g = 2; ; g++) {
            const w3 = Fr.exp(Fr.e(g), exponent);
            if (!Fr.eq(w3, Fr.one)) return w3;
        }`,
    ],
    [
        'fflonk_setup.js',
        `        // Hardcorded 3th-root of Fr.w[28]
        const firstRoot = Fr.e(467799165886069610036046866799264026481344299079011762026774533774345988080n);

        return Fr.exp(firstRoot, 2 ** (28 - power));`,
        `        // in the curve's own field: w^(3^-1 mod 2^power), w of order 2^power
        const order = Scalar.shl(Scalar.e(1), power);
        let num = Scalar.e(1); // 1 + k 2^power, the first that 3 divides
        while (!Scalar.isZero(Scalar.mod(num, Scalar.e(3)))) num = Scalar.add(num, order);
        return Fr.exp(Fr.w[power], Scalar.div(num, Scalar.e(3)));`,
    ],
];
const SHA256 = [
    'Keccak256Transcript.js',
    'import {keccak_256} from "@noble/hashes/sha3";',
    'import {sha256 as keccak_256} from "@noble/hashes/sha256"; // the SHA-256 transcript',
];

function prepare(sha256) {
    const pkg = JSON.parse(fs.readFileSync(path.join(SNARKJS, 'package.json'), 'utf8'));
    if (pkg.version !== VERSION) {
        throw new Error(`snarkjs ${pkg.version} in ${NODE_MODULES}: the patch is written for ${VERSION}`);
    }
    const dst = path.join(SNARKJS, 'src-bls12381');
    fs.rmSync(dst, { recursive: true, force: true });
    fs.cpSync(path.join(SNARKJS, 'src'), dst, { recursive: true });
    for (const [name, from, to] of PATCHES.concat(sha256 ? [SHA256] : [])) {
        const file = path.join(dst, name);
        const src = fs.readFileSync(file, 'utf8');
        if (src.split(from).length !== 2) {
            throw new Error(`${file}: the text to replace is not there exactly once`);
        }
        fs.writeFileSync(file, src.replace(from, to));
    }
    return dst;
}

// JSON with bigints as decimal strings, as snarkjs writes it (stringifyBigInts)
function stringify(v) {
    if (typeof v === 'bigint') return v.toString();
    if (Array.isArray(v)) return v.map(stringify);
    if (v !== null && typeof v === 'object') return Object.fromEntries(Object.entries(v).map(([k, x]) => [k, stringify(x)]));
    return v;
}

const quiet = { debug() {}, info() {}, warn: console.warn, error: console.error };

async function main() {
    let args = process.argv.slice(2);
    const at = args.indexOf('--transcript');
    let transcript = 'keccak';
    if (at >= 0) {
        transcript = args[at + 1];
        args = args.slice(0, at).concat(args.slice(at + 2));
    }
    if (transcript !== 'keccak' && transcript !== 'sha256') throw new Error('--transcript keccak | sha256');
    const [cmd, ...rest] = args;
    const dir = prepare(transcript === 'sha256');
    const load = async (name) => (await import(pathToFileURL(path.join(dir, name)).href)).default;
    const read = (f) => JSON.parse(fs.readFileSync(f, 'utf8'));
    if (cmd === 'setup' && rest.length === 3) {
        const [r1cs, ptau, zkey] = rest;
        const setup = await load('fflonk_setup.js');
        await setup(r1cs, ptau, zkey, quiet);
        console.log(`fflonk key written to ${zkey}`);
    } else if (cmd === 'prove' && rest.length === 4) {
        const [zkey, wtns, proofFile, publicFile] = rest;
        const prove = await load('fflonk_prove.js');
        const { proof, publicSignals } = await prove(zkey, wtns, quiet);
        fs.writeFileSync(proofFile, JSON.stringify(stringify(proof), null, 1));
        fs.writeFileSync(publicFile, JSON.stringify(stringify(publicSignals), null, 1));
        console.log(`proof (${transcript} transcript) written to ${proofFile}`);
    } else if (cmd === 'verify' && rest.length === 3) {
        const [vkFile, publicFile, proofFile] = rest;
        const verify = await load('fflonk_verify.js');
        const ok = await verify(read(vkFile), read(publicFile), read(proofFile), quiet);
        console.log(ok ? `PROOF VERIFIED (${transcript} transcript)` : `INVALID PROOF (${transcript} transcript)`);
        process.exitCode = ok ? 0 : 1;
    } else {
        console.error('usage: snarkjs_bls12381.mjs setup <circuit.r1cs> <powers.ptau> <circuit.zkey>');
        console.error('       snarkjs_bls12381.mjs prove <zkey> <wtns> <proof.json> <public.json> [--transcript sha256]');
        console.error('       snarkjs_bls12381.mjs verify <verification_key.json> <public.json> <proof.json> [--transcript sha256]');
        process.exitCode = 2;
    }
}

main().then(() => process.exit(process.exitCode || 0), (err) => {
    console.error(err);
    process.exit(1);
});
