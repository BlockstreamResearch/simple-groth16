pragma circom 2.0.0;

// public_merkle.circom for circuits over the scalar field of BLS12-381 (circom -p bls12381): the same
// convention, with a field element of 255 bits.
//
// The public-signal convention of circom circuits for the Simplicity Groth16 verifier (groth/core/binding.py
// computes the same root in Python; fflonk and Noir circuits bind the sighash as public inputs instead).  The circuit has one public signal, the SHA-256 Merkle root of its public
// values, so the verifier's cost does not depend on how many there are.  Leaf 0 is the sighash of the
// spending transaction, which the verifier compares with its sig_all_hash jet.
//
//   leaves:  leaf 0 = the sighash (two 128-bit limbs: high, low)
//            leaf i = the i-th public value as a 32-byte big-endian word (a field element, < r)
//            2^depth leaves, depth = max(1, ceil(log2(n + 1))), the missing leaves are zero
//   nodes:   SHA-256(left || right)
//   root:    the 32-byte root with its top three bits cleared: the public signal
//
// Each hashed node costs about 59 k constraints.
//
// PublicMerkleRootBits(n, bits) exposes the low `bits` bits of the root instead, for a verifier compiled
// with --signal-bits: a shorter signal costs the verifier less, and leaves less margin against two
// transactions with the same signal (groth/core/binding.py).
include "circomlib/circuits/sha256/sha256.circom";
include "circomlib/circuits/bitify.circom";

function log2ceil(x) {
    var d = 0;
    while ((1 << d) < x) {
        d++;
    }
    return d;
}

// SHA-256(left || right): 256-bit words as bits in message order (bit 0 is the most significant bit
// of the first byte, the order of circomlib's Sha256)
template HashNode() {
    signal input left[256];
    signal input right[256];
    signal output out[256];
    component h = Sha256(512);
    for (var i = 0; i < 256; i++) {
        h.in[i] <== left[i];
        h.in[256 + i] <== right[i];
    }
    for (var i = 0; i < 256; i++) {
        out[i] <== h.out[i];
    }
}

// a field element as the bits of its 32-byte big-endian encoding, in message order.  The field has 255
// bits, and the bits must be those of the integer below r: they are compared with r - 1 from the top bit
// down.  e is 1 while the bits above equal those of r - 1; where r - 1 has a 0, the bit must be 0 then.
// (circomlib's Num2Bits_strict is written for the 254 bits of BN254.)
template WordBits() {
    signal input in;
    signal output out[256];
    component n = Num2Bits(255);
    n.in <== in;
    var top = -1; // r - 1
    signal e[256];
    e[255] <== 1;
    for (var i = 254; i >= 0; i--) {
        if ((top >> i) & 1 == 1) {
            e[i] <== e[i + 1] * n.out[i];
        } else {
            e[i + 1] * n.out[i] === 0;
            e[i] <== e[i + 1];
        }
    }
    out[0] <== 0;
    for (var i = 0; i < 255; i++) {
        out[255 - i] <== n.out[i];
    }
}

// a 32-byte value given as two 128-bit limbs (high, low), as bits in message order
template LimbsBits() {
    signal input in[2];
    signal output out[256];
    component hi = Num2Bits(128);
    component lo = Num2Bits(128);
    hi.in <== in[0];
    lo.in <== in[1];
    for (var i = 0; i < 128; i++) {
        out[127 - i] <== hi.out[i];
        out[255 - i] <== lo.out[i];
    }
}

// the low `bits` bits of the root of the tree of the sighash and n public values, as a field element
template PublicMerkleRootBits(n, bits) {
    assert(bits == 253 || (bits >= 184 && bits <= 248 && bits % 8 == 0));
    signal input sighash[2];
    signal input values[n];
    signal output root;

    var depth = log2ceil(n + 1);
    if (depth < 1) {
        depth = 1;
    }
    var width = 1 << depth;
    // node[k] for k = 1 .. 2 width - 1 is a heap: node[1] the root, node[2k] and node[2k + 1] the
    // children of node[k], node[width + j] leaf j
    signal node[2 * width][256];

    component sh = LimbsBits();
    sh.in[0] <== sighash[0];
    sh.in[1] <== sighash[1];
    for (var i = 0; i < 256; i++) {
        node[width][i] <== sh.out[i];
    }
    component wb[n];
    for (var j = 0; j < n; j++) {
        wb[j] = WordBits();
        wb[j].in <== values[j];
        for (var i = 0; i < 256; i++) {
            node[width + 1 + j][i] <== wb[j].out[i];
        }
    }
    for (var j = n + 1; j < width; j++) {
        for (var i = 0; i < 256; i++) {
            node[width + j][i] <== 0;
        }
    }
    component hn[width];
    for (var k = width - 1; k >= 1; k--) {
        hn[k] = HashNode();
        for (var i = 0; i < 256; i++) {
            hn[k].left[i] <== node[2 * k][i];
            hn[k].right[i] <== node[2 * k + 1][i];
        }
        for (var i = 0; i < 256; i++) {
            node[k][i] <== hn[k].out[i];
        }
    }
    // the low bits of the root word: without its three top bits, or fewer
    var acc = 0;
    var pw = 1;
    for (var i = 255; i >= 256 - bits; i--) {
        acc += node[1][i] * pw;
        pw = pw * 2;
    }
    root <== acc;
}

// the root with its top three bits cleared
template PublicMerkleRoot(n) {
    signal input sighash[2];
    signal input values[n];
    signal output root;

    component m = PublicMerkleRootBits(n, 253);
    m.sighash[0] <== sighash[0];
    m.sighash[1] <== sighash[1];
    for (var j = 0; j < n; j++) {
        m.values[j] <== values[j];
    }
    root <== m.root;
}
