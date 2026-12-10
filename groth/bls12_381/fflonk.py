"""The fflonk verifier of snarkjs 0.7.6 on BLS12-381, with a SHA-256 transcript.

The same verifier as groth/fflonk/verifier.py (BN254), which describes the checks, the opening and the
witness; the opening's code (`opening`, `scalar_checks`) and the reference (fflonk/reference.py) are
shared, with the curve as a parameter.  What differs here:

  the key      snarkjs's own fflonk setup writes two constants of BN254's scalar field on every curve;
               keys and proofs come from tools/snarkjs_bls12381.mjs, which computes them in the curve's
               field (snarkjs.fflonk_key checks them).
  transcript   SHA-256 only.  A coordinate is absorbed as 48 bytes: the witness has it as two words
               (the top 128 bits, the low 256), the first with its upper half 0, and the program hashes
               16 + 32 bytes, checks the 384 bits below p, and makes the element from the two words.
  F_r          r has 255 bits: fr.py.  A challenge c is checked by digest - c = 0 (mod r), one
               reduction.  A hint (an inverse) is a word with its top bit 0.
  MSM          msm.py: a coordinate is an element of two words; a step of the loop, 2T + Q_1 + Q_2, is one
               function (G1.step).  Only the four proof points: the MSM's output is T + var_offset for
               T = q1 C1 + q2 C2 - num0 W1 + y W2, and A1 - C0 = T + v G1 with v = -e.
  pairing      e(-(A1 - C0), [1]_2) e(W2, [x]_2) e(-C0, [1]_2) = 1, written as
               e(-(T + var_offset), [1]_2) e(W2, [x]_2) e(var_offset - C0, [1]_2) e(-G1, [1]_2)^v = 1,
               by the check of the Groth16 verifier with both points of G2 fixed (pairing.py, fixed_b):
               the lines of [1]_2 and [x]_2 are constants of the program, the third pairing is a constant,
               and v is the check's public input, whose windows select factors of GT from constant tables
               (as the Groth16 verifier's public inputs).  The fixed-base product v G1 costs 21 M mWU in
               G1; its 32 window factors cost 12 M.

Witness: w_in holds the public inputs, C1 C2 W1 (each coordinate two words), the evaluations, the 5
challenge words, the inverse hints, the 8 column words, v, then the pairing check's part
(pairing.witness_shape: its points are -(T + var_offset) and W2, in Montgomery form).  The MSM's hints
(wv*), the pairing check's leaves and Q, and the padding are witness nodes of their own.
"""

from __future__ import annotations

from collections.abc import Sequence
from typing import Any

from ..core.binding import limbs_check, sighash_limbs
from ..core.budget import budget_ok
from ..core.curve import Curve
from ..core.dsl import CheckFailed, Tbalanced, WSpec, ensure, wbalanced, wv
from ..core.fp import WORD_MAX, Val
from ..core.frprog import FrDag, FrInts
from ..core.sym import JET_COST, SHA_CTX_W, E, Sym, words
from ..fflonk import reference
from ..fflonk.verifier import (
    CHALLENGES,
    EVALS,
    N_INV_FIXED,
    PAD_BLOCK,
    PAD_GROUPS,
    VAR_POINTS,
    Padding,
    opening,
    scalar_checks,
)
from . import msm as M
from . import pairing
from . import ref as B
from .fp import FQ, Fp, W
from .fr import FR, HINT_MAX, Fr
from .pairing import PairingCheck

P, R = B.P, B.R
LAM = M.GLV_LAMBDA
MODE = 'sha256'
K128 = 1 << 128
JET_COST.setdefault('sha_256_ctx_8_add_16', 747)
JET_COST.setdefault('is_zero_64', 80)


class Bls12381:
    """The curve, as fflonk/reference.py takes it."""

    R = B.R
    COORD_BYTES = 48
    G1_GEN = B.G1_GEN
    g1_on_curve = staticmethod(B.g1_on_curve)
    g1_add = staticmethod(B.g1_add)
    g1_mul = staticmethod(B.g1_mul)

    @staticmethod
    def pairing_ok(a1: B.G1Point, w2: B.G1Point, x2: B.G2Point) -> bool:
        return B.multi_pairing([(B.g1_neg(a1), B.G2_GEN), (w2, x2)]).is_one()


def verify(vk: dict[str, Any], proof: dict[str, Any], pub: Sequence[int]) -> dict[str, Any]:
    """The reference verifier on this curve: every value of snarkjs's fflonkVerify, and v['ok']."""
    return reference.verify(MODE, vk, proof, pub, Bls12381)


# ---------------------------------------------------------------------------------------------------
# The prover's side
def witness(vk: dict[str, Any], proof: dict[str, Any], pub: Sequence[int]) -> dict[str, Any] | None:
    """Everything the program needs but the pairing check's part, or None if the proof does not verify."""
    v = verify(vk, proof, pub)
    if not v['ok']:
        return None
    X = FrInts(R)
    ch = {k: v[k] for k in CHALLENGES}
    o = opening(X, vk, {k: proof[k] for k in EVALS}, list(pub), ch, R)
    ensure(o['q1'] == v['quotient1'] and o['q2'] == v['quotient2'] and o['e'] == v['e'], 'opening disagrees')
    scal = [o['q1'], o['q2'], (-o['num0']) % R, o['y']]
    var = M.var_witness([proof[k] for k in VAR_POINTS], scal)
    vfix = (-o['e']) % R
    # A1 = C0 + (the variable-base sum) + v G1; the program has the sum plus var_offset()
    s = B.g1_add(var['result'], M.neg(M.var_offset()))
    ensure(B.g1_add(B.g1_add(s, B.g1_mul(B.G1_GEN, vfix)), vk['C0']) == v['A1'], 'A1')
    scalar_checks(X, o, var['cols'], vfix, R, LAM)
    return {
        'pub': list(pub),
        'pts': [proof[k] for k in ('C1', 'C2', 'W1')],
        'ev': [proof[k] for k in EVALS],
        'ch': [ch[k] for k in CHALLENGES],
        'inv': X.hints,
        'cols': var['cols'],
        'v': vfix,
        'var': var,
        'T': var['result'],
        'W2': proof['W2'],
        'ref': v,
    }


# ---------------------------------------------------------------------------------------------------
# The program
def _T(n: int) -> str:
    return Tbalanced(['2^256'] * n)


def _W(ws: Sequence[int]) -> WSpec:
    return wbalanced([wv(256, x) for x in ws])


def _H(h: Sequence[int]) -> WSpec:
    """A hint of one element."""
    return wv(512, M.hint_spec(h)[0])


class Fflonk:
    """Generator of the verifier of a snarkjs fflonk key (bls12_381/snarkjs.fflonk_key).  bind: the first
    two public inputs are the sighash, two 128-bit limbs (high, low), as on BN254."""

    def __init__(self, fp: Fp, vk: dict[str, Any], bind: bool = False) -> None:
        self.fp, self.be = fp, fp.be
        self.fr = Fr(fp.be)
        self.cv, self.cvr = Curve(fp), Curve(self.fr)  # type: ignore[arg-type]
        self.vk, self.bind = vk, bind
        self.n = vk['nPublic']
        ensure(self.n >= (2 if bind else 1), 'public inputs: at least 1, and 2 for the binding')
        self.n_inv = N_INV_FIXED + max(1, self.n)
        # e(-(A1 - C0), [1]_2) = e(-T', [1]_2) e(var_offset, [1]_2) e(-G1, [1]_2)^v for the MSM's output
        # T' = T + var_offset and v = -e: the constant takes C0 and the offset, and v is the check's public
        # input, its windows' factors from tables of e(-G1, [1]_2)
        c0 = B.g1_add(M.var_offset(), B.g1_neg(vk['C0']))
        ensure(c0 is not None, 'C0 is the MSM offset')
        assert c0 is not None
        const = B.miller_loop(c0, B.G2_GEN)
        gt = [B.Fp12.one(), *pairing.gt_constants([B.g1_neg(B.G1_GEN)], B.G2_GEN)]
        self.pc = PairingCheck(fp, vk['X_2'], const, gt, fixed_b=B.G2_GEN)
        self.g1 = M.G1(fp)
        self.var = M.VarMsm(fp, prefix='wv')
        self.parts: dict[str, int] = {}

    # the witness
    def shape(self) -> list[Any]:
        """(public inputs, C1 C2 W1, evaluations, challenges, inverses, columns, v, the pairing's part)"""
        return [
            words(self.n),
            [[words(2), words(2)] for _ in range(3)],
            words(len(EVALS)),
            words(len(CHALLENGES)),
            words(self.n_inv),
            words(8),
            E('', 256, 0),
            pairing.witness_shape(fixed=True),
        ]

    def witness_type(self) -> str:
        pts = Tbalanced([Tbalanced([_T(2), _T(2)])] * 3)
        parts = [_T(self.n), pts, _T(len(EVALS)), _T(len(CHALLENGES)), _T(self.n_inv), _T(8), '2^256']
        return Tbalanced(parts + [pairing.witness_type(fixed=True)])

    def witness_bits(self) -> int:
        return 256 * (self.n + 12 + len(EVALS) + len(CHALLENGES) + self.n_inv + 8 + 1) + pairing.witness_bits(
            fixed=True
        )

    def witness(self, proof: dict[str, Any], pub: Sequence[int], sighash: bytes | int | None = None) -> dict[str, Any]:
        """The witness of a proof (snarkjs.fflonk_proof) for the public inputs, or CheckFailed.  With a
        binding, the sighash must be the first two public inputs."""
        w = witness(self.vk, proof, pub)
        if w is None:
            raise CheckFailed('the proof does not verify')
        if self.bind:
            ensure(sighash is not None, 'the sighash')
            assert sighash is not None
            ensure(list(pub[:2]) == sighash_limbs(sighash), 'the first two public inputs are not the sighash')
        w['pairing'] = self.pc.prover.witness([(M.neg(w['T']), B.G2_GEN), (w['W2'], self.vk['X_2'])], [w['v']])
        ensure(w['pairing'] is not None, 'pairing witness')
        return w

    def cost(self, estimate: int, pad: int) -> int:
        """The cost of a spend with `pad` blocks of padding: compile's estimate counts every group."""
        return estimate - self.padding.saved(pad)

    def pad_for(self, estimate: int, program_bytes: int, witness_bytes: int, slack: int = 64) -> int:
        """The fewest blocks of padding whose budget covers the cost (see fflonk/verifier.py)."""
        for blocks in range(2**PAD_GROUPS):
            if budget_ok(self.cost(estimate, blocks), program_bytes - slack, witness_bytes + PAD_BLOCK * blocks):
                return blocks
        raise CheckFailed('the padding cannot cover the cost')

    def witness_value(self, w: dict[str, Any], pad: int = 0) -> dict[str, WSpec]:
        """The witness as harness value specs, by witness node, with `pad` blocks of padding."""
        coord = lambda x: _W([x >> 256, x & WORD_MAX])
        main = [
            _W(w['pub']),
            wbalanced([wbalanced([coord(pt[0]), coord(pt[1])]) for pt in w['pts']]),
            _W(w['ev']),
            _W(w['ch']),
            _W([FR.to_mont(x) for x in w['inv']]),
            _W(w['cols']),
            wv(256, w['v']),
            pairing.witness_value(w['pairing']),
        ]
        nodes = {'w_in': wbalanced(main), **pairing.witness_nodes(w['pairing'])}
        nodes.update(M.var_nodes(w['var']))
        nodes.update(Padding.value(pad))
        return nodes

    # the program
    def program(self) -> E:
        """The unit-typed E of the whole verifier over the witness environment."""
        be = self.be
        be.env[0] = self.witness_bits()
        pub, pts, ev, ch, inv, cols, v, pw = be._unpack('', self.shape())
        (ppts, ac), rz = pw
        parts = {
            'ranges': self.ranges(pub, pts, ev, ch, v),
            'transcript': self.transcript(pub, pts, ev, ch),
            'opening': self.opening(pub, ev, ch, inv, cols, v),
            'msm': self.msm(pts, cols, ppts),
            'pairing': self.pairing(v, ppts, ac, rz),
        }
        if self.bind:
            parts['binding'] = limbs_check(be, pub[0], pub[1])
        self.padding = Padding(be)
        parts['padding'] = self.padding.program()
        self.parts = {k: e.c for k, e in parts.items()}
        return be.checks(list(parts.values()))

    def coord_range(self, c: Any) -> E:
        """A coordinate (top word, low word) is below p: the top word's upper half is 0, and the six 64-bit
        limbs below it are compared with p's from the most significant."""
        be = self.be
        hi, lo = c
        limbs = [be.sub(hi, pth, 64) for pth in ('IO', 'II')] + [
            be.sub(lo, pth, 64) for pth in ('OO', 'OI', 'IO', 'II')
        ]
        consts = [be.const(64, (P >> (64 * (5 - i))) & (2**64 - 1)) for i in range(6)]
        flag = be.lt64(limbs[5], consts[5])
        for i in (4, 3, 2, 1, 0):
            flag = be.or1(be.lt64(limbs[i], consts[i]), be.and1(be.eq64(limbs[i], consts[i]), flag))
        zero = [be.verify(be.jet('is_zero_64', be.sub(hi, pth, 64), 1)) for pth in ('OO', 'OI')]
        return be.checks(zero + [be.verify(flag)])

    def ranges(self, pub: Any, pts: Any, ev: Any, ch: Any, v: Any) -> E:
        """The words below r, the coordinates below p."""
        lt = self.cv.lt_const_check
        out = [lt(Val(w, 0), R).e for w in list(pub) + list(ev) + list(ch) + [v]]
        out += [self.coord_range(c) for pt in pts for c in pt]
        return self.be.checks(out)

    def transcript_items(self, pub: Any, pts: Any, ev: Any, ch: Any) -> list[list[Any]]:
        """What each challenge hashes, in snarkjs's order: E's of 16, 32 or 64 bytes."""
        be = self.be
        c0 = int.from_bytes(reference.point_bytes(self.vk['C0'], 48), 'big')  # 96 bytes: 64 + 32
        point = lambda pt: [x for hi, lo in pt for x in (be.sub(hi, 'I', 128), lo)]
        return [
            [be.const(512, c0 >> 256), be.const(256, c0 & WORD_MAX)] + list(pub) + point(pts[0]),
            [ch[0]],
            [ch[1]] + point(pts[1]),
            [ch[2]] + list(ev),
            [ch[3]] + point(pts[2]),
        ]

    def digest(self, items: Sequence[E]) -> E:
        be = self.be
        h = be.jet('sha_256_ctx_8_init', be.unit(), SHA_CTX_W)
        for x in items:
            h = be.jet(f'sha_256_ctx_8_add_{x.w // 8}', be.pair(h, x), SHA_CTX_W)
        return be.jet('sha_256_ctx_8_finalize', h, 256)

    def transcript(self, pub: Any, pts: Any, ev: Any, ch: Any) -> E:
        """Each challenge word is its digest mod r: digest - c is a multiple of r."""
        fr, cvr = self.fr, self.cvr
        out = []
        for items, c in zip(self.transcript_items(pub, pts, ev, ch), ch):
            d = fr.lin_const([(Val(self.digest(items), WORD_MAX), 1), (Val(c, R - 1), -1)])
            out.append(cvr.zero_check(d).e)
        return self.be.checks(out)

    def opening(self, pub: Any, ev: Any, ch: Any, inv: Any, cols: Any, v: Any) -> E:
        """The opening in F_r and the checks of the scalars' words."""
        fr, be = self.fr, self.be
        tm = lambda w, hi: fr.to_mont(Val(w, hi))
        names = [f'pub{i}' for i in range(self.n)] + EVALS + CHALLENGES + [f'col{i}' for i in range(8)] + ['v']
        vals = (
            [tm(w, R - 1) for w in pub]
            + [tm(w, R - 1) for w in ev]
            + [tm(w, R - 1) for w in ch]
            + [tm(w, 2**M.HALF_BITS - 1) for w in cols]
            + [tm(v, R - 1)]
        )
        hints = [Val(w, HINT_MAX) for w in inv]
        top = [be.verify(be.not1(be.bit(w, 255))) for w in inv]

        def body(a):
            ins = dict(zip(names, a[: len(names)]))
            dag = FrDag(ins, a[len(names) :])
            o = opening(
                dag,
                self.vk,
                {k: dag[k] for k in EVALS},
                [dag[f'pub{i}'] for i in range(self.n)],
                {k: dag[k] for k in CHALLENGES},
                R,
            )
            scalar_checks(dag, o, [dag[f'col{i}'] for i in range(8)], dag['v'], R, LAM)
            ensure(dag.n_hints == self.n_inv, 'inverse hints')
            return dag.run(fr, [], lambda c, checks, outs: be.checks([chk.e for chk in checks]))

        return be.checks(top + [fr.scope(vals + hints, body)])

    def element(self, c: Any) -> W:
        """The element of a coordinate x = hi 2^256 + lo, in Montgomery form: lo R + hi 2^256 R."""
        fp = self.fp
        hi, lo = c
        return fp.dot(
            [
                (fp.from_word(Val(lo, WORD_MAX)), fp.const(FQ.R_MOD_P)),
                (fp.from_word(Val(hi, K128 - 1)), fp.const((1 << 256) * FQ.R_MOD_P)),
            ]
        )

    def msm(self, pts: Any, cols: Any, ppts: Any) -> E:
        """T + var_offset from the points and the words, against the pairing's first point (its negation);
        the proof's points on the curve (the pairing check does it for W2)."""
        fp, be, g1 = self.fp, self.be, self.g1
        U = self.pc.U
        norm = lambda w: g1._fits(fp.normalize(U(w)), M.TB, 'a normalised point')
        vals = [
            [[g1._fits(self.element(x), M.TB, 'x'), g1._fits(self.element(y), M.TB, 'y')] for x, y in pts],
            [norm(ppts[2]), norm(ppts[3])],  # W2
            [norm(ppts[0]), norm(ppts[1])],  # -(T + var_offset)
            [Val(w, WORD_MAX) for w in cols],
        ]

        def body(a):
            p3, w2, ps, cw = a
            four = fp.const(4)
            on_curve = [
                fp.zero_check(fp.dot([(y, y), (fp.dot([(x, x)]), x, -1)], minus=[four], fold=False)).e for x, y in p3
            ]
            points = [[x.e, y.e] for x, y in p3] + [[w2[0].e, w2[1].e]]
            s, col_checks = self.var.program(points, [c.e for c in cw])

            def cmp(acc, lift):
                sx, sy = be.split(acc[0], [E('', 512, 0)] * 2)
                px, py = (W(lift(x.e), x.b0, x.b1) for x in ps)
                same_x = fp.eq_check(W(sx, *M.TB), px)
                opposite_y = fp.zero_check(fp.lin([W(sy, *M.TB), py], canon=True))
                return be.checks([same_x.e, opposite_y.e])

            return be.checks(on_curve + col_checks + [be.let([s], cmp)])

        return fp.scope(vals, body)

    def pairing(self, v: Any, ppts: Any, ac: Any, rz: Any) -> E:
        out = self.pc.program({'x': [Val(v, R - 1)], 'words': [v]}, ppts, ac, rz)
        self.pairing_parts = dict(self.pc.parts)
        return out

    @classmethod
    def compile(cls, vk: dict[str, Any], bind: bool = False) -> tuple[str, Fflonk, int]:
        """The verifier of a key: (program text, its generator, cost bound in mWU with every group of
        padding taken)."""
        be = Sym(0)
        g = cls(Fp(be), vk, bind)
        body = g.program()
        be.em.define('w_in', 'witness', f'_ -> {g.witness_type()}')
        be.em.define('main', f'comp w_in ({body.t})')
        # each witness node is read once: a spender may unshare a node and give each copy its own value
        uses = be.em.tree_uses()
        nodes = [name for name, expr, _ in be.em.defs if expr == 'witness']
        ensure(all(uses.get(name) == 1 for name in nodes), 'a witness node is read more than once')
        return be.em.text(), g, 2 * (100 + g.witness_bits()) + body.c
