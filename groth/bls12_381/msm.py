"""G1 multi-scalar multiplication on BLS12-381, checked with hints, for the fflonk verifier.

The method is groth/core/msm.py's, which describes it: the group law with the prover's slopes and
inverses (ADD, DBL), the variable-base part with GLV columns of 128 digits +-1 and runtime tables of
eight sums per group of four columns (VarMsm), and the fixed-base part with windows of constant tables
(FixedMsm).  What differs here:

  the field   a coordinate is an element of two words (bls12_381/fp.py).  A point is (x, y), 1024 bits;
              a hint is an element whose first word is below 2^254 and whose second is below 2^192 (the
              prover gives it folded, fp.Field.fold_words), so that its products need no split.
  addition    the only hint is d, the inverse of x_Q - x_T: the program checks d (x_Q - x_T) = 1 and
              computes the slope d (y_Q - y_T), one product less than checking a given slope.  The two
              entries E + Q, E - Q of a table have the same d: one function (ADD2) makes both from one
              hint, checked once.
  GLV         phi(x, y) = (BETA x, y) = [LAMBDA] (x, y) with LAMBDA = x^2 - 1 for the curve's parameter x,
              and the basis (x^2 - 1, -1), (1, x^2) of the lattice of (a, b) with a + LAMBDA b = 0 mod r.
  the scalar  r has 255 bits: the top window of the fixed base has 7.

A relation is checked by a zero check on a reduction of products only, so that its value is below 2 q
and is compared with two multiples of q.
"""

from __future__ import annotations

import hashlib
from collections.abc import Sequence
from typing import Any

from ..core.curve import Curve, chain
from ..core.dsl import Tbalanced, balanced_paths, ensure
from ..core.fp import Val
from ..core.sym import JET_COST, E, is_sym
from . import ref as B
from .fp import FQ, K128, WORD_MAX, Fp, W, to_mont, wide

P, R = B.P, B.R
G1Point = tuple[int, int]

# ---------------------------------------------------------------------------------------------------
# GLV for G1
GLV_LAMBDA = B.X * B.X - 1
GLV_V1 = (B.X * B.X - 1, -1)
GLV_V2 = (1, B.X * B.X)
HALF_BITS = 128  # digits per column


def _beta() -> int:
    """The cube root of unity with (BETA x, y) = [LAMBDA] (x, y) on G1."""
    want = B.g1_mul(B.G1_GEN, GLV_LAMBDA)
    for g in range(2, 50):
        b = pow(g, (P - 1) // 3, P)
        for cand in (b, b * b % P):
            if cand != 1 and (cand * B.G1_GEN[0] % P, B.G1_GEN[1]) == want:
                return cand
    raise AssertionError('no GLV beta')


GLV_BETA = _beta()
assert (GLV_LAMBDA**2 + GLV_LAMBDA + 1) % R == 0
assert all((v[0] + GLV_LAMBDA * v[1]) % R == 0 for v in (GLV_V1, GLV_V2))
assert GLV_V1[0] * GLV_V2[1] - GLV_V1[1] * GLV_V2[0] == R


def _offset_point() -> G1Point:
    """A point of G1 by try-and-increment from a label, times the cofactor: the MSM's accumulator starts
    here (core/msm.py explains why not at the first entry)."""
    x = int.from_bytes(hashlib.sha256(b'simple-groth16 fflonk MSM start, BLS12-381').digest(), 'big') % P
    while True:
        y2 = (x**3 + 4) % P
        y = pow(y2, (P + 1) // 4, P)
        if y * y % P == y2:
            pt = B.g1_mul_unreduced((x, y), B.H1)
            if pt is not None:
                return pt
        x += 1


START = _offset_point()


def var_offset(bits: int = HALF_BITS) -> G1Point:
    """2^(bits - 1) START: what the variable-base sum carries besides the products."""
    out = B.g1_mul(START, 1 << (bits - 1))
    assert out is not None
    return out


def phi(pt: G1Point) -> G1Point:
    return (GLV_BETA * pt[0] % P, pt[1])


def glv_halves(k: int) -> tuple[int, int]:
    """(n1, n2), both odd, |n| < 2^128, with k = n1 + LAMBDA n2 (mod r): Babai's rounding on the basis,
    then the combination of basis vectors that makes both odd.  The basis vectors' parities are (1, 1),
    (1, 0), and their sum's (0, 1), so one of them always does."""
    det = R
    rnd = lambda a: (2 * a + det) // (2 * det)
    c1, c2 = rnd(GLV_V2[1] * k), rnd(-GLV_V1[1] * k)
    k1 = k - c1 * GLV_V1[0] - c2 * GLV_V2[0]
    k2 = -c1 * GLV_V1[1] - c2 * GLV_V2[1]
    best = None
    for a in (0, 1, -1):
        for b in (0, 1, -1):
            n1, n2 = k1 + a * GLV_V1[0] + b * GLV_V2[0], k2 + a * GLV_V1[1] + b * GLV_V2[1]
            if n1 % 2 and n2 % 2 and (best is None or max(abs(n1), abs(n2)) < max(map(abs, best))):
                best = (n1, n2)
    assert best is not None
    n1, n2 = best
    ensure((n1 + GLV_LAMBDA * n2 - k) % R == 0 and max(abs(n1), abs(n2)) < 2**HALF_BITS, 'GLV decomposition')
    return n1, n2


def half_word(n: int, bits: int = HALF_BITS) -> int:
    """C with n = 2 C - (2^bits - 1), for odd n with |n| < 2^bits: the column's digits are its bits."""
    ensure(n % 2 == 1 and abs(n) < 2**bits, 'an odd half below 2^bits')
    return (n + 2**bits - 1) // 2


def half_value(c: int, bits: int = HALF_BITS) -> int:
    return 2 * c - (2**bits - 1)


# ---------------------------------------------------------------------------------------------------
# The prover's side: the group law with its hints, on affine points (x, y) as integers
def add_hint(t: G1Point, q: G1Point) -> tuple[G1Point, list[int]]:
    """T + Q and its hint [d], the inverse of x_Q - x_T (a plain integer mod p)."""
    dx = (q[0] - t[0]) % P
    ensure(dx != 0, 'an addition with x_Q = x_T')
    d = pow(dx, -1, P)
    lam = (q[1] - t[1]) * d % P
    x3 = (lam * lam - t[0] - q[0]) % P
    return (x3, (lam * (t[0] - x3) - t[1]) % P), [d]


def dbl_hint(t: G1Point) -> tuple[G1Point, list[int]]:
    ensure(t[1] != 0, 'doubling a point with y = 0')
    lam = 3 * t[0] * t[0] * pow(2 * t[1], -1, P) % P
    x3 = (lam * lam - 2 * t[0]) % P
    return (x3, (lam * (t[0] - x3) - t[1]) % P), [lam]


def step_hint(t: G1Point, qs: Sequence[G1Point]) -> tuple[G1Point, list[int]]:
    """2T + Q_1 + ... + Q_n as (T + Q_1) + T, then + Q_2 ...: the hints d_1, lambda_2 of the first two
    additions, then d, lambda of each later one (G1.step_body)."""
    q = qs[0]
    dx = (q[0] - t[0]) % P
    ensure(dx != 0, 'an addition with x_Q = x_T')
    d1 = pow(dx, -1, P)
    u, _ = add_hint(t, q)
    v, _ = add_hint(t, u)  # the slope from T to U
    l2 = (u[1] - t[1]) * pow((u[0] - t[0]) % P, -1, P) % P
    hints = [d1, l2]
    for q in qs[1:]:
        dx = (q[0] - v[0]) % P
        ensure(dx != 0, 'an addition with x_Q = x_T')
        d = pow(dx, -1, P)
        hints += [d, (q[1] - v[1]) * d % P]
        v, _ = add_hint(v, q)
    return v, hints


def neg(pt: G1Point) -> G1Point:
    return (pt[0], (-pt[1]) % P)


def group_table(qs: Sequence[G1Point]) -> tuple[list[G1Point], list[list[int]]]:
    """The 2^(g-1) sums Q1 +- Q2 ... +- Qg, entry index with the sign of Q2 as its top bit (1: minus), and
    the hints in the order the program reads them, level by level: one for each pair E + Q, E - Q, whose
    additions have the same inverse (x_Q - x_E)."""
    level, hints = [qs[0]], []
    for q in qs[1:]:
        nxt = []
        for e in level:
            plus, h = add_hint(e, q)
            minus, h2 = add_hint(e, neg(q))
            ensure(h == h2, 'the two additions of a pair share their hint')
            nxt += [plus, minus]
            hints.append(h)
        level = nxt
    return level, hints


def var_witness(points: Sequence[G1Point], scalars: Sequence[int], bits: int = HALF_BITS) -> dict[str, Any]:
    """The hints of sum_i scalars[i] points[i]: the column words, the tables' hints, each step's.  With
    bits < 128 (tests), the scalars are taken as given halves: columns (P_i, 2 C_i - (2^bits - 1))."""
    if bits == HALF_BITS:
        cols: list[tuple[G1Point, int]] = []
        for pt, k in zip(points, scalars):
            n1, n2 = glv_halves(k % R)
            cols += [(pt, n1), (phi(pt), n2)]
    else:
        cols = list(zip(points, scalars))
    ensure(len(cols) % 4 == 0, 'columns in groups of 4')
    groups = [cols[i : i + 4] for i in range(0, len(cols), 4)]
    tables, table_hints = [], []
    for g in groups:
        tab, h = group_table([q for q, _ in g])
        tables.append(tab)
        table_hints.append(h)
    cw = [half_word(n, bits) for _, n in cols]
    steps: list[list[list[int]]] = []
    t: G1Point | None = None
    for j in range(bits - 1, -1, -1):
        if t is None:
            t = START  # a doubling of START would add nothing: the first step only adds
        hs: list[list[int]] = []
        es = []
        for gi in range(len(groups)):
            c = [(cw[4 * gi + k] >> j) & 1 for k in range(4)]
            idx = (c[0] ^ c[1]) * 4 + (c[0] ^ c[2]) * 2 + (c[0] ^ c[3])
            es.append(tables[gi][idx] if c[0] else neg(tables[gi][idx]))
        if j == bits - 1:  # the first step adds only
            for e in es:
                t, ha = add_hint(t, e)
                hs.append(ha)
        else:
            t, hstep = step_hint(t, es)
            hs.append(hstep)
        steps.append(hs)
    expect: G1Point | None = var_offset(bits)
    for q, n in cols:
        expect = B.g1_add(expect, B.g1_mul_unreduced(q, n % R))
    ensure(t == expect, 'the MSM')
    return {'cols': cw, 'tables': table_hints, 'steps': steps, 'result': t}  # the sum plus var_offset(bits)


# fixed base: windows of 8 bits, the top one 7 (r has 255 bits)
FIXED_WINDOWS = [(lo, 8) for lo in range(0, 248, 8)] + [(248, 7)]


def fixed_tables(g: G1Point, extra: G1Point | None = None) -> tuple[G1Point, list[list[G1Point]]]:
    """-(sum_j 2^lo_j G + extra), and per window the entries (d + 1) 2^lo G for its digits d."""
    offset = extra
    tabs = []
    for lo, w in FIXED_WINDOWS:
        base = B.g1_mul(g, 1 << lo)
        offset = B.g1_add(offset, base)
        tab: list[G1Point] = []
        e = base
        for _ in range(1 << w):
            assert e is not None
            tab.append(e)
            e = B.g1_add(e, base)
        tabs.append(tab)
    assert offset is not None
    return neg(offset), tabs


_FIXED: dict[tuple[G1Point, G1Point | None], tuple[G1Point, list[list[G1Point]]]] = {}


def fixed(g: G1Point, extra: G1Point | None = None) -> tuple[G1Point, list[list[G1Point]]]:
    if (g, extra) not in _FIXED:
        _FIXED[(g, extra)] = fixed_tables(g, extra)
    return _FIXED[(g, extra)]


def fixed_witness(g: G1Point, v: int, extra: G1Point | None = None) -> dict[str, Any]:
    """The hints of v g - extra for a canonical v < r."""
    ensure(0 <= v < R, 'a canonical scalar')
    start, tabs = fixed(g, extra)
    t, hints = start, []
    for (lo, w), tab in zip(FIXED_WINDOWS, tabs):
        t, h = add_hint(t, tab[(v >> lo) & ((1 << w) - 1)])
        hints.append(h)
    ensure(t == B.g1_add(B.g1_mul(g, v), None if extra is None else neg(extra)), 'the fixed-base product')
    return {'hints': hints, 'result': t}


# ---------------------------------------------------------------------------------------------------
# The program
UNIT1 = FQ.FOLD1 + 2 * K128  # what a fold adds to a second word, with room
TB = (FQ.FOLD0, 3 * UNIT1)  # the words of a coordinate of T, of x_Q, and of a table entry
YQ = (3 * FQ.FOLD0, 6 * UNIT1)  # the words of y_Q: a table entry's y, or its negation
HINT = (2**254 - 1, 2**192 - 1)  # the words of a hint


def mont(xs: Sequence[int]) -> list[tuple[int, int]]:
    """Field elements as folded Montgomery words (lo, hi)."""
    return [FQ.fold_words(to_mont(x % P)) for x in xs]


def mont_words(xs: Sequence[int]) -> list[int]:
    return [w for x in mont(xs) for w in x]


def hint_spec(xs: Sequence[int]) -> list[int]:
    """Hints as 512-bit witness values."""
    return [(lo << 256) | hi for lo, hi in mont(xs)]


def point_type() -> str:
    return Tbalanced(['2^512'] * 2)


class G1:
    """The group law: ADD ((T, Q), d) -> T + Q, DBL (T, lambda) -> 2T and ADD2 ((T, Q), d) -> (T + Q,
    T - Q), functions of the program (Sym) or bodies (Num); points are pairs of elements, T's within TB,
    Q's x within TB and y within YQ (ADD2: within TB)."""

    def __init__(self, fp: Fp) -> None:
        self.fp, self.be = fp, fp.be
        be = self.be
        JET_COST.setdefault('is_zero_64', 80)
        if 'G1ADD' in getattr(be, 'fns', {}):
            self.ADD, self.DBL, self.ADD2 = be.fns['G1ADD'], be.fns['G1DBL'], be.fns['G1ADD2']
            return
        self.ADD = be.function('G1ADD', [[wide(2), wide(2)], E('', 512, 0)], self.add_body)
        self.DBL = be.function('G1DBL', [wide(2), E('', 512, 0)], self.dbl_body)
        self.ADD2 = be.function('G1ADD2', [[wide(2), wide(2)], E('', 512, 0)], self.add2_body)
        if is_sym(be):
            be.fns['G1ADD'], be.fns['G1DBL'], be.fns['G1ADD2'] = self.ADD, self.DBL, self.ADD2

    def step_fn(self, n: int) -> Any:
        """STEP<n>: ((T, (Q_1 .. Q_n)), hints) -> 2T + Q_1 + ... + Q_n (step_body)."""
        be = self.be
        name = f'G1STEP{n}'
        if is_sym(be) and name in be.fns:
            return be.fns[name]
        qshape = wide(2) if n == 1 else [wide(2) for _ in range(n)]
        fn = be.function(name, [[wide(2), qshape], wide(2 * n)], self.step_body(n))
        if is_sym(be):
            be.fns[name] = fn
        return fn

    def step_body(self, n: int) -> Any:
        """2T + Q_1 + ... + Q_n with the hints of step_hint, 4 + 3 (n - 1) reductions and the final y.

        U = T + Q_1 from d_1: d_1 (x_Q1 - x_T) = 1, lambda_1 = d_1 (y_Q1 - y_T), x_U; its y is not needed.
        V = U + T from the slope lambda_2 it gives: (lambda_2 + lambda_1)(x_U - x_T) + 2 y_T = 0, which
        fixes lambda_2 unless x_U = x_T, and then asks y_T = 0, which no point of E(F_p) has (its order is
        odd).  Each later Q from d, lambda: d (x_Q - x_V) = 1 and lambda (x_Q - x_V) = y_Q - y_V.  A y is
        kept as a sum of products of reduced values, y_V = lambda_2 (x_T - x_V) - y_T and so on, which the
        next check takes as its terms: only the last is reduced."""
        fp = self.fp
        dot, lin = fp.dot, fp.lin

        def body(accs):
            (tp, qs), hs = accs
            qs = [qs] if n == 1 else qs
            c = {'xt': W(tp[0], *TB), 'yt': W(tp[1], *TB)}
            for i, (xq, yq) in enumerate(qs):
                c[f'xq{i}'], c[f'yq{i}'] = W(xq, *TB), W(yq, *YQ)
            for i, h in enumerate(hs):
                c[f'h{i}'] = W(h, *HINT)

            def terms(c, y, extra=()):
                """The terms of a lazy y = sum a (pos - neg) + sum cpos - sum cneg, with extra products."""
                prods, cpos, cneg = y
                out = [(c[a], lin([c[x] for x in pos], [c[x] for x in neg])) for a, pos, neg in prods] + list(extra)
                if not cpos and len(cneg) == 1:
                    out.append((c[cneg[0]], fp.const(-1)))
                elif cpos or cneg:
                    out.append((lin([c[x] for x in cpos], [c[x] for x in cneg]), fp.const(1)))
                return out

            one = fp.const(1)
            steps: list[tuple] = [
                ('push', ['dx0', 'dy0'], lambda c: [lin([c['xq0']], [c['xt']]), lin([c['yq0']], [c['yt']])]),
                ('check', lambda c: fp.zero_check(dot([(c['h0'], c['dx0'])], minus=[one], fold=False))),
                ('push', ['l1'], lambda c: [dot([(c['h0'], c['dy0'])])]),
                ('push', ['xu'], lambda c: [dot([(c['l1'], c['l1']), (lin([c['xt'], c['xq0']]), fp.const(-1))])]),
                (
                    'check',
                    lambda c: fp.zero_check(
                        dot(
                            [(lin([c['h1'], c['l1']]), lin([c['xu']], [c['xt']])), (c['yt'], fp.const(2))],
                            fold=False,
                        )
                    ),
                ),
                ('push', ['x1'], lambda c: [dot([(c['h1'], c['h1']), (lin([c['xt'], c['xu']]), fp.const(-1))])]),
            ]
            y: tuple = ([('h1', ['xt'], ['x1'])], [], ['yt'])  # y_V
            for i in range(1, n):
                d, lam, xp, xn, xq, yq = f'h{2 * i}', f'h{2 * i + 1}', f'x{i}', f'x{i + 1}', f'xq{i}', f'yq{i}'
                dx = f'dx{i}'
                yc = (y[0], y[1], y[2] + [yq])  # y_V - y_Q
                steps += [
                    ('push', [dx], lambda c, xq=xq, xp=xp: [lin([c[xq]], [c[xp]])]),
                    ('check', lambda c, d=d, dx=dx: fp.zero_check(dot([(c[d], c[dx])], minus=[one], fold=False))),
                    (
                        'check',
                        lambda c, lam=lam, dx=dx, yc=yc: fp.zero_check(
                            dot(terms(c, yc, [(c[lam], c[dx])]), fold=False)
                        ),
                    ),
                    (
                        'push',
                        [xn],
                        lambda c, lam=lam, xp=xp, xq=xq: [dot([(c[lam], c[lam]), (lin([c[xp], c[xq]]), fp.const(-1))])],
                    ),
                ]
                # y' = lambda (x_V - x') - y_V
                y = ([(lam, [xp], [xn])] + [(a, neg, pos) for a, pos, neg in y[0]], y[2], y[1])

            def out(c, checks):
                x = self._fits(c[f'x{n}'], TB, 'x of the sum')
                yv = self._fits(dot(terms(c, y)), TB, 'y of the sum')
                if not is_sym(self.be):
                    return [x.e, yv.e]
                return self.be.seq(self.be.checks([ch.e for ch in checks]), fp.pack([x, yv]))

            return self._with_hints(chain(fp, c, steps, out), hs)  # type: ignore[arg-type]

        return body

    def step(self, t: Any, qs: Sequence[Any], leaf: Any) -> Any:
        return self.be.call(self.step_fn(len(qs)), [[t, qs[0] if len(qs) == 1 else list(qs)], leaf])

    def hint_check(self, w: Any) -> Any:
        """The hint's first word is below 2^254 and its second below 2^192."""
        be = self.be
        if not is_sym(be):
            ensure(w[0] >> 254 == 0 and w[1] >> 192 == 0, 'a hint out of range')
            return 0
        lo = be.not1(be.jet('or_1', be.sub(w, 'O' + 'OOOOOOO', 2), 1))
        return be.verify(be.and1(lo, be.jet('is_zero_64', be.sub(w, 'IOO', 64), 1)))

    def _fits(self, v: W, b: tuple[int, int], what: str) -> W:
        ensure(v.b0 <= b[0] and v.b1 <= b[1], f'bound: {what}')
        return v

    def _y3(self, c: dict[str, Any]) -> W:
        fp = self.fp
        return fp.dot([(c['lam'], fp.lin([c['xt']], [c['x3']])), (c['yt'], fp.const(-1))])

    def _out(self, c: dict[str, Any], checks: Sequence[Val]) -> Any:
        fp, be = self.fp, self.be
        y3 = self._y3(c)
        self._fits(c['x3'], TB, 'x of the sum')
        self._fits(y3, TB, 'y of the sum')
        if not is_sym(be):
            return [c['x3'].e, y3.e]
        return be.seq(be.checks([ch.e for ch in checks]), fp.pack([c['x3'], y3]))

    def _with_hints(self, out: Any, hints: Sequence[Any]) -> Any:
        """The body's result after the range checks of its hints (read in the function's environment)."""
        be = self.be
        checks = [self.hint_check(h) for h in hints]
        return be.seq(be.checks(checks), out) if is_sym(be) else out

    def add_body(self, accs: Any) -> Any:
        """T + Q from d = 1 / (x_Q - x_T): the slope is d (y_Q - y_T), and d (x_Q - x_T) = 1 is checked."""
        fp = self.fp
        ((xt, yt), (xq, yq)), d = accs
        dot, lin = fp.dot, fp.lin
        c = {'xt': W(xt, *TB), 'yt': W(yt, *TB), 'xq': W(xq, *TB), 'yq': W(yq, *YQ), 'd': W(d, *HINT)}
        steps = [
            ('push', ['dx', 'dy'], lambda c: [lin([c['xq']], [c['xt']]), lin([c['yq']], [c['yt']])]),
            ('check', lambda c: fp.zero_check(dot([(c['d'], c['dx'])], minus=[fp.const(1)], fold=False))),
            ('push', ['lam'], lambda c: [dot([(c['d'], c['dy'])])]),
            ('push', ['x3'], lambda c: [dot([(c['lam'], c['lam']), (lin([c['xt'], c['xq']]), fp.const(-1))])]),
        ]
        return self._with_hints(chain(fp, c, steps, self._out), [d])  # type: ignore[arg-type]

    def add2_body(self, accs: Any) -> Any:
        """(T + Q, T - Q) from d = 1 / (x_Q - x_T), which the two additions share: one check, and for each
        sign the slope d (+-y_Q - y_T) and the sum."""
        fp, be = self.fp, self.be
        ((xt, yt), (xq, yq)), d = accs
        dot, lin = fp.dot, fp.lin
        c = {'xt': W(xt, *TB), 'yt': W(yt, *TB), 'xq': W(xq, *TB), 'yq': W(yq, *TB), 'd': W(d, *HINT)}
        x3 = lambda lam: lambda c: dot([(c[lam], c[lam]), (lin([c['xt'], c['xq']]), fp.const(-1))])
        steps = [
            (
                'push',
                ['dx', 'dyp', 'dym'],
                lambda c: [lin([c['xq']], [c['xt']]), lin([c['yq']], [c['yt']]), lin([], [c['yq'], c['yt']])],
            ),
            ('check', lambda c: fp.zero_check(dot([(c['d'], c['dx'])], minus=[fp.const(1)], fold=False))),
            ('push', ['lamp', 'lamm'], lambda c: [dot([(c['d'], c['dyp'])]), dot([(c['d'], c['dym'])])]),
            ('push', ['x3p', 'x3m'], lambda c: [x3('lamp')(c), x3('lamm')(c)]),
        ]

        def out(c, checks):
            pts = []
            for lam, x in (('lamp', 'x3p'), ('lamm', 'x3m')):
                y = dot([(c[lam], lin([c['xt']], [c[x]])), (c['yt'], fp.const(-1))])
                pts.append([self._fits(c[x], TB, 'x of the sum'), self._fits(y, TB, 'y of the sum')])
            if not is_sym(be):
                return [[v.e for v in pt] for pt in pts]
            return be.seq(be.checks([ch.e for ch in checks]), fp.pack(pts))

        return self._with_hints(chain(fp, c, steps, out), [d])  # type: ignore[arg-type]

    def dbl_body(self, accs: Any) -> Any:
        fp = self.fp
        (xt, yt), lam = accs
        dot, lin = fp.dot, fp.lin
        c = {'xt': W(xt, *TB), 'yt': W(yt, *TB), 'lam': W(lam, *HINT)}
        steps = [
            (  # 2 lambda y = 3 x^2
                'check',
                lambda c: fp.zero_check(
                    dot(
                        [(c['lam'], lin([c['yt'], c['yt']])), (c['xt'], lin([], [c['xt'], c['xt'], c['xt']]))],
                        fold=False,
                    )
                ),
            ),
            ('push', ['x3'], lambda c: [dot([(c['lam'], c['lam']), (c['xt'], fp.const(-2))])]),
        ]
        return self._with_hints(chain(fp, c, steps, self._out), [lam])  # type: ignore[arg-type]

    def add(self, t: Any, q: Any, leaf: Any) -> Any:
        return self.be.call(self.ADD, [[t, q], leaf])

    def dbl(self, t: Any, leaf: Any) -> Any:
        return self.be.call(self.DBL, [t, leaf])

    def add2(self, t: Any, q: Any, leaf: Any) -> Any:
        """(T + Q, T - Q): Sym, an E of the two points; Num, the two."""
        return self.be.call(self.ADD2, [[t, q], leaf])

    def neg_y(self, y: Any) -> W:
        """-y for the y of a point within TB, within YQ."""
        return self._fits(self.fp.lin([], [W(y, *TB)]), YQ, 'a negated y')

    def neg_point(self, pt: Any) -> Any:
        """(x, -y) for a point within TB: in Sym, pt is a projected pair of elements."""
        be = self.be
        if not is_sym(be):
            return [pt[0], self.neg_y(pt[1]).e]
        x, y = be.split(pt, wide(2))
        return be.pair(x, self.neg_y(y).e)


def _xor1(be: Any, a: Any, b: Any) -> Any:
    return be.jet('xor_1', be.pair(a, b), 1)


class VarMsm:
    """sum_i k_i P_i over the program's backend, with the hints of var_witness.  `prefix` names the
    witness nodes of the hints: <prefix>t<g>_<k> for the tables (one for each pair of entries E + Q,
    E - Q), <prefix>s<j>d for step j's doubling
    and <prefix>s<j>a<g> for its addition of group g.  bits: digits per column (128; tests use fewer)."""

    def __init__(self, fp: Fp, prefix: str = 'wv', bits: int = HALF_BITS) -> None:
        self.fp, self.be, self.g1 = fp, fp.be, G1(fp)
        self.prefix, self.bits = prefix, bits
        be = self.be
        JET_COST.setdefault('xor_1', 67)
        JET_COST.setdefault('is_zero_64', 80)
        if is_sym(be):
            self.SEL, self.SIGN = self._sel_fn(), self._sign_fn()

    # Sym: the case trees that select a table entry and give it its sign
    def _sel_fn(self) -> E:
        """SEL8: (s2, (s3, (s4, table))) -> the entry at s2 s3 s4 (s2 the top bit)."""
        be = self.be
        if 'SEL8' in be.fns:
            return be.fns['SEL8']
        paths = balanced_paths(8)

        def tree(depth, prefix):
            if depth == 3:
                return be.proj(paths[prefix][:-1] + 'H', 1024)  # in (table)
            l, r = tree(depth + 1, prefix << 1), tree(depth + 1, (prefix << 1) | 1)
            return be.case(be.drop(l), be.drop(r))

        be.fns['SEL8'] = be.define('SEL8', tree(0, 0))
        return be.fns['SEL8']

    def _sign_fn(self) -> E:
        """SIGN: (c, entry) -> the entry if c = 1 (digit +1), its negation (x, -y) if c = 0."""
        be = self.be
        if 'SIGN' in be.fns:
            return be.fns['SIGN']
        be._push_env(1 + 1024)
        try:
            x, y = be.proj('IOH', 512), be.proj('IIH', 512)
            minus = be.pair(x, self.g1.neg_y(y).e)
            plus = be.proj('IH', 1024)
        finally:
            be._pop_env()
        be.fns['SIGN'] = be.define('SIGN', be.case(minus, plus))
        return be.fns['SIGN']

    def select(self, table: Any, cs: Sequence[Any]) -> Any:
        """The signed entry for the bits c_1 .. c_4 of a step (Sym: E's of type 2)."""
        be = self.be
        if not is_sym(be):
            idx = (cs[0] ^ cs[1]) * 4 + (cs[0] ^ cs[2]) * 2 + (cs[0] ^ cs[3])
            e = table[idx]
            return e if cs[0] else self.g1.neg_point(e)
        s = [_xor1(be, cs[0], cs[k]) for k in (1, 2, 3)]
        entry = be.comp(be.pair(s[0], be.pair(s[1], be.pair(s[2], be.subtree(table)))), self.SEL)
        return be.comp(be.pair(cs[0], entry), self.SIGN)

    def _wit(self, name: str, n: int) -> Any:
        """A hint: a witness node of n elements."""
        return self.be.witness(name, Tbalanced(['2^512'] * n), 512 * n)

    def col_checks(self, cols: Sequence[Any]) -> list[Any]:
        """Each column word is below 2^bits."""
        be = self.be
        if not is_sym(be):
            for c in cols:
                ensure(c >> self.bits == 0, 'column word too large')
            return []
        out = []
        for c in cols:
            if self.bits == 128:  # the top half is 0
                for pth in ('OO', 'OI'):
                    out.append(be.verify(be.jet('is_zero_64', be.sub(c, pth, 64), 1)))
            else:
                ensure(self.bits % 8 == 0 and self.bits < 128, 'bits')
                for i in range(self.bits, 256):
                    out.append(be.verify(be.not1(be.bit(c, i))))
        return out

    def program(self, points: Sequence[Any], cols: Sequence[Any], wit: dict[str, Any] | None = None) -> Any:
        """The sum plus var_offset(bits), from the points (pairs of projected elements within TB, Sym;
        [x, y] numeric elements, Num) and the column words (projections; ints).  With 128 bits each point
        gives the columns P, phi(P); with fewer (tests), one column each.  wit: var_witness's hints (Num
        only).  Returns (point, checks): an E of the pair (x, y) and a list of unit E's (Sym), or the
        [x, y] elements and [] (Num)."""
        fp, be = self.fp, self.be
        glv = self.bits == HALF_BITS
        ensure(len(cols) == len(points) * (2 if glv else 1) and len(cols) % 4 == 0, 'columns in groups of 4')
        checks = self.col_checks(cols)
        qs = []
        for pt in points:
            qs.append(list(pt))
            if glv:
                bx = self.g1._fits(fp.mul_const(W(pt[0], *TB), GLV_BETA), TB, 'beta x')
                qs.append([bx.e, pt[1]])
        if not is_sym(be):
            return self._num(qs, cols, wit or {}), []
        return be.scope(
            [qs, list(cols)],
            lambda a: self._tables(1, [[be.subtree(a[0][4 * g])] for g in range(len(cols) // 4)], a[0], a[1]),
        ), checks

    def _tables(self, k: int, cur: list[list[E]], qs: list[Any], cw: list[E]) -> E:
        """Level k of the groups' tables (k = 1, 2, 3): every entry plus and minus column k of its group.
        Each level is bound (let) before the next reads it twice; after the last, the loop runs in an
        environment of the tables and the column words alone."""
        be, g1 = self.be, self.g1
        if k == 4:
            return be.scope([cur, cw], self._loop)
        nxt = []
        for g, entries in enumerate(cur):
            q = be.subtree(qs[4 * g + k])
            lst: list[E] = []
            for e in entries:  # the pair e + q, e - q: one hint
                j = len(lst) + 2 ** (k - 1) - 1
                lst.append(g1.add2(e, q, self._wit(f'{self.prefix}t{g}_{j}', 1)))
            nxt.append(lst)

        def body(accs, lift):
            qs2 = [[lift(w) for w in pt] for pt in qs]
            halves = lambda e: [be.sub(e, 'O', 1024), be.sub(e, 'I', 1024)]
            return self._tables(k + 1, [[x for e in g for x in halves(e)] for g in accs], qs2, [lift(w) for w in cw])

        return be.let(nxt, body)

    def _step_bits(self, cw: Sequence[E], g: int, j: int) -> list[E]:
        return [self.be.bit(cw[4 * g + k], j) for k in range(4)]

    def _loop(self, run: Any) -> E:
        """The steps, from the top digit down, in the environment of the tables and the column words: each
        step's T is an argument of the next step's function, so the environment is never copied.  A step
        doubles T and adds each group's signed entry (G1.step)."""
        be, g1 = self.be, self.g1
        tables, cw = run
        n_groups = len(tables)
        top = self.bits - 1
        t = be.words_const(mont_words(START))
        for g in range(n_groups):
            t = g1.add(t, self.select(tables[g], self._step_bits(cw, g, top)), self._wit(f'{self.prefix}s{top}a{g}', 1))
        for j in range(top - 1, -1, -1):
            qs = [self.select(tables[g], self._step_bits(cw, g, j)) for g in range(n_groups)]
            t = g1.step(t, qs, self._wit(f'{self.prefix}s{j}', 2 * n_groups))
        return t

    def _num(self, qs: list[list[Any]], cols: Sequence[int], wit: dict[str, Any]) -> list[Any]:
        """The same on numbers, with the hints of var_witness."""
        g1 = self.g1
        n_groups = len(cols) // 4
        tables = []
        for g in range(n_groups):
            level, j = [qs[4 * g]], 0
            for k in (1, 2, 3):
                nxt = []
                for e in level:
                    nxt += g1.add2(e, qs[4 * g + k], mont(wit['tables'][g][j])[0])
                    j += 1
                level = nxt
            tables.append(level)
        t: list[Any] = mont(START)
        for si, j in enumerate(range(self.bits - 1, -1, -1)):
            hs = wit['steps'][si]
            qs = [self.select(tables[g], [(cols[4 * g + k] >> j) & 1 for k in range(4)]) for g in range(n_groups)]
            if si:
                t = g1.step(t, qs, mont(hs[0]))
            else:
                for q, h in zip(qs, hs):
                    t = g1.add(t, q, mont(h)[0])
        return t


def var_nodes(w: dict[str, Any], prefix: str = 'wv') -> dict[str, Any]:
    """The witness nodes of var_witness's hints, as VarMsm reads them (harness value specs):
    <prefix>t<g>_<k> for the tables, <prefix>s<top>a<g> for the first step's additions and <prefix>s<j>
    for each later step's hints."""
    from ..core.dsl import wbalanced, wv

    hint = lambda h: wv(512, hint_spec(h)[0])
    nodes = {}
    for g, hs in enumerate(w['tables']):
        for j, h in enumerate(hs):
            nodes[f'{prefix}t{g}_{j}'] = hint(h)
    bits = len(w['steps'])
    for si, hs in enumerate(w['steps']):
        j = bits - 1 - si
        if si == 0:
            for g, h in enumerate(hs):
                nodes[f'{prefix}s{j}a{g}'] = hint(h)
        else:
            nodes[f'{prefix}s{j}'] = wbalanced([wv(512, x) for x in hint_spec(hs[0])])
    return nodes


class FixedMsm:
    """v G - extra for the canonical word v (a projection, checked below r by the caller), a constant
    point G and an optional constant point extra (the variable-base part's offset), with the hints of
    fixed_witness: witness nodes <prefix><j> for window j."""

    def __init__(self, fp: Fp, g: G1Point = B.G1_GEN, prefix: str = 'wf', extra: G1Point | None = None) -> None:
        self.fp, self.be, self.g1 = fp, fp.be, G1(fp)
        self.cv = Curve(fp)  # type: ignore[arg-type]
        self.prefix = prefix
        start, tabs = fixed(g, extra)
        self.start = start
        self.tables = [[[mont_words(e)] for e in tab] for tab in tabs]  # leaves: one group of 4 words

    def program(self, v: Any, hints: Sequence[Sequence[int]] | None = None) -> Any:
        """The product as a pair of elements (Sym: an E; Num: elements).  hints: fixed_witness's (Num)."""
        be, g1 = self.be, self.g1
        num = not is_sym(be)
        t: Any = mont(self.start) if num else be.words_const(mont_words(self.start))
        for j, ((lo, w), tab) in enumerate(zip(FIXED_WINDOWS, self.tables)):
            entry = self.cv.select_const(Val(v, WORD_MAX), lo, w, tab)
            if num:
                ws = entry[0]
                entry = [(ws[0], ws[1]), (ws[2], ws[3])]
            leaf = mont(hints[j])[0] if num and hints is not None else be.witness(f'{self.prefix}{j}', '2^512', 512)
            t = g1.add(t, entry, leaf)
        return t
