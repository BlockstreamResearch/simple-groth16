"""BLS12-381 base field arithmetic from the secp256k1 jets: elements of two words.

The prime q has 381 bits, so an element does not fit the single word of groth/core/fp.py.  An element x is
the integer X = x R mod q in Montgomery form with radix R = rho^2, rho = p_s the secp256k1 field prime,
written in base rho:

    X = X0 + X1 rho           the value (X0, X1) of type 2^256 * 2^256, X0 the first word

X is not reduced: the generator carries inclusive bounds b0 >= X0 and b1 >= X1.  As in the one-word
arithmetic, an integer below rho n (n = n_s, the group order) is held exactly as its residues modulo rho
and n, computed by the two jet families (the CRT form).  A product X Y is the polynomial product in rho,

    X Y = c0 + rho c1 + rho^2 c2,     c0 = X0 Y0,  c1 = X0 Y1 + X1 Y0,  c2 = X1 Y1

and a sum of products adds the columns c0, c1, c2 of its terms, each in CRT form.  X0 Y0 alone is about
rho n, so a sum of them would leave the CRT range: Y0 is cut in two halves of 128 bits, Y0 = YL + 2^128 YH,
and the column 0 is kept as two sums, c0 = sum X0 YL and h = sum X0 YH with c0 + 2^128 h in its place.
A term is five products of words.

The reduction divides by rho twice, a Montgomery step per column (q = q0 + q1 rho):

    h = hL + rho hH                            hL = h mod rho, hH = (h - hL) / rho: exact in the scalar jets
    m  = (c0 + 2^128 hL) C1 mod rho            C1 = -q^-1 mod rho
    T  = (c0 + 2^128 hL + m q0) / rho          exact, below n
    U1 = c1 + 2^128 hH + m q1 + T
    m2 = U1 C1 mod rho
    T2 = (U1 + m2 q0) / rho                    exact, below n
    Z  = c2 + m2 q1 + T2                       = (X Y + (m + m2 rho) q) / rho^2
    Z0 = Z mod rho,  Z1 = (Z - Z0) / rho

Z = X Y R^-1 (mod q), and Z < q + (the sum's bound) / rho^2: with operands near q, the second word is
about q1, 125 bits.  Every bound that makes a division exact is checked when the program is generated.

Small first words.  A product X0 Y0 of two full words does not fit the CRT range, and the split of Y0
costs a product and a third of the reduction.  So a reduction ends with a fold: with t the top four bits
of Z0, t 2^252 is replaced by a pair (A_t, B_t) with A_t + B_t rho = t 2^252 (mod q), short vectors of a
lattice of determinant q found when the program is generated (Field.fold),

    Z0' = (Z0 mod 2^252) + A_t,    Z1' = Z1 + B_t

a selection from 16 constants and two additions.  First words then stay below 2^253 and second words
below 2^137; a product of two such values needs no split (a sum falls back to it, term by term, when its
operands are witness words or constants), and a sum of a few of them is one addition per word, with a
multiple of q whose words exceed the subtracted ones for a difference.  A folded value is not the least
representative: a zero check takes a value reduced with fold=False.

A term may be subtracted: the negative products of a column are summed and negated, and a constant that
is a multiple of q in total keeps every column non-negative.  Values may be added to a sum after its
reduction (`plus`, `minus`), which saves their products; `lin` is a sum of values with no product at all.
"""

from __future__ import annotations

from collections.abc import Callable, Sequence
from typing import Any

from ..core.dsl import CheckFailed, balanced_paths, ensure, pairwise_sum
from ..core.fp import C3, N_SECP, P_SECP, Val
from ..core.sym import Backend, E, Term, is_sym
from . import ref

RHO = P_SECP
RHO_N = P_SECP % N_SECP  # rho mod n
WORD_MAX = 2**256 - 1
K128 = 1 << 128
CRT_RANGE = RHO * N_SECP  # exclusive bound of an integer held in CRT form
FOLD_BITS = 4  # the top bits of a first word that a fold replaces
FOLD_N = 1 << FOLD_BITS
FOLD_UNIT = 1 << (256 - FOLD_BITS)


def words(n: int) -> list[E]:
    """Shape of n 256-bit words."""
    return [E('', 256, 0) for _ in range(n)]


def wide(n: int) -> list[E]:
    """Shape of n elements (512 bits each)."""
    return [E('', 512, 0) for _ in range(n)]


class Field:
    """The constants of the arithmetic modulo an odd prime q of two words."""

    def __init__(self, q: int) -> None:
        ensure(q % 2 == 1 and RHO < q < RHO * RHO, 'an odd prime of two words')
        self.P = q
        self.Q0, self.Q1 = q % RHO, q // RHO
        self.C1 = (-pow(q, -1, RHO)) % RHO
        self.R = RHO * RHO
        self.R_MOD_P = self.R % q
        self.R_INV = pow(self.R, -1, q)
        self.fold = self._fold_table()
        self.FOLD0 = FOLD_UNIT - 1 + max(a for a, _ in self.fold)  # bound of a folded first word
        self.FOLD1 = max(b for _, b in self.fold)  # what a fold adds to the second word

    def _fold_table(self) -> list[tuple[int, int]]:
        """(A_t, B_t) for t = 0 .. 15: A_t + B_t rho = t 2^252 (mod q), A_t below 2^250 and B_t as small as
        the lattice {(A, B): A + B rho = 0 mod q} allows.  The basis is reduced (Gauss) with B weighted by
        2^s, the target (t 2^252, 0) rounded to it, and the s with the smallest B kept."""
        q = self.P

        def reduced(s: int) -> tuple[tuple[int, int], tuple[int, int]]:
            u, v = (q, 0), (-RHO, 1)
            n = lambda w: w[0] ** 2 + (w[1] << s) ** 2
            while True:
                if n(u) < n(v):
                    u, v = v, u
                m = (2 * (u[0] * v[0] + ((u[1] * v[1]) << (2 * s))) + n(v)) // (2 * n(v))
                if m == 0:
                    return v, u
                u = (u[0] - m * v[0], u[1] - m * v[1])

        best: list[tuple[int, int]] | None = None
        for s in range(100, 140):
            b1, b2 = reduced(s)
            det = b1[0] * b2[1] - b1[1] * b2[0]
            table = [(0, 0)]
            for t in range(1, FOLD_N):
                c = t * FOLD_UNIT
                x, y = (c * b2[1] + det // 2) // det, (-c * b1[1] + det // 2) // det
                cands = []
                for i in range(-3, 4):
                    for j in range(-3, 4):
                        A = c - ((x + i) * b1[0] + (y + j) * b2[0])
                        B = -((x + i) * b1[1] + (y + j) * b2[1])
                        if 0 <= A < 1 << 250 and B >= 0:
                            cands.append((B, A))
                if not cands:
                    break
                B, A = min(cands)
                table.append((A, B))
            else:
                if best is None or max(b for _, b in table) < max(b for _, b in best):
                    best = table
        if best is None:
            raise CheckFailed('no fold table')
        ensure(all((a + b * RHO - t * FOLD_UNIT) % q == 0 for t, (a, b) in enumerate(best)), 'the fold table')
        return best

    def to_mont(self, x: int) -> int:
        return x * self.R % self.P

    def from_mont(self, X: int) -> int:
        return X * self.R_INV % self.P

    def fold_words(self, X: int) -> tuple[int, int]:
        """The folded words of the integer X < rho 2^128: (X0 mod 2^252 + A_t, X1 + B_t), the same residue
        mod q with a first word below 2^253.  The form of a prover's hint and of a program's constant."""
        x0, x1 = X % RHO, X // RHO
        a, b = self.fold[x0 >> (256 - FOLD_BITS)]
        return x0 % FOLD_UNIT + a, x1 + b

    def mult_at_least(self, hi: int) -> int:
        """The smallest multiple of q that is >= hi."""
        return ((hi + self.P - 1) // self.P) * self.P


FQ = Field(ref.P)
P = FQ.P
to_mont, from_mont = FQ.to_mont, FQ.from_mont


def split(X: int) -> tuple[int, int]:
    """(X0, X1) of an integer below rho 2^256."""
    return X % RHO, X // RHO


def join(e: Sequence[int]) -> int:
    """The integer of a numeric value (X0, X1)."""
    return e[0] + e[1] * RHO


class W(Val):
    """An element: backend value `e` (an E of 512 bits, or a pair of ints), the inclusive bounds b0, b1 of
    its two words, and for a constant its words `k`.  `hi` bounds the integer."""

    __slots__ = ('b0', 'b1', 'k', 'canon')

    def __init__(self, e: Term, b0: int, b1: int, k: tuple[int, int] | None = None, canon: bool = False) -> None:
        ensure(0 <= b0 <= WORD_MAX and 0 <= b1 <= WORD_MAX, 'a word bound')
        self.e, self.b0, self.b1, self.k = e, b0, b1, k
        self.canon = canon  # the output of a reduction without a fold: X0 = X mod rho
        self.hi = b0 + b1 * RHO

    def __repr__(self) -> str:
        return f'W({self.e!r}, hi={self.hi / P:.3f} q)'


def bound_of(hi: int) -> tuple[int, int]:
    """(b0, b1) of a value whose first word is below rho and whose integer is at most hi."""
    return min(hi, RHO - 1), hi // RHO


class Fp:
    """Field operations over a backend (sym.Sym or sym.Num) modulo q."""

    def __init__(self, be: Backend, field: Field = FQ) -> None:
        self.be = be
        self.F = field
        self.P = field.P
        self.sym = is_sym(be)
        self._cv: Any = None

    # constants and inputs
    def konst(self, X: int) -> W:
        """The constant with the integer X (not converted)."""
        x0, x1 = split(X)
        e = self.be.const(512, (x0 << 256) | x1) if self.sym else (x0, x1)
        return W(e, x0, x1, (x0, x1))

    def const(self, x: int) -> W:
        """The field constant x, in Montgomery form."""
        return self.konst(self.F.to_mont(x % self.P))

    def raw(self, e: Term, b0: int = WORD_MAX, b1: int = WORD_MAX) -> W:
        return W(e, b0, b1)

    def below(self, e: Term, hi: int) -> W:
        """A value with a first word below rho and an integer of at most hi."""
        return W(e, *bound_of(hi))

    def from_word(self, w: Val) -> W:
        """The integer of one word as an element's value (X1 = 0)."""
        be = self.be
        return W(be.pair(w.e, be.word(0)), min(w.hi, WORD_MAX), 0)

    # the words of an operand
    def _part(self, v: W, part: str) -> Term:
        """A word of v: 'lo', 'hi', and the halves 'L', 'H' of lo as words."""
        be = self.be
        if not self.sym or v.k is not None:
            x0, x1 = v.e if v.k is None else v.k
            return be.word({'lo': x0, 'hi': x1, 'L': x0 % K128, 'H': x0 >> 128}[part])
        ensure(v.e.path is not None, 'an operand must be a projection or a constant')
        if part == 'hi':
            return be.sub(v.e, 'I', 256)
        lo = be.sub(v.e, 'O', 256)
        if part == 'lo':
            return lo
        return be.pair(be.const(128, 0), be.sub(lo, 'I' if part == 'L' else 'O', 128))

    @staticmethod
    def _bound(v: W, part: str) -> int:
        return {'lo': v.b0, 'hi': v.b1, 'L': min(v.b0, K128 - 1), 'H': v.b0 >> 128}[part]

    def _ready(self, vals: Sequence[W], fn: Callable[[Callable[[W], W]], W]) -> W:
        """fn(sub) with every operand readable more than once: computed ones are evaluated once into a
        scope, and sub maps an operand to its accessor there."""
        if not self.sym or all(v.k is not None or v.e.path is not None for v in vals):
            return fn(lambda v: v)
        uniq: dict[int, W] = {}
        for v in vals:
            if v.k is None:
                uniq.setdefault(id(v), v)
        lst = list(uniq.values())
        res: list[W] = []

        def body(new):
            m = {id(o): n for o, n in zip(lst, new)}
            res.append(fn(lambda v: m.get(id(v), v)))
            return res[0].e

        e = self.scope(lst, body)
        return W(e, res[0].b0, res[0].b1, canon=res[0].canon)

    # sums of products
    def dot(self, pairs: Sequence[tuple], plus: Sequence[W] = (), minus: Sequence[W] = (), fold: bool = True) -> W:
        """sum of s a b R^-1 over the terms (a, b) or (a, b, s) with a sign s = +-1, plus the values of
        `plus`, minus those of `minus`: one reduction.  fold=False: the least representation (X0 = X mod
        rho), for a zero check."""
        terms = [(t[0], t[1], t[2] if len(t) > 2 else 1) for t in pairs]
        ensure(terms, 'a dot product has a term (lin is the sum without)')
        ops = [v for a, b, _ in terms for v in (a, b)] + list(plus) + list(minus)
        return self._ready(
            ops,
            lambda s: self._dot(
                [(s(a), s(b), sg) for a, b, sg in terms], [s(v) for v in plus], [s(v) for v in minus], fold
            ),
        )

    def _plan(self, terms: Sequence[tuple[W, W, int]], cut: set[int], nz: int, bz: int) -> Any:
        """The products of words of the terms, by column (0 = c0, 1 = h, 2 = c1, 3 = c2), with the first
        word of the second operand cut in halves for the terms of `cut`; the columns' offsets and bounds;
        the bound of the reduced value, or None if a bound of the reduction fails."""
        F = self.F
        prods: list[tuple[int, int, W, str, W, str]] = []
        for i, (x, y, s) in enumerate(terms):
            if i in cut:
                if x.k is not None and y.k is None:
                    x, y = y, x  # the halves of a constant are free
                c0: tuple[tuple[int, str, str], ...] = ((0, 'lo', 'L'), (1, 'lo', 'H'))
            else:
                c0 = ((0, 'lo', 'lo'),)
            for col, px, py in (*c0, (2, 'lo', 'hi'), (2, 'hi', 'lo'), (3, 'hi', 'hi')):
                if self._bound(x, px) * self._bound(y, py):
                    prods.append((col, s, x, px, y, py))
        bd = lambda col, sg: sum(
            self._bound(x, px) * self._bound(y, py) for c, s, x, px, y, py in prods if c == col and s == sg
        )
        pos, neg = [bd(col, 1) for col in range(4)], [bd(col, -1) for col in range(4)]
        # the constants that keep the columns non-negative: a multiple of q in total
        off = list(neg)
        off[0] += -(neg[0] + K128 * neg[1] + RHO * neg[2] + RHO * RHO * (neg[3] + nz)) % F.P
        B = [p + o for p, o in zip(pos, off)]
        # the bounds of the reduction
        v0 = B[0] + K128 * min(B[1], RHO - 1)
        t_max = (v0 + (RHO - 1) * F.Q0) // RHO
        u1 = B[2] + K128 * (B[1] // RHO) + (RHO - 1) * F.Q1 + t_max
        t2_max = (u1 + (RHO - 1) * F.Q0) // RHO
        z_max = B[3] + (RHO - 1) * F.Q1 + t2_max + bz
        ok = all(b < CRT_RANGE for b in B) and t_max < N_SECP and u1 < CRT_RANGE and t2_max < N_SECP
        return prods, off, B, (z_max if ok and z_max < CRT_RANGE else None)

    def _dot(self, terms: Sequence[tuple[W, W, int]], plus: Sequence[W], minus: Sequence[W], fold: bool = True) -> W:
        be, F = self.be, self.F
        nz = sum(v.hi for v in minus)
        bz = sum(v.hi for v in plus) + nz
        # cut the first words of as few terms as the bounds need, the largest products first
        order = sorted(range(len(terms)), key=lambda i: -terms[i][0].b0 * terms[i][1].b0)
        for n_cut in range(len(terms) + 1):
            prods, off, B, z_max = self._plan(terms, set(order[:n_cut]), nz, bz)
            if z_max is not None:
                break
        ensure(z_max is not None, 'a sum of products exceeds the bounds of the reduction')
        has_h, has_z = B[1] > 0, bool(plus or minus)

        # the columns in CRT form
        if self.sym:
            tree = be.pack([be.pair(self._part(x, px), self._part(y, py)) for _, _, x, px, y, py in prods])
            paths = [p[:-1] for p in balanced_paths(len(prods))]
            be._push_env(tree.w)
            try:
                lanes = []
                for col in range(4):
                    for mul, add, ng, mod in (
                        ('fe_multiply', be.fe_add, be.fe_neg, RHO),
                        ('scalar_multiply', be.sc_add, be.sc_neg, N_SECP),
                    ):
                        ps = [be.jet_at(mul, p, 256) for p, pr in zip(paths, prods) if pr[0] == col and pr[1] > 0]
                        ns = [be.jet_at(mul, p, 256) for p, pr in zip(paths, prods) if pr[0] == col and pr[1] < 0]
                        e = pairwise_sum(ps, add) if ps else None
                        if ns:
                            n = add(ng(pairwise_sum(ns, add)), be.word(off[col] % mod))
                            e = n if e is None else add(e, n)
                        elif off[col]:
                            k = be.word(off[col] % mod)
                            e = k if e is None else add(e, k)
                        lanes.append(be.word(0) if e is None else e)
                groups = [lanes[0:2] + (lanes[2:4] if has_h else []), lanes[4:6], lanes[6:8]]
                packed = be.pack(groups)
            finally:
                be._pop_env()
            cols: Any = be.comp(tree, packed)
        else:
            tot = [0, 0, 0, 0]
            for col, s, x, px, y, py in prods:
                tot[col] += s * self._part(x, px) * self._part(y, py)
            tot = [t + o for t, o in zip(tot, off)]
            ensure(all(0 <= t <= b for t, b in zip(tot, B)), 'a column out of its bound')
            lanes = [r for t in tot for r in (t % RHO, t % N_SECP)]
            cols = [lanes[0:2] + (lanes[2:4] if has_h else []), lanes[4:6], lanes[6:8]]
        shape: Any = [words(4 if has_h else 2), words(2), words(2)]
        if has_z:
            cols = be.pack([cols, list(self._zlanes(plus, minus, nz))])
            shape = [shape, words(2)]
        out = self._finish(self._reduce(cols, shape, has_h, has_z), z_max, fold)
        if not self.sym:
            want = sum(s * join(x.e) * join(y.e) for x, y, s in terms) * F.R_INV
            want += sum(join(v.e) for v in plus) - sum(join(v.e) for v in minus)
            ensure((join(out.e) - want) % F.P == 0, 'the reduction is wrong')
        return out

    def _zlanes(self, plus: Sequence[W], minus: Sequence[W], off: int) -> tuple[Term, Term]:
        """The integer sum(plus) - sum(minus) + off in CRT form."""
        be = self.be

        def lane(add, ng, mod, part, const):
            ps = [self._part(v, part) for v in plus if self._bound(v, part)]
            ns = [self._part(v, part) for v in minus if self._bound(v, part)]
            e = pairwise_sum(ps, add) if ps else None
            if ns:
                n = ng(pairwise_sum(ns, add))
                e = n if e is None else add(e, n)
            if const:
                e = be.word(const % mod) if e is None else add(e, be.word(const % mod))
            return e

        zp = lane(be.fe_add, be.fe_neg, RHO, 'lo', off)
        zn = lane(be.sc_add, be.sc_neg, N_SECP, 'lo', off)
        hn = lane(be.sc_add, be.sc_neg, N_SECP, 'hi', 0)
        if hn is not None:
            hn = be.sc_mul(hn, be.word(RHO_N))
            zn = hn if zn is None else be.sc_add(zn, hn)
        return (be.word(0) if zp is None else zp), (be.word(0) if zn is None else zn)

    def _reduce(self, cols: Term, shape: Any, has_h: bool, has_z: bool) -> Term:
        """The two Montgomery steps on the columns ((c0, h), c1, c2) in CRT form, and the value added at
        the end: the element (Z0, Z1)."""
        be, F = self.be, self.F
        k = be.word
        sub = be.subtree if self.sym else (lambda v: v)

        # the first two columns give (m2, v1n) in an environment of their own, so that column 2 and the
        # value added at the end are copied once, next to them
        def stage_b(b):
            new, g1 = b
            m, v0n = new[0], new[1]
            c1p, c1n = g1
            t = be.sc_mul(be.sc_add(v0n, be.sc_mul(m, k(F.Q0))), k(C3))
            w1p = be.fe_add(c1p, be.fe_mul(m, k(F.Q1)))
            w1n = be.sc_add(c1n, be.sc_mul(m, k(F.Q1)))
            if has_h:
                w1p = be.fe_add(w1p, be.fe_mul(new[2], k(K128)))
                w1n = be.sc_add(w1n, be.sc_mul(new[2], k(K128)))
            return be.pack([t, w1p, w1n])

        def stage_c(c):
            t, w1p, w1n = c
            return be.pack([be.fe_mul(be.fe_add(w1p, t), k(F.C1)), be.sc_add(w1n, t)])

        def stage_a(a):
            (g0, g1, g2), z = a if has_z else (a, None)
            if has_h:
                c0p, c0n, hp, hn = g0
                m = be.fe_mul(be.fe_add(c0p, be.fe_mul(hp, k(K128))), k(F.C1))
                v0n = be.sc_add(c0n, be.sc_mul(hp, k(K128)))
                hh = be.sc_mul(be.sc_add(hn, be.sc_neg(hp)), k(C3))
                new = [m, v0n, hh]
            else:
                c0p, c0n = g0
                new = [be.fe_mul(c0p, k(F.C1)), c0n]
            v = be.with_env(be.pack([new, sub(g1)]), [words(3 if has_h else 2), words(2)], stage_b)
            v = be.with_env(v, words(3), stage_c)
            return be.pack([v, be.pack([sub(g2), sub(z)]) if has_z else sub(g2)])

        tail_shape: Any = [words(2), words(2)] if has_z else words(2)

        def stage_d(d):
            (m2, v1n), tail = d
            z: Any
            (c2p, c2n), z = tail if has_z else (tail, None)
            t2 = be.sc_mul(be.sc_add(v1n, be.sc_mul(m2, k(F.Q0))), k(C3))
            w2p = be.fe_add(c2p, be.fe_mul(m2, k(F.Q1)))
            w2n = be.sc_add(c2n, be.sc_mul(m2, k(F.Q1)))
            if has_z:
                w2p, w2n = be.fe_add(w2p, z[0]), be.sc_add(w2n, z[1])
            return be.pack([t2, w2p, w2n])

        def stage_e(e):
            t2, w2p, w2n = e
            return be.pack([be.fe_add(w2p, t2), be.sc_add(w2n, t2)])

        v = be.with_env(cols, shape, stage_a)
        v = be.with_env(v, [words(2), tail_shape], stage_d)
        return be.with_env(v, words(3), stage_e)

    def _finish(self, lanes: Term, z_max: int, fold: bool) -> W:
        """An integer of at most z_max in CRT form (zp, zn) as an element: (Z0, Z1), folded or not."""
        be, F = self.be, self.F
        z1 = lambda zp, zn: be.sc_mul(be.sc_add(zn, be.sc_neg(zp)), be.word(C3))
        if not fold:
            e = be.with_env(lanes, words(2), lambda z: be.pair(z[0], z1(*z)) if self.sym else (z[0], z1(*z)))
            if not self.sym:
                ensure(e[0] < RHO and join(e) <= z_max, 'a reduced value out of its bound')
            return W(e, *bound_of(z_max), canon=True)
        b1 = z_max // RHO + F.FOLD1
        ensure(b1 < N_SECP, 'a folded second word exceeds n_s')
        # the constants added to the words: A_t - t 2^252 mod rho (the sum cannot wrap) and B_t
        table = [[[(a - t * FOLD_UNIT) % RHO, b]] for t, (a, b) in enumerate(F.fold)]
        if self.sym:
            if self._cv is None:
                from ..core.curve import Curve

                self._cv = Curve(self)  # type: ignore[arg-type]
            sel = lambda zp: self._cv.select_const(Val(zp, WORD_MAX), 256 - FOLD_BITS, FOLD_BITS, table)
            # ((A', B), (Z0, Z1)), then (Z0, A') and (Z1, B) side by side, added in place
            v = be.with_env(lanes, words(2), lambda z: be.pair(sel(z[0]), be.pair(z[0], z1(*z))))
            v = be.with_env(v, [words(2), words(2)], lambda a: be.pack([[a[1][0], a[0][0]], [a[1][1], a[0][1]]]))
            e = be.comp(v, be.pair(be.jet_at('fe_add', 'O', 256), be.jet_at('scalar_add', 'I', 256)))
        else:
            zp, zn = lanes
            ((ka, kb),) = table[zp >> (256 - FOLD_BITS)]
            e = (be.fe_add(zp, ka), be.sc_add(z1(zp, zn), kb))
            ensure(e[0] <= F.FOLD0 and e[1] <= b1 and join(e) <= z_max + F.FOLD0 + F.FOLD1 * RHO, 'a fold')
        return W(e, F.FOLD0, b1)

    def lin(self, plus: Sequence[W], minus: Sequence[W] = (), canon: bool = False) -> W:
        """sum(plus) - sum(minus) (plus a multiple of q): no product.  canon: the least representation, for
        a zero check."""
        return self._ready(
            list(plus) + list(minus), lambda s: self._lin([s(v) for v in plus], [s(v) for v in minus], canon)
        )

    def _offset(self, m0: int, m1: int, room: int) -> tuple[int, int] | None:
        """Words (K0, K1) of a multiple of q with K0 >= m0 and K1 >= m1 and K0 below `room`: the first
        multiple whose K0 is below 2 m0 (about one in rho / m0), so that neither word grows much."""
        j0 = (m1 * RHO + m0 + self.P - 1) // self.P
        for limit in (min(room, max(2 * m0, 1 << 250)), room):
            for j in range(j0, j0 + 512):
                k0, k1 = split(j * self.P)
                if m0 <= k0 < limit and k1 >= m1:
                    return k0, k1
        return None

    def _lin(self, plus: Sequence[W], minus: Sequence[W], canon: bool = False) -> W:
        be = self.be
        # the value the sum must have (Num only: Sym has no values)
        want = 0 if self.sym else sum(join(v.e) for v in plus) - sum(join(v.e) for v in minus)
        # word by word, when no sum of first words can reach rho
        s0, s1 = sum(v.b0 for v in plus), sum(v.b1 for v in plus)
        m0, m1 = sum(v.b0 for v in minus), sum(v.b1 for v in minus)
        k = (0, 0) if not minus else self._offset(m0, m1, RHO - s0)
        if not canon and k is not None and s0 + k[0] < RHO and s1 + k[1] < N_SECP:

            def word(part, add, ng, const):
                ps = [self._part(v, part) for v in plus if self._bound(v, part)]
                ns = [self._part(v, part) for v in minus if self._bound(v, part)]
                e = pairwise_sum(ps, add) if ps else None
                if ns:
                    n = ng(pairwise_sum(ns, add))
                    e = n if e is None else add(e, n)
                if const:
                    e = be.word(const) if e is None else add(e, be.word(const))
                return be.word(0) if e is None else e

            lo, hi = word('lo', be.fe_add, be.fe_neg, k[0]), word('hi', be.sc_add, be.sc_neg, k[1])
            e = be.pair(lo, hi) if self.sym else (lo, hi)
            if not self.sym:
                ensure(e[0] <= s0 + k[0] and e[1] <= s1 + k[1] and (join(e) - want) % self.P == 0, 'the sum is wrong')
            return W(e, s0 + k[0], s1 + k[1])
        off = self.F.mult_at_least(sum(v.hi for v in minus))
        z_max = sum(v.hi for v in plus) + off
        ensure(z_max < CRT_RANGE, 'a sum exceeds the CRT range')
        out = self._finish(be.pack(list(self._zlanes(plus, minus, off))), z_max, not canon)
        if not self.sym:
            ensure((join(out.e) - want) % self.P == 0, 'the sum is wrong')
        return out

    # field operations
    def reduce_dot(self, pairs: Sequence[tuple]) -> W:
        return self.dot(pairs)

    def mul(self, a: W, b: W) -> W:
        return self.dot([(a, b)])

    def sqr(self, a: W) -> W:
        return self.dot([(a, a)])

    def add(self, a: W, b: W) -> W:
        return self.lin([a, b])

    def sub(self, a: W, b: W) -> W:
        return self.lin([a], [b])

    def neg(self, a: W) -> W:
        return self.lin([], [a])

    def double(self, a: W) -> W:
        return self.lin([a, a])

    def mul_const(self, a: W, x: int) -> W:
        """a times the field constant x."""
        return self.dot([(a, self.const(x))])

    def lin_const(self, terms: Sequence[tuple[W, int]]) -> W:
        """Sum of k_i x_i for field constants k_i (any sign, taken mod q)."""
        return self.dot([(x, self.const(k)) for x, k in terms])

    def normalize(self, a: W) -> W:
        """a times 1: any two words become an element below q + (a little)."""
        return self.mul_const(a, 1)

    def to_mont(self, a: W) -> W:
        """A plain integer -> Montgomery form: a R^2 R^-1."""
        return self.dot([(a, self.konst(self.F.R_MOD_P * self.F.R_MOD_P % self.P))])

    def from_mont(self, a: W) -> W:
        """Montgomery form -> the integer of the field element, below q + (a little): a 1 R^-1."""
        return self.dot([(a, self.konst(1))])

    # environments: nested structures of W (512 bits) and of plain Val (one word, or a unit-typed check)
    @staticmethod
    def _to_be(v: Any) -> Any:
        if isinstance(v, Val):
            return v.e
        return [Fp._to_be(x) for x in v]

    @staticmethod
    def _from_be(v: Any, acc: Any) -> Any:
        if isinstance(v, W):
            return W(acc, v.b0, v.b1, canon=v.canon)
        if isinstance(v, Val):
            return Val(acc, v.hi)
        return [Fp._from_be(x, a) for x, a in zip(v, acc)]

    @staticmethod
    def _lift(v: Any, lift: Callable[[Term], Term]) -> Any:
        if isinstance(v, Val):
            return lift(v.e)
        return [Fp._lift(x, lift) for x in v]

    def let(self, vals: Any, body: Callable[[Any, Callable[[Any], Any]], Term]) -> Term:
        """Evaluate vals once and run body(new_vals, lift) with them in front of the environment."""

        def wrapped(accs, lift):
            return body(Fp._from_be(vals, accs), lambda v: Fp._from_be(v, Fp._lift(v, lift)))

        return self.be.let(Fp._to_be(vals), wrapped)

    def scope(self, vals: Any, body: Callable[[Any], Term]) -> Term:
        """Like let, but the body sees only the new values."""

        def wrapped(accs):
            return body(Fp._from_be(vals, accs))

        return self.be.scope(Fp._to_be(vals), wrapped)

    def pack(self, vals: Any) -> Term:
        return self.be.pack(Fp._to_be(vals))

    # checks
    def is_zero_flag(self, d: W) -> Term:
        """d = 0 (mod q) as a bit: d, with a first word below rho, is compared with every multiple of q up
        to its bound."""
        be = self.be
        ensure(d.canon and d.b0 < RHO, 'a zero check needs a value reduced without a fold')

        def body(v):
            flags = []
            for i in range(d.hi // self.P + 1):
                k0, k1 = split(i * self.P)
                flags.append(
                    be.and1(
                        be.eq256(self._part(v[0], 'lo'), be.word(k0)), be.eq256(self._part(v[0], 'hi'), be.word(k1))
                    )
                )
            acc = flags[0]
            for f in flags[1:]:
                acc = be.or1(acc, f)
            return acc

        return self.scope([d], body)

    def zero_check(self, d: W) -> Val:
        return Val(self.be.verify(self.is_zero_flag(d)), 0)

    def eq_check(self, a: W, b: W) -> Val:
        return self.zero_check(self.lin([a], [b], canon=True))

    def assert_eq_words(self, a: W, v: tuple[int, int]) -> Term:
        """Verify that the two words are exactly v (tests compare with the numeric model this way)."""
        be = self.be

        def body(x):
            return be.verify(
                be.and1(
                    be.eq256(self._part(x[0], 'lo'), be.word(v[0])), be.eq256(self._part(x[0], 'hi'), be.word(v[1]))
                )
            )

        return self.scope([a], body)
