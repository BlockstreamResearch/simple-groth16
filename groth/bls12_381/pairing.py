"""The BLS12-381 pairing check e(-A, B) e(C, delta) e(alpha, beta) e(L, gamma) = 1 as one polynomial identity.

The method is that of groth/core/pairing.py (BN254), which explains it in full; this module states what
differs.  F_p12 is F_p[w] / M(w), M = w^12 - 2 w^6 + 2 (poly.py).  The check is on u = E(D) = conj(D) / D
in the torus T2, where D is the Miller value times factors that the residue witness and the public
inputs bring.  Unlike the BN254 check, the program carries D alone, one value at z: the steps never need
conj(D), only the end does.  A committed value is D itself, twelve coefficients.  (Carrying u as a
fraction N / D with D(w) = N(-w) would let a committed value take six coefficients, but every step would
then compute twice as many products; on BLS12-381 the cost, not the size, sets the weight of a spend.)

The loop.  The parameter x is negative and the loop runs over |x| = 0xd201000000010000: 63 doublings and 5
additions of B, no Frobenius additions.  The pairing is the final exponentiation of the conjugate of the
Miller value, and it is 1 iff the final exponentiation of the Miller value is, so the program works with
the Miller value itself.

The lines.  The twist is of type M: the line through T with slope lambda, at P, is yP - lambda xP / w +
(lambda xT - yT) / w^3.  The program takes it times w^3,

    l = yP w^3 + (c4 + c3 xP w^2),      c3 = -lambda,  c4 = lambda xT - yT

whose odd part is the monomial yP w^3.  The two lines of a step bring a factor w^6 = xi, which lies in
F_p2 and has E(xi) = 1.

    doubling     D' = D^2 l_B l_C,                   2 lambda y - 3 x^2
    addition     D' = D (a_c + w) l_B l_C,           lambda (xB - x) - (yB - y)
    committed    D' - f,  then D = f                 (f: twelve coefficients from the witness)
    at the end   x - x(-psi(B)),   y - y(-psi(B)),   conj(P) - P for P = D (pi(a_c) + t) (a_tau + w)

The residue witness.  LAMBDA = p - x = p + |x| is a multiple of r, and prime to (p^6 + 1) / r, so the
product f of all Miller values has f^h = 1 iff E(f) = c'^LAMBDA for some c' in T2 (ref.py): no root of
unity is involved.  c' = (a_c + w) / (a_c - w) for one a_c in F_p6, and E(a_c + w) = (a_c - w) / (a_c + w)
= c'^-1, so the factor a_c + w of D at every addition (and at the start) makes u = E(f) c'^-|x| after the
loop.  The end asks u pi(c'^-1) tau^-1 = 1, that is E(P) = 1 for P = D (pi(a_c) + t) (a_tau + w), with
pi(a_c) = a_c(t) for t = pi(w) = w^p, a polynomial of two terms (poly.FROB_W): P must be in F_p6, an even
polynomial, so conj(P) - P = 0.  P is not 0: D is a product of lines (each has the constant term yP w^3
with yP != 0, since G1 has no 2-torsion) and of factors a + w, a - w with a in F_p6, none of them 0.  At
z, conj(D) is the last committed value at -z: the last step evaluates its even and odd parts apart.

B in G2.  psi (the Frobenius through the twist) is multiplication by x on G2, so the loop's endpoint
[|x|] B must be -psi(B): the two relations of the end.  On the twist's group E'(F_p2), of order r h2,
psi - [x] vanishes on G2 only: the program needs no other subgroup check (tests/test_bls_pairing.py checks
it prime by prime of h2, the parts of order 13^2 and 23^2 included).
Every slope relation determines its slope: at a doubling y is not 0 (the twist's order is odd), and at an
addition T = [k] B differs from B for every point B of the twist, since k - 1 is prime to the order
(`additions_avoid_q`).  If T = -B (possible for points of order 13) the relation cannot hold at all.
A and C need not be in G1: the pairing of a point of E(F_p) depends only on its part of order r.

The public inputs' term.  As in the BN254 check, e(L, gamma) is a product of constants of GT selected by
the bits of the inputs, in windows of 8 bits.  Here a constant is stored as the a of its T2 form (a + w) /
(a - w), and D takes the factor a - w, whose E it is: a(z) - z is one short dot product.  A window's
factor may be multiplied in at any committed step.

The combination.  The relations are summed as S = S_c + r S_s: S_c is the sum of the committed values'
relations and the last one, S_s of the others, each by Horner's rule in r2, the low 128 bits of the
challenge's word as an element (one word, so a product with it needs half the word products).  Each
relation has its own monomial in r and r2, so if one fails S is not 0 modulo M except with probability
about (number of relations) / 2^128 per hash query.  S has no parity: Q has all its coefficients.

Fields.  An element is two words (fp.py); a committed element must have the upper half of its second
word 0 (below 2^384), which the program checks for every element of the witness.
"""

from __future__ import annotations

import hashlib
import math
from collections.abc import Sequence
from typing import Any

from ..core.curve import Curve, chain
from ..core.dsl import Tbalanced, WSpec, balanced, ensure, wbalanced, wpair, wv
from ..core.fp import Val
from ..core.sym import JET_COST, SHA_CTX_W, E, Shape, Term, is_sym
from ..core.sym import words as wordshape
from . import poly, ref
from .fp import FQ, K128, RHO, WORD_MAX, Fp, P, W, from_mont, split, to_mont, wide

JET_COST.setdefault('is_zero_64', 80)

Ring = Any
Window = tuple[int, int, int]  # (input, lowest bit, width)

TOP = 2**128 - 1  # bound of the second word of a witness element


def folded(k: int = 1, h: int = 2) -> tuple[int, int]:
    """Bounds of the two words of a value: k times the first word of a folded value (fp.py: the output of
    a reduction), and h times what a fold adds to the second word, which also grows by the second word of
    each value the reduction adds after its products."""
    return k * FQ.FOLD0, h * (FQ.FOLD1 + 2 * K128)


KB = folded()  # bounds of a run value
R2B = (K128 - 1, 0)  # bounds of the combiner r2: one word below 2^128
GB = folded(3, 4)  # bounds of a factor g_N, g_D given to a step, and of a(z) +- z


def flat(v: Any) -> list[Any]:
    """Leaves of a nested list (a numeric element is a tuple: a leaf)."""
    return [v] if not isinstance(v, list) else [x for y in v for x in flat(y)]


# ---------------------------------------------------------------------------------------------------
# The loop: 68 steps along the bits of |x|
def loop_steps() -> list[str]:
    """'D' doubling, 'A' addition of B."""
    steps = []
    for bit in ref.ATE_BITS[1:]:
        steps.append('D')
        if bit == '1':
            steps.append('A')
    return steps


STEPS = loop_steps()  # 63 doublings, 5 additions
N_STEPS = len(STEPS)


def twist_order() -> int:
    """#E'(F_p2) for the twist y^2 = x^3 + 4 (1 + u): the one of the sextic twists' orders that r divides."""
    t1 = ref.X + 1
    t2 = t1 * t1 - 2 * ref.P
    f = math.isqrt((4 * ref.P * ref.P - t2 * t2) // 3)
    cands = [ref.P**2 + 1 - (s1 * t2 + s2 * 3 * f) // 2 for s1 in (1, -1) for s2 in (1, -1)]
    cands = [n for n in cands if n % ref.R == 0]
    ensure(len(cands) == 1, 'the twist order')
    return cands[0]


TWIST_ORDER = twist_order()


def additions_avoid_q(steps: Sequence[str]) -> bool:
    """Whatever the point B of the twist, no addition of the loop `steps` meets T = B, no doubling meets a
    point of order 2, and the loop ends at [|x|] B.  With T = [k] B, T = B needs the order of B to divide
    k - 1."""
    if TWIST_ORDER % 2 == 0:
        return False
    k = 1
    for kind in steps:
        if kind == 'D':
            k *= 2
        elif kind == 'A':
            if math.gcd(k - 1, TWIST_ORDER) != 1:
                return False
            k += 1
        else:
            return False
    return k == ref.X_ABS


def slopes(Q: ref.G2Point) -> list[tuple[ref.Fp2, tuple[ref.Fp2, ref.Fp2]]]:
    """(lambda, (c3, c4)) of every step of the G2 point Q."""
    T, out = Q, []
    for kind in STEPS:
        lam = ref.affine_double_slope(T) if kind == 'D' else ref.affine_add_slope(T, Q)
        T, coeffs = ref.affine_step(T, lam, None if kind == 'D' else Q)
        out.append((lam, coeffs))
    return out


def fixed_lines(Q: ref.G2Point) -> list[tuple[ref.Fp2, ref.Fp2]]:
    """The line coefficients (c3, c4) = (-lambda, lambda xT - yT) of every step of a fixed point."""
    return [coeffs for _, coeffs in slopes(Q)]


def end_point(B: ref.G2Point) -> ref.G2Point:
    """-psi(B), where the loop must end."""
    return (B[0].conj() * ref.PSI_X, -(B[1].conj() * ref.PSI_Y))


# ---------------------------------------------------------------------------------------------------
# The relations, over a ring
class PolyRing:
    """Polynomials over F_p."""

    X = poly.X
    add, sub, mul = staticmethod(poly.add), staticmethod(poly.sub), staticmethod(poly.mul)
    k = staticmethod(poly.const)

    @staticmethod
    def even(a: Sequence[int]) -> poly.Poly:  # an element of F_p6: a polynomial in w^2
        return poly.trim([x for c in a for x in (c, 0)])

    @staticmethod
    def conj_sub(x: poly.Poly, y: poly.Poly) -> poly.Poly:  # x - y, where y(w) = x(-w)
        return poly.sub(x, y)

    @staticmethod
    def full(a: Sequence[int]) -> poly.Poly:  # an element of F_p12 by its 12 coefficients
        return poly.trim(list(a))

    @staticmethod
    def conj_full(a: Sequence[int]) -> poly.Poly:  # its conjugate: w -> -w
        return poly.trim([c if k % 2 == 0 else -c for k, c in enumerate(a)])


class NumRing:
    """F_p, the variable set to z."""

    def __init__(self, z: int) -> None:
        self.X = z % P

    add = staticmethod(lambda a, b: (a + b) % P)
    sub = staticmethod(lambda a, b: (a - b) % P)
    mul = staticmethod(lambda a, b: a * b % P)
    k = staticmethod(lambda c: c % P)
    conj_sub = staticmethod(lambda x, y: (x - y) % P)

    def even(self, a: Sequence[int]) -> int:
        return poly.evaluate(a, self.X * self.X % P)

    def full(self, a: Sequence[int]) -> int:
        return poly.evaluate(a, self.X)

    def conj_full(self, a: Sequence[int]) -> int:
        return poly.evaluate(a, -self.X % P)


NEG = -(10**9)  # the degree of 0


class DegRing:
    """Degrees of the even and of the odd part of each value: the shape of S, hence the size of Q."""

    X = (NEG, 1)
    add = sub = staticmethod(lambda a, b: (max(a[0], b[0]), max(a[1], b[1])))
    mul = staticmethod(lambda a, b: (max(a[0] + b[0], a[1] + b[1]), max(a[0] + b[1], a[1] + b[0])))
    k = staticmethod(lambda c: (0, NEG))
    even = staticmethod(lambda a: (10, NEG))
    full = conj_full = staticmethod(lambda a: (10, 11))

    @staticmethod
    def conj_sub(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:  # twice the odd part of x
        return (NEG, x[1])


def relations(
    R: Ring,
    v: dict[str, Any],
    lines: Sequence[tuple[ref.Fp2, ref.Fp2]],
    commit: Sequence[bool] | None = None,
    lines_b: Sequence[tuple[ref.Fp2, ref.Fp2]] | None = None,
) -> list[Any]:
    """The relations in order, over the ring R.  v: the values (Prover.witness(...)['values']); lines:
    fixed_lines of delta; commit: the steps whose value is committed.  v['win'][i]: the a's of the factors
    of the public inputs' term multiplied in at step i; v['tau']: the a of the end's constant.

    A slope's relation and the two of the G2 check are even polynomials, a committed value's and the last
    one are odd (`parities`).

    lines_b: fixed_lines of B, if B is a fixed point too.  Then its lines are constants like delta's, and
    the relations of its slopes and of the G2 check are not there: only the odd ones are left."""
    commit = COMMIT if commit is None else commit
    fixed = lines_b is not None
    X = R.X
    X2 = R.mul(X, X)
    X3 = R.mul(X2, X)
    U = R.sub(R.mul(X3, X3), R.k(1))  # u = w^6 - 1

    def phi(a):
        a = ref._fp2(a)
        return R.add(R.k(a.c0), R.mul(R.k(a.c1), U))

    def line(Pt, c3, c4):  # the even part c4 + c3 xP w^2 and the odd part yP w^3
        return R.add(c4, R.mul(R.mul(R.k(Pt[0]), X2), c3)), R.mul(R.k(Pt[1]), X3)

    ac = R.even(v['ac'])
    cp = R.add(ac, X)  # E(a_c + w) = c'^-1
    win = v.get('win', {})
    rels = []
    D, fl = cp, None  # u = E(D) = c'^-1; fl: the last committed value
    if not fixed:
        xb, yb = v['B']
        xq, yq = phi(xb), phi(yb)
        x, y = xq, yq
    for i, kind in enumerate(STEPS):
        if lines_b is not None:
            D = R.mul(D, D) if kind == 'D' else R.mul(D, cp)
        elif kind == 'D':
            lam = phi(v['lam'][i])
            rels.append(R.sub(R.mul(R.k(2), R.mul(lam, y)), R.mul(R.k(3), R.mul(x, x))))
            x2 = R.sub(R.mul(lam, lam), R.mul(R.k(2), x))
            D = R.mul(D, D)
        else:
            lam = phi(v['lam'][i])
            rels.append(R.sub(R.mul(lam, R.sub(xq, x)), R.sub(yq, y)))
            x2 = R.sub(R.sub(R.mul(lam, lam), x), xq)
            D = R.mul(D, cp)
        for a in win.get(i, ()):  # u times (a + w) / (a - w) = E(a - w)
            D = R.mul(D, R.sub(R.even(a), X))
        if lines_b is not None:
            eb, ob = line(v['P'], phi(lines_b[i][0]), phi(lines_b[i][1]))
        else:
            m = R.sub(R.mul(lam, x), y)  # lambda x - y, the c4 of B's line
            eb, ob = line(v['P'], R.sub(R.k(0), lam), m)
        ec, oc = line(v['C'], phi(lines[i][0]), phi(lines[i][1]))
        D = R.mul(D, R.mul(R.add(eb, ob), R.add(ec, oc)))  # u times E(l)
        if commit[i]:
            fi = v['f'][i]
            if fi is None:  # the prover: the value itself, reduced modulo M
                fi = v['f'][i] = (poly.reduce(D) + [0] * 12)[:12]
            fl = fi
            f = R.full(fi)
            rels.append(R.sub(D, f))
            D = f
        if not fixed:
            x, y = x2, R.sub(m, R.mul(lam, x2))
    if not fixed:
        xe, ye = end_point(v['B'])
        rels.append(R.sub(x, phi(xe)))
        rels.append(R.sub(y, phi(ye)))
    rels.append(last_relation(R, v, R.conj_full(fl), D))
    return rels


def last_relation(R: Ring, v: dict[str, Any], N: Any, D: Any) -> Any:
    """u pi(c'^-1) = tau for u = N / D after the loop, as a fraction's numerator: pi(c') = (a(t) + t) /
    (a(t) - t) for a = v['ac'], and tau = (a_t + w) / (a_t - w) for a_t = v['tau']."""
    X = R.X
    t, a = frob_w(R), frob_even(R, v['ac'])
    at = R.even(v['tau'])
    num = R.mul(R.mul(N, R.sub(a, t)), R.sub(at, X))
    den = R.mul(R.mul(D, R.add(a, t)), R.add(at, X))
    return R.conj_sub(num, den)


def frob_w(R: Ring) -> Any:
    """t = pi(w) (poly.FROB_W): odd, of degree 7."""
    t = None
    for k, g in poly.FROB_W:
        xk = R.X
        for _ in range(k - 1):
            xk = R.mul(xk, R.X)
        t = R.mul(R.k(g), xk) if t is None else R.add(t, R.mul(R.k(g), xk))
    return t


def frob_even(R: Ring, a: Sequence[int]) -> Any:
    """pi(a) for a in F_p6 given by its 6 coefficients, as a(t) = sum a_k t^2k (degree 70): the program
    evaluates it by Horner's rule in t(z)^2."""
    t = frob_w(R)
    t2 = R.mul(t, t)
    acc = R.k(a[-1])
    for c in reversed(a[:-1]):
        acc = R.add(R.mul(acc, t2), R.k(c))
    return acc


def parities(commit: Sequence[bool] | None = None, fixed: bool = False) -> list[bool]:
    """For each relation, whether it is an odd polynomial.  fixed: B is a fixed point (`relations`)."""
    out: list[bool] = []
    for c in COMMIT if commit is None else commit:
        out += ([True] if c else []) if fixed else ([False, True] if c else [False])
    return out + ([True] if fixed else [False, False, True])


def combine(R: Ring, rels: Sequence[Any], rw: int, commit: Sequence[bool] | None = None, fixed: bool = False) -> Any:
    """S = S_o + r S_e: S_o and S_e are the sums of the relations of the committed values (and the last one)
    and of the others by Horner's rule in r^2, so every relation has a power of r of its own."""
    r, r2 = R.k(from_mont(rw % P)), R.k(from_mont(rw % K128))  # rw: the challenge's word
    acc = {False: R.k(0), True: R.k(0)}
    for rel, odd in zip(rels, parities(commit, fixed), strict=True):
        acc[odd] = R.add(R.mul(acc[odd], r2), rel)
    return R.add(acc[True], R.mul(r, acc[False]))


def _degrees(commit: Sequence[bool], win: dict[int, int] | None = None) -> list[int]:
    """The degrees of the relations; win: step -> number of factors."""
    z = ref.Fp2(0)
    v = {
        'P': (0, 0),
        'B': ref.G2_GEN,
        'C': (0, 0),
        'ac': [0] * 6,
        'lam': [z] * N_STEPS,
        'f': [[0] * 12] * N_STEPS,
        'tau': [0] * 6,
        'win': {i: [[0] * 6] * k for i, k in (win or {}).items()},
    }
    return [max(d) for d in relations(DegRing, v, [(z, z)] * N_STEPS, commit)]


def _shape(commit: Sequence[bool], win: dict[int, int] | None = None) -> tuple[int, int]:
    """The number of relations and the degree of S (`combine` multiplies the even relations by w)."""
    rels = _degrees(commit, win)
    return len(rels), max(rels)


def schedule(cap: int) -> list[bool]:
    """The steps whose value is committed: every addition and the last step, and left to right, a
    doubling is skipped whenever S stays within the degree cap."""
    commit = [True] * N_STEPS
    for i in range(N_STEPS - 1):
        if STEPS[i] != 'D':
            continue
        commit[i] = False
        if _shape(commit)[1] > cap:
            commit[i] = True
    return commit


DEG_CAP = 171
COMMIT = schedule(DEG_CAP)
N_RELS, DEG_S = _shape(COMMIT)


def q_words(deg: int) -> int:
    """The elements of Q for S of degree deg.  S is odd and M even, so Q is odd: only its coefficients of
    odd degree, up to deg - 12, are written, in chunks of 8 (QCHUNK)."""
    return -(-(deg - 11) // 8) * 8


# ---------------------------------------------------------------------------------------------------
# The public inputs' term (see groth/core/pairing.py): windows of 8 bits, a table of T2 constants each
W_BITS, INPUT_BITS = 8, 255


def input_bits(n: int | Sequence[int]) -> tuple[int, ...]:
    bits = (INPUT_BITS,) * n if isinstance(n, int) else tuple(n)
    ensure(all(1 <= b <= INPUT_BITS for b in bits), 'an input has 1 to 255 bits')
    return bits


def windows(n: int | Sequence[int]) -> list[Window]:
    """(input, lowest bit, width) of the windows of the inputs, the top one of the first input first."""
    bits = input_bits(n)

    def top(i: int) -> Window:
        lo = (bits[i] - 1) // W_BITS * W_BITS
        return (i, lo, bits[i] - lo)

    out = [top(0)] if bits else []
    for i in range(len(bits)):
        out += [(i, lo, W_BITS) for lo in range(0, top(i)[1], W_BITS)] + ([top(i)] if i else [])
    return out


def capacities(cap: int) -> dict[int, int]:
    """step -> the number of window factors its committed relation takes within the degree cap."""
    j, rel = 0, {}
    for i in range(N_STEPS):
        j += 1  # its slope relation
        if COMMIT[i]:
            rel[i] = j
            j += 1
    room = {}
    for i, j in rel.items():
        k = 0
        while _degrees(COMMIT, {i: k + 1})[j] <= cap:
            k += 1
        room[i] = k
    return room


_PLANS: dict[tuple[int, ...], tuple[int, Window | None, dict[int, list[Window]]]] = {}


def window_plan(n: int | Sequence[int]) -> tuple[int, Window | None, dict[int, list[Window]]]:
    """(the degree of S, the window merged with the end's constant or None, step -> its windows): the
    steps with the most room first, so that few steps carry windows, under the cap DEG_S."""
    n = input_bits(n)
    if n not in _PLANS:
        wins = windows(n)
        top = wins[0] if n else None
        rest, plan = wins[1:], {}
        for s, k in sorted(capacities(DEG_S).items(), key=lambda sk: (-sk[1], -sk[0])):
            if not rest:
                break
            if k:
                plan[s], rest = rest[:k], rest[k:]
        ensure(not rest, 'too many public inputs')
        _PLANS[n] = (_shape(COMMIT, {s: len(w) for s, w in plan.items()})[1], top, dict(sorted(plan.items())))
    return _PLANS[n]


def doublings_after(s: int) -> int:
    return sum(1 for kind in STEPS[s + 1 :] if kind == 'D')


# ---------------------------------------------------------------------------------------------------
# The transcript: r = SHA-256(inputs, points, a_c, leaves), z = SHA-256(r, Q'); an element is its two
# words, big-endian
def wbytes(ws: Sequence[int]) -> bytes:
    return b''.join(w.to_bytes(32, 'big') for w in ws)


def ebytes(xs: Sequence[int]) -> bytes:
    """The bytes of elements given by their integers."""
    return b''.join(wbytes(split(x)) for x in xs)


def leaf_elems(commit: bool, fixed: bool = False) -> int:
    """lambda (2 elements; none if B is fixed), a (6) if committed."""
    return (0 if fixed else 2) + 12 * commit


def easy(f: ref.Fp12) -> ref.Fp12:
    return f.conj() * f.inv()


W_TOWER = ref.Fp12(ref.Fp6(0), ref.Fp6(1))  # w


def batch_inv(xs: Sequence[ref.Fp12]) -> list[ref.Fp12]:
    """The inverses of the nonzero xs in F_p12, with one inversion."""
    pre = [ref.Fp12.one()]
    for x in xs:
        pre.append(pre[-1] * x)
    inv, out = pre[-1].inv(), [ref.Fp12.one()] * len(xs)
    for k in range(len(xs) - 1, -1, -1):
        out[k] = inv * pre[k]
        inv = inv * xs[k]
    return out


def compress(u: ref.Fp12, inv: ref.Fp12 | None = None) -> list[int]:
    """a in F_p6 with u = (a + w) / (a - w), for u != 1 in T2: a = w (u + 1) / (u - 1), as the 6
    coefficients of a polynomial in w^2.  inv: (u - 1)^-1 if known."""
    one = ref.Fp12.one()
    ensure(u != one, 'u = 1 has no compressed form')
    d = poly.from_tower(W_TOWER * (u + one) * (inv or (u - one).inv()))
    ensure(all(d[k] == 0 for k in range(1, 12, 2)), 'not in T2')
    return d[0::2]


def compress_all(us: Sequence[ref.Fp12]) -> list[list[int]]:
    one = ref.Fp12.one()
    return [compress(u, inv) for u, inv in zip(us, batch_inv([u - one for u in us]))]


def gt_constants(ic: Sequence[ref.G1Point], gamma: ref.G2Point) -> list[ref.Fp12]:
    """K_i in F_p12 of order r with K_i^h = the final exponentiation of the Miller value of (IC_i, gamma)."""
    hinv = pow(ref.H % ref.R, -1, ref.R)
    return [ref.final_exponentiation(ref.miller_loop(pt, gamma)) ** hinv for pt in ic]


def miller_values(
    pairs: Sequence[tuple[ref.G1Point, ref.G2Point]], factors: dict[int, list[ref.Fp12]] | None = None
) -> list[ref.Fp12]:
    """The Miller value after each step, with the lines the program uses (times w^3), times factors[i] at
    step i."""
    lines = [[ref.scaled_line(cf, Pt) for _, cf in slopes(Q)] for Pt, Q in pairs]
    f, out = ref.Fp12.one(), []
    for i, kind in enumerate(STEPS):
        if kind == 'D':
            f = f.square()
        for g in (factors or {}).get(i, ()):
            f = f * g
        for ls in lines:
            f = f * ls[i]
        out.append(f)
    return out


class Prover:
    """The witness for the pairs (-A, B), (C, delta) and the public inputs' term: gt = gt_constants(ic,
    gamma); const is the Miller value of (alpha, beta).  The tables: for each window, the a's of its
    factors by digit, and the end's constants (tau) by the digit of the window merged with them."""

    def __init__(
        self,
        delta: ref.G2Point,
        const: ref.Fp12,
        gt: Sequence[ref.Fp12],
        bits: Sequence[int] | None = None,
        fixed_b: ref.G2Point | None = None,
    ) -> None:
        self.lines = fixed_lines(delta)
        self.fixed_b = fixed_b  # B, if it is a fixed point too (PairingCheck)
        self.lines_b = None if fixed_b is None else fixed_lines(fixed_b)
        self.const, self.gt, self.n = const, gt, len(gt) - 1
        self.bits = input_bits(self.n if bits is None else bits)
        ensure(len(self.bits) == self.n, 'a bit length for each public input')
        deg, self.top, self.plan = window_plan(self.bits)
        self.n_q = q_words(deg)
        offset = [sum(1 << lo for i2, lo, _ in windows(self.bits) if i2 == i) for i in range(self.n)]
        inv2 = pow(2, -1, ref.R)
        # a window at step s: digit d multiplies in K_i^((d + 1) 2^lo / 2^k), k the doublings after s
        self.expo = {
            (s, win): (1 << win[1]) * pow(inv2, doublings_after(s), ref.R) % ref.R
            for s, wins in self.plan.items()
            for win in wins
        }
        self.tables: dict[tuple[int, Window], list[list[int]]] = {}
        for (s, (i, lo, width)), e in self.expo.items():
            base = gt[i + 1] ** e
            us, g = [], base
            for _ in range(1 << width):
                us.append(easy(g))
                g = g * base
            self.tables[(s, (i, lo, width))] = compress_all(us)
        rest = const * gt[0]
        for i in range(self.n):
            rest = rest * gt[i + 1] ** (-offset[i] % ref.R)
        if self.top is None:
            self.tau_consts = [rest]
        else:
            i, lo, width = self.top
            base, g = gt[i + 1] ** (1 << lo), rest * gt[i + 1] ** (1 << lo)
            self.tau_consts = []
            for _ in range(1 << width):
                self.tau_consts.append(g)
                g = g * base
        self.taus = compress_all([easy(t).conj() for t in self.tau_consts])

    @staticmethod
    def digit(inputs: Sequence[int], win: Window) -> int:
        i, lo, width = win
        return (inputs[i] >> lo) & ((1 << width) - 1)

    def factors(self, inputs: Sequence[int]) -> dict[int, list[ref.Fp12]]:
        """step -> the factors of F_p12 its windows multiply in, for these inputs."""
        return {
            s: [self.gt[win[0] + 1] ** ((self.digit(inputs, win) + 1) * self.expo[(s, win)] % ref.R) for win in wins]
            for s, wins in self.plan.items()
        }

    def end_digit(self, inputs: Sequence[int]) -> int:
        return 0 if self.top is None else self.digit(inputs, self.top)

    def product(self, pairs: Sequence[tuple[ref.G1Point, ref.G2Point]], inputs: Sequence[int]) -> ref.Fp12:
        """The Miller value of everything; its h-th power is 1 iff the pairing check holds."""
        return miller_values(pairs, self.factors(inputs))[-1] * self.tau_consts[self.end_digit(inputs)]

    def witness(
        self,
        pairs: Sequence[tuple[ref.G1Point, ref.G2Point]],
        inputs: Sequence[int],
        residue: ref.Fp12 | None = None,
        check: bool = True,
    ) -> dict[str, Any] | None:
        """The witness, or None if the product of the pairings is not 1.  Tests may give the residue
        witness c' and seal without checking the relations."""
        ensure(len(inputs) == self.n and all(0 <= x < ref.R for x in inputs), 'public inputs')
        ensure(all(x >> b == 0 for x, b in zip(inputs, self.bits)), 'a public input is longer than its bits')
        v = self.values(pairs, inputs, residue)
        return None if v is None else self.seal(v, inputs, check)

    def values(
        self,
        pairs: Sequence[tuple[ref.G1Point, ref.G2Point]],
        inputs: Sequence[int],
        residue: ref.Fp12 | None = None,
    ) -> dict[str, Any] | None:
        """The values of the relations for the inputs (whose digits select the factors; they need not be
        below r), or None if the product of the pairings is not 1."""
        (nA, B), (C, _) = pairs
        ensure(self.fixed_b is None or self.fixed_b == B, 'B is not the fixed point')
        fs = miller_values(pairs, self.factors(inputs))
        c = residue or ref.residue_witness(fs[-1] * self.tau_consts[self.end_digit(inputs)])
        if c is None:
            return None
        out = {
            'P': nA,
            'B': B,
            'C': C,
            'ac': compress(c),
            'lam': [lam for lam, _ in slopes(B)],
            'f': [None] * N_STEPS,
            'win': {s: [self.tables[(s, w)][self.digit(inputs, w)] for w in wins] for s, wins in self.plan.items()},
            'tau': self.taus[self.end_digit(inputs)],
        }
        relations(PolyRing, out, self.lines, lines_b=self.lines_b)  # fills in the committed values
        return out

    def seal(self, v: dict[str, Any], inputs: Sequence[int], check: bool = True) -> dict[str, Any]:
        """The witness of the values v, as the integers of its elements: the committed ones, then r, Q (its
        coefficients of odd degree) and z."""
        mont = lambda xs: [to_mont(x % P) for x in xs]
        fp2 = lambda a: mont([a.c0, a.c1])
        nA, B, C = v['P'], v['B'], v['C']
        fixed = self.fixed_b is not None
        slope = (lambda i: []) if fixed else (lambda i: fp2(v['lam'][i]))
        w: dict[str, Any] = {
            'points': mont([nA[0], nA[1]] + ([] if fixed else [B[0].c0, B[0].c1, B[1].c0, B[1].c1]) + [C[0], C[1]]),
            'ac': mont(v['ac']),
            'leaves': [slope(i) + (mont(v['f'][i]) if COMMIT[i] else []) for i in range(N_STEPS)],
            'fixed': fixed,
        }
        t = wbytes(inputs) + ebytes(w['points']) + ebytes(w['ac']) + b''.join(map(ebytes, w['leaves']))
        w['r'] = int.from_bytes(hashlib.sha256(t).digest(), 'big')
        rels = relations(PolyRing, v, self.lines, lines_b=self.lines_b)
        q, rem = poly.divmod_m(combine(PolyRing, rels, w['r'], fixed=fixed))
        ensure(not check or rem == [0] * 12, 'the relations do not hold')
        ensure(len(q) <= self.n_q, 'Q is longer than its words')
        w['q'] = mont(q + [0] * (self.n_q - len(q)))
        w['z'] = int.from_bytes(hashlib.sha256(wbytes([w['r']]) + ebytes(w['q'])).digest(), 'big')
        w['values'] = v
        return w


# ---------------------------------------------------------------------------------------------------
# The program
#
# The loop state is ((((N, D, se, x, y), so), h), run), as in the BN254 check.  zeta = z^6 - 1 is the
# tower's u at z.  The run values:
#   zeta; nxpz2 = -xP z^2, xcz2 = xC z^2, xcz2zeta = xC z^2 zeta: the even parts of the lines;
#   ypz3 = yP z^3, ycz3 = yC z^3: their odd parts; r2 = r^2
RUN_ANY = ['zeta', 'nxpz2', 'xcz2', 'xcz2zeta', 'ypz3', 'ycz3', 'r2']
RUN_COMMIT = [f'z{k}' for k in range(1, 12)]  # for f(z)
RUN_STEP = RUN_ANY + RUN_COMMIT
RUN_FIELD = ['cp', 'XB', 'YB']  # E(c') = cp / cm at z, and B at zeta: the additions' arguments
# used at the end only: the last relation is N pn + D npd; r^4 and z r close the two sums; z^12 .. z^16
# are read by Q(z); (XE, YE) is -psi(B) at zeta
END = ['pe', 'po', 'r4', 'r', 'z12', 'XE', 'YE']
CORE = ('D', 'se', 'x', 'y')
CORE_LAST = ('fe', 'fo', 'se', 'x', 'y')  # after the last step: its value's even and odd parts at z
STATE = (*CORE, 'so')
# with B a fixed point its line is made like delta's (xpz2 = xP z^2, xpz2zeta = xP z^2 zeta), the state is
# (N, D) and so, and the end has neither the even sum's values nor -psi(B)
RUN_ANY_FIXED = ['zeta', 'xpz2', 'xpz2zeta', 'xcz2', 'xcz2zeta', 'ypz3', 'ycz3', 'r2']
RUN_FIELD_FIXED = ['cp']
END_FIXED = ['pe', 'po', 'z12']
CORE_FIXED = ('D',)
CORE_LAST_FIXED = ('fe', 'fo')
# the bounds of the loop state: every step takes it within them and gives it back within them
RAW = lambda h: (RHO - 1, folded(1, h)[1])  # a value left as its reduction gives it: any first word below rho
B_STATE = {'D': GB, 'fe': KB, 'fo': KB, 'se': RAW(8), 'x': folded(1, 3), 'y': folded(1, 3), 'so': RAW(2), 'qz': KB}
ZP = (1, 2, 4, 6, 8, 10)


class PairingCheck:
    """Generator of the check over a backend.  delta: the fixed G2 point; const: the Miller value of
    (alpha, beta); gt: gt_constants of the IC points and gamma; bits: the bit lengths of the inputs, if
    some are shorter than a whole input (the caller must check that such an input has no bit above).

    fixed_b: B, if it is a fixed point too (the fflonk verifier: its two points of G2 are [1]_2 and the
    key's [x]_2).  The check is then of the pairs (P, B), (C, delta) for two points of G1: the witness
    has neither B nor its slopes, a step has B's line constants before delta's and no slope relation, a
    step that commits nothing has no leaf, and the check has no even relation (`relations`)."""

    def __init__(
        self,
        fp: Fp,
        delta: ref.G2Point,
        const: ref.Fp12,
        gt: Sequence[ref.Fp12],
        bits: Sequence[int] | None = None,
        fixed_b: ref.G2Point | None = None,
    ) -> None:
        ensure(additions_avoid_q(STEPS), 'an addition of the loop can meet T = B')
        self.fp, self.be, self.cv = fp, fp.be, Curve(fp)  # type: ignore[arg-type]
        self.sym = is_sym(self.be)
        self.fixed = fixed = fixed_b is not None
        self.prover = pr = Prover(delta, const, gt, bits, fixed_b)
        cfs = lambda i: (list(pr.lines_b[i]) if pr.lines_b is not None else []) + list(pr.lines[i])
        self.data = [[to_mont(a % P) for cf in cfs(i) for a in (cf.c0, cf.c1)] for i in range(N_STEPS)]
        self.CORE = CORE_FIXED if fixed else CORE
        self.STATE = (*self.CORE, 'so')
        self.CORE_LAST = CORE_LAST_FIXED if fixed else CORE_LAST
        self.STATE_LAST = (*self.CORE_LAST, 'so')
        self.RUN_ANY = RUN_ANY_FIXED if fixed else RUN_ANY
        self.RUN_STEP = self.RUN_ANY + RUN_COMMIT
        self.RUN_FIELD = RUN_FIELD_FIXED if fixed else RUN_FIELD
        self.END = END_FIXED if fixed else END
        self.win_tables = {key: [self.table_entry(a) for a in tab] for key, tab in pr.tables.items()}
        self.tau_table = [self.table_entry(a) for a in pr.taus]
        self.ins = sorted({i for wins in pr.plan.values() for i, _, _ in wins})  # inputs read in the loop
        self.run_rest = self.RUN_FIELD + [f'in{i}' for i in self.ins]
        self.run = self.RUN_STEP + self.run_rest
        be = self.be
        self.az_b: tuple[int, int] = (0, 0)
        self.AZ = be.function('AZ', [[wide(4), wide(2)], wide(6)], self.az_body)
        self.steps: dict[tuple[str, bool, bool, bool], Any] = {}
        for key in sorted({self.fn_of(k) for k in range(N_STEPS)}):
            kind, commit, g, last = key
            st = self.state_shape(run_rest=False, commit=commit)
            nd = wide(len(self.data[0]))
            args = [wide(3), nd] if kind == 'A' and not fixed else [E('', 512, 0), nd] if g else nd
            name = f'STEP_{kind}' + ('G' if kind == 'D' and g else '') + ('' if commit else '_') + ('E' if last else '')
            lf = leaf_shape(commit, fixed)
            self.steps[key] = be.function(name, [st if lf is None else [st, lf], args], self.step_body(*key))
        self.QCHUNK = be.function('QCHUNK', [[wide(2), wide(7)], wide(8)], self.qchunk_body)
        if self.sym:
            self.costs = {fn.t: fn.c for fn in [*self.steps.values(), self.QCHUNK, self.AZ]}

    def table_entry(self, a: Sequence[int]) -> Any:
        """The six elements of a table constant, as (4, 2): the words of the program's constant, or the
        numeric elements."""
        xs = [split(to_mont(x)) for x in a]
        if self.sym:
            return [[w for x in xs[:4] for w in x], [w for x in xs[4:] for w in x]]
        return [xs[:4], xs[4:]]

    def fn_of(self, k: int) -> tuple[str, bool, bool, bool]:
        """(kind, commit, takes a factor g, is the last step) of step k's function."""
        return STEPS[k], COMMIT[k], STEPS[k] == 'A' or k in self.prover.plan, k == N_STEPS - 1

    # values with their bounds
    def U(self, e: Term) -> W:
        """A witness element or a constant: any first word, a second word below 2^128."""
        return W(e, WORD_MAX, TOP)

    def K(self, e: Term, b: tuple[int, int] = KB) -> W:
        return W(e, *b)

    def one(self) -> W:
        return self.fp.const(1)

    def low_word(self, w: Val) -> W:
        """The low 128 bits of a word as an element (X1 = 0): the combiner of the relations, a bijection of a
        random 128-bit value, which needs half the products of a whole element."""
        be = self.be
        if not self.sym:
            return W((w.e % K128, 0), *R2B)
        return W(be.pair(be.pair(be.const(128, 0), be.sub(w.e, 'I', 128)), be.word(0)), *R2B)

    def fits(self, v: W, b: tuple[int, int], what: str) -> W:
        ensure(
            v.b0 <= b[0] and v.b1 <= b[1],
            f'bound: {what}: {v.b0 / FQ.FOLD0:.2f} and {v.b1 / (FQ.FOLD1 + 2 * K128):.2f} times the words of a folded value',
        )
        return v

    def topz(self, ws: Sequence[Term]) -> Term:
        """Every element has the upper half of its second word 0 (it is below 2^384)."""
        be = self.be
        if not self.sym:
            for w in ws:
                ensure(w[1] >> 128 == 0 and w[0] <= WORD_MAX, 'a witness element above 2^384')
            return 0
        zero = lambda w, path: be.jet('is_zero_64', be.sub(w, path, 64), 1)
        return be.checks([be.verify(be.and1(zero(w, 'IOO'), zero(w, 'IOI'))) for w in ws])

    # hashing
    def sha_init(self) -> Any:
        be = self.be
        return be.jet('sha_256_ctx_8_init', be.unit(), SHA_CTX_W) if self.sym else b''

    def sha_add(self, h: Any, parts: Sequence[Any]) -> Any:
        """Absorb projections of whole subtrees: words, or 1, 2, 4, 8 elements."""
        be = self.be
        if not self.sym:
            return h + b''.join(
                wbytes([w for x in flat(p) for w in (x if isinstance(x, tuple) else (x,))]) for p in parts
            )
        for x in parts:
            x = be.subtree(x) if isinstance(x, list) else x
            h = be.jet(f'sha_256_ctx_8_add_{x.w // 8}', be.pair(h, x), SHA_CTX_W)
        return h

    def sha_final(self, h: Any) -> Term:
        be = self.be
        return (
            be.jet('sha_256_ctx_8_finalize', h, 256) if self.sym else int.from_bytes(hashlib.sha256(h).digest(), 'big')
        )

    # functions
    def az_body(self, accs: Any) -> Term:
        """Body of AZ: (a as 4 + 2 elements, (z, z^2, z^4 .. z^10)) -> a(z) - z, the value at z of a - w,
        whose E is (a + w) / (a - w)."""
        fp = self.fp
        a, zp = accs
        a = [self.U(w) for w in a[0] + a[1]]
        zp = [self.K(w) for w in zp]
        az = fp.dot([(a[k], zp[k]) for k in range(1, 6)], plus=[a[0]])

        def body(v):
            out = fp.lin([v[0]], [v[1]])
            self.az_b = (out.b0, out.b1)
            self.fits(out, GB, 'a(z) - z')
            return fp.pack(out)

        return fp.scope([az, zp[0]], body)

    def qchunk_body(self, accs: Any) -> Term:
        """Body of QCHUNK: ((qz, z^8), (z .. z^7)), 8 elements of Q -> qz z^8 + their polynomial at z."""
        ((qz, z8), zp), q = accs
        out = self.fp.dot(
            [(self.K(qz, B_STATE['qz']), self.K(z8))] + [(self.U(q[k]), self.K(zp[k - 1])) for k in range(1, 8)],
            plus=[self.U(q[0])],
        )
        self.fits(out, B_STATE['qz'], 'qz')
        return self.be.seq(self.topz(q), out.e)

    def q_value(self, q: Any, run: dict[str, W]) -> Term:
        """Q(z) for Q in chunks of 8 elements, by QCHUNK from the top chunk down."""
        be = self.be
        qz = self.fp.const(0).e
        for ch in reversed(q):
            ensure(len(ch) == 8, 'Q is read in chunks of 8 elements')
            zs = [run[f'z{k}'].e for k in range(1, 8)]
            qz = be.call(self.QCHUNK, [[[qz, run['z8'].e], zs], be.subtree(ch) if self.sym else ch])
        return qz

    def challenges(self, h: Any, q: Any, rz: Any) -> list[Term]:
        """r against the hash of the transcript h, and z against the hash of r and Q."""
        be = self.be
        r_hash = self.sha_final(h)
        z_hash = self.sha_final(self.sha_add(self.sha_add(self.sha_init(), [rz[0]]), list(q)))
        if not self.sym:
            ensure(r_hash == rz[0] and z_hash == rz[1], 'challenge')
            return []
        return [be.verify(be.eq256(r_hash, rz[0])), be.verify(be.eq256(z_hash, rz[1]))]

    # one step
    def run_shape(self, commit: bool = True) -> Shape:
        return [wide(len(self.RUN_ANY)), wide(len(RUN_COMMIT))] if commit else wide(len(self.RUN_ANY))

    def core_shape(self, commit: bool = True, last: bool = False) -> Shape:
        core = self.CORE_LAST if last else self.CORE
        return [wide(len(core)), E('', 512, 0)] if commit else wide(len(core))

    def rest_shape(self) -> Shape:
        return wide(len(self.RUN_FIELD)) + wordshape(len(self.ins))

    def state_shape(self, run_rest: bool = True, commit: bool = True, last: bool = False) -> Shape:
        if run_rest:
            return [[self.core_shape(last=last), E('', SHA_CTX_W, 0)], [self.run_shape(), self.rest_shape()]]
        return [self.core_shape(commit), self.run_shape(commit)]

    def step_body(self, kind: str, commit: bool, has_g: bool, last: bool) -> Any:
        """Body of a step function: (((state, run values), leaf), args) -> state; args are the step's line
        constants of delta, after (xB, yB, g_N, g_D) at an addition or (g_N, g_D) at a doubling with
        factors.  With B fixed: its line constants come before delta's, an addition takes (g_N, g_D) only,
        and a step that commits nothing has no leaf."""
        fp, be = self.fp, self.be
        dot, lin, K, U = fp.dot, fp.lin, self.K, self.U
        add = kind == 'A'
        fixed = self.fixed
        has_leaf = commit or not fixed

        def body(accs):
            leaf: Any
            (st, leaf), args = accs if has_leaf else ((accs[0], None), accs[1])
            if fixed:
                aw = leaf[0] + leaf[1] if commit else []
                slope: list[Any] = []
            else:
                aw = leaf[1][0] + leaf[1][1] if commit else []
                slope = list(leaf[0])
            g: Any
            g, data = args if has_g else (None, args)
            run = dict(zip(self.RUN_STEP if commit else self.RUN_ANY, flat(st[1])))
            c: dict[str, Any] = {
                nm: K(w, B_STATE[nm]) for nm, w in zip(self.STATE if commit else self.CORE, flat(st[0]), strict=True)
            }
            c['l'] = [U(w) for w in slope]
            c['dd'] = [U(w) for w in data]
            if commit:
                c['a'] = [U(w) for w in aw]
                c['zp'] = [K(run[f'z{k}']) for k in range(1, 12)]
            for nm in self.RUN_ANY:
                c[nm] = K(run[nm], R2B if nm == 'r2' else KB)
            if add and not fixed:
                c['xq'], c['yq'] = K(g[0]), K(g[1])
                c['gd'] = K(g[2], GB)
            elif has_g:
                c['gd'] = K(g, GB)

            def first(c):
                out = [] if fixed else [dot([(c['l'][1], c['zeta'])], plus=[c['l'][0]])]  # lambda at zeta
                if commit:  # the committed value at z, or its even and odd parts at the last step
                    a, zp = c['a'], c['zp']
                    if last:
                        out.append(dot([(a[k], zp[k - 1]) for k in range(2, 12, 2)], plus=[a[0]]))
                        out.append(dot([(a[k], zp[k - 1]) for k in range(1, 12, 2)]))
                    else:
                        out.append(dot([(a[k], zp[k - 1]) for k in range(1, 12)], plus=[a[0]]))
                return out + ([lin([c['xq']], [c['x']])] if add and not fixed else [])

            def second(c):
                out = []
                if not fixed:
                    lam = c['lam']
                    out.append(
                        dot([(lam, lam), (c['x'], fp.const(-1))], minus=[c['xq']])
                        if add
                        else dot([(lam, lam), (c['x'], fp.const(-2))])
                    )
                return out

            def fixed_line(c, x, xzeta, dd):
                """c4 + c3 x z^2 at zeta, for the line constants dd = (c3, c4) in F_p2"""
                return dot([(c[x], dd[0]), (c[xzeta], dd[1]), (c['zeta'], dd[3])], plus=[dd[2]])

            def evens(c):
                # the even parts of the lines.  The line through the point of B's multiples is
                # lam (X - x) + y, and lam x - y is folded into the products that use it
                if fixed:
                    return [
                        fixed_line(c, 'xpz2', 'xpz2zeta', c['dd'][:4]),
                        fixed_line(c, 'xcz2', 'xcz2zeta', c['dd'][4:]),
                    ]
                return [
                    dot([(c['lam'], lin([c['nxpz2'], c['x']])), (c['y'], fp.const(-1))]),
                    fixed_line(c, 'xcz2', 'xcz2zeta', c['dd']),
                ]

            fv = (['fe', 'fo'] if last else ['fz']) if commit else []
            names1 = ([] if fixed else ['lam']) + fv + (['dx'] if add and not fixed else [])
            names2 = [] if fixed else ['x2']
            steps: list[Any] = []
            if names1:
                steps.append(('push', names1, first))
            drop = ([] if fixed else ['l']) + (['a', 'zp'] if commit else [])
            if drop:
                steps.append(('drop', drop))
            if names2:
                steps.append(('push', names2, second))
            steps.append(('push', ['eb', 'ec'], evens))

            def final(c, _):
                ev, od = [c['eb'], c['ec']], [c['ypz3'], c['ycz3']]
                Lp = dot([(lin([ev[0], od[0]]), lin([ev[1], od[1]]))])
                # a value whose every later product is with a folded value is left as its reduction gives it
                raw = lambda terms, **k: dot(terms, fold=False, **k)
                if add:
                    D2 = raw([(c['D'], c['gd'])])
                else:
                    D2 = raw([(c['D'], c['D'])])
                    if has_g:
                        D2 = raw([(D2, c['gd'])])
                rest = []  # the even sum and the next point
                if not fixed:
                    lam, x, y, x2 = c['lam'], c['x'], c['y'], c['x2']
                    y2 = dot([(lam, lin([x], [x2])), (y, fp.const(-1))])
                    if add:
                        se2 = raw([(c['se'], c['r2']), (lam, c['dx'])], plus=[y], minus=[c['yq']])
                    else:  # 2 lam y - 3 x^2
                        se2 = raw([(c['se'], c['r2']), (lam, lin([y, y])), (x, lin([], [x, x, x]))])
                    rest = [se2, x2, y2]
                if commit:  # D^2 l - f, then D = f
                    fz = [c['fe'], c['fo']] if last else [c['fz']]
                    so2 = raw([(c['so'], c['r2']), (D2, Lp)], minus=fz)
                    outs = [*fz, *rest, so2]
                else:
                    outs = [dot([(D2, Lp)]), *rest]
                for nm, v in zip(self.STATE_LAST if last else self.STATE, outs):
                    self.fits(v, B_STATE[nm], nm)
                return fp.pack([outs[:-1], outs[-1]] if commit else outs)

            new = chain(fp, c, steps, final)  # type: ignore[arg-type]
            return be.seq(self.topz(slope + aw), new) if slope + aw else new

        return body

    def step_value(self, k: int, st: Any, leaf: Any, data: Any = None) -> Any:
        """The state after step k: the step function on the state without self.run_rest (and without so, if
        the step commits nothing), which are put back.  data: the step's line constants, if given (an
        accessor), else constants here."""
        be = self.be
        kind, commit, has_g, _ = key = self.fn_of(k)
        if data is None:
            data = (
                be.words_const([w for x in self.data[k] for w in split(x)])
                if self.sym
                else [split(x) for x in self.data[k]]
            )
        fn = self.steps[key]
        sub = be.subtree if self.sym else (lambda v: v)
        (core, so), h = st[0]
        env = [sub([core, so] if commit else core), sub(st[1][0] if commit else st[1][0][0])]
        if leaf is not None:
            env = [env, leaf]
        run = dict(zip(self.run, flat(st[1])))
        if not has_g:
            out = be.call(fn, [env, data])
        else:
            base = ('cp',) if kind == 'A' else ()  # u times c'^-1 = E(cp) at an addition
            g = self.win_factors(k, run, base) if k in self.prover.plan else run['cp']
            q = [run['XB'], run['YB']] if kind == 'A' and not self.fixed else []
            args = [*q, g] if q else g
            out = be.call(fn, [env, [args, data]])
        if leaf is None:
            h2 = h
        else:
            lf = be.split(leaf, leaf_shape(commit, self.fixed)) if self.sym else leaf
            if self.fixed:
                h2 = self.sha_add(h, [lf[0], lf[1]])
            else:
                h2 = self.sha_add(h, [lf[0]] + ([lf[1][0], lf[1][1]] if commit else []))
        if not commit:
            out = [out, so]
        return be.pack([[out, h2], sub(st[1])]) if self.sym else [[out, h2], st[1]]

    def prod(self, vs: Sequence[W]) -> W:
        """The product of the values, as a balanced tree of products."""
        vs = list(vs)
        while len(vs) > 1:
            vs = [self.fp.dot([(vs[k], vs[k + 1])]) if k + 1 < len(vs) else vs[k] for k in range(0, len(vs), 2)]
        return vs[0]

    def win_factors(self, s: int, run: dict[str, Term], base: Sequence[str]) -> Term:
        """g at step s: base (the name of a run value, or none) times prod (a(z) - z) over the step's
        windows, each a selected from its table by its digit.  Computed in an environment of its own: the inputs, the powers of z, the base."""
        fp, be = self.fp, self.be
        wins = self.prover.plan[s]
        vals: list[Any] = [[Val(run[f'in{i}'], WORD_MAX) for i in self.ins], [self.K(run[f'z{k}']) for k in ZP]]
        if base:
            vals.append([self.K(run[nm], GB) for nm in base])

        def body(acc):
            c = {'in': acc[0], 'zp': acc[1], 'b': acc[2] if base else None}
            zp = be.subtree([v.e for v in c['zp']]) if self.sym else [v.e for v in c['zp']]

            def one(c, win):
                i, lo, width = win
                a = self.cv.select_const(c['in'][self.ins.index(i)], lo, width, self.win_tables[(s, win)])
                return Val(be.call(self.AZ, [a, zp]), 0)

            steps = [('push', ['g'], lambda c: [[one(c, win) for win in wins]])]

            def final(c, _):
                v = self.prod([W(g.e, *self.az_b) for g in c['g']] + ([c['b'][0]] if base else []))
                return fp.pack(self.fits(v, GB, 'window factors'))

            return chain(fp, c, steps, final)  # type: ignore[arg-type]

        return fp.scope(vals, body)

    def loop(self, state0: Any, leaves: Any) -> Any:
        """The state after the steps.  Sym: each step reads its leaf from a witness node of its own."""
        be = self.be
        if not self.sym:
            for k, leaf in enumerate(leaves):
                state0 = self.step_value(k, state0, leaf)
            return state0
        shape = self.state_shape()
        state_w = sum(e.w for e in flat(shape))
        e = state0
        bodies: dict[tuple[str, bool, bool, bool], E] = {}
        for k in range(N_STEPS):
            commit = COMMIT[k]
            w = 512 * leaf_elems(commit, self.fixed)
            dw = 512 * len(self.data[k])
            if not w:  # B fixed and nothing committed: no leaf; the code of the kind, on (state, constants)
                key = self.fn_of(k)
                ensure(k not in self.prover.plan, 'a step with windows commits')
                if key not in bodies:
                    be._push_env(state_w + dw)
                    try:
                        bodies[key] = be.share(self.step_value(k, be._unpack('O', shape), None, be.proj('IH', dw)))
                    finally:
                        be._pop_env()
                consts = be.words_const([w2 for x in self.data[k] for w2 in split(x)])
                e = be.share(be.comp(be.pair(e, consts), bodies[key]))
                continue
            leaf = be.witness(LEAF_NAMES[k], leaf_type(commit, self.fixed), w)
            if k in self.prover.plan:  # a step with windows: its own code
                be._push_env(state_w + w)
                try:
                    body = self.step_value(k, be._unpack('O', shape), be.proj('IH', w))
                finally:
                    be._pop_env()
                e = be.comp(be.pair(e, leaf), body)
            else:  # the code of all steps of a kind, on ((state, leaf), the step's line constants)
                key = self.fn_of(k)
                if key not in bodies:
                    be._push_env(state_w + w + dw)
                    try:
                        bodies[key] = be.share(
                            self.step_value(k, be._unpack('OO', shape), be.proj('OIH', w), be.proj('IH', dw))
                        )
                    finally:
                        be._pop_env()
                consts = be.words_const([w2 for x in self.data[k] for w2 in split(x)])
                e = be.comp(be.pair(be.pair(e, leaf), consts), bodies[key])
            e = be.share(e)
        return e

    # before the loop
    def on_curve(self, c: dict[str, Any]) -> list[Val]:
        """A and C on y^2 = x^3 + 4, B on the twist y^2 = x^3 + 4 (1 + u) (unless it is fixed)."""
        fp = self.fp
        dot, p, four = fp.dot, c['p'], fp.const(4)
        out = []
        for x, y in (p[:2], p[-2:]):
            out.append(fp.zero_check(dot([(y, y), (dot([(x, x)]), x, -1)], minus=[four], fold=False)))
        if self.fixed:
            return out
        (x0, x1), (y0, y1) = (p[2], p[3]), (p[4], p[5])
        s0, s1 = dot([(x0, x0), (x1, x1, -1)]), dot([(x0, x1), (x1, x0)])  # x^2
        out.append(fp.zero_check(dot([(y0, y0), (y1, y1, -1), (s0, x0, -1), (s1, x1)], minus=[four], fold=False)))
        out.append(fp.zero_check(dot([(y0, y1), (y1, y0), (s0, x1, -1), (s1, x0, -1)], minus=[four], fold=False)))
        return out

    def setup(self, inputs: dict[str, Any], pts: Any, ac: Any, rz: Any) -> Term:
        """(((N, D, se, x, y), so), h, run) and the END values.  Checks A, B, C on their curves and the
        elements of the witness, computes the run values, starts u = c'^-1 as N / D, and starts h with
        the public inputs, the points and a_c.  With B fixed the points are A and C, and the state is
        ((N, D), so)."""
        fp, be = self.fp, self.be
        dot, lin, lc, U = fp.dot, fp.lin, fp.lin_const, self.U
        fixed = self.fixed
        zn = lambda k: 'z' if k == 1 else f'z{k}'
        word = lambda w: Val(w, WORD_MAX)
        ctx: dict[str, Any] = {
            'rz': [word(rz[1]), word(rz[0])],
            'p': [U(w) for w in pts],
            'ac': [[U(w) for w in g] for g in ac],
        }
        if inputs['x']:
            ctx['in'] = [word(x.e if isinstance(x, Val) else x) for x in inputs['x']]

        def tau(c):
            top = self.prover.top
            if top is None:
                return be.consts(256, self.tau_table[0]) if self.sym else self.tau_table[0]
            return self.cv.select_const(c['in'][top[0]], top[1], top[2], self.tau_table)

        def at_zeta_conj(c, a0, a1, g):
            """conj(a) g at zeta: a0 (g0 + g1 zeta) + a1 (g1 - g0 zeta)"""
            return dot(
                [(a0, lc([(self.one(), g.c0), (c['zeta'], g.c1)])), (a1, lc([(self.one(), g.c1), (c['zeta'], -g.c0)]))]
            )

        def horner(c, t2):
            """a_c(t) = sum a_k t^2k"""
            a = c['ac'][0] + c['ac'][1]
            acc = a[5]
            for k in range(4, -1, -1):
                acc = dot([(acc, t2)], plus=[a[k]])
            return acc

        def az_of(c, a):
            zp = [c[zn(k)].e for k in ZP]
            return Val(be.call(self.AZ, [a, be.pack(zp) if self.sym else zp]), 0)

        def acz(c):
            a = c['ac'][0] + c['ac'][1]
            return dot([(a[k], c[zn(2 * k)]) for k in range(1, 6)], plus=[a[0]])

        sq = lambda a: lambda c: dot([(c[a], c[a])])
        mu = lambda a, b: lambda c: dot([(c[a], c[b])])
        layer = lambda fs: lambda c: [f(c) for _, f in fs]
        layers = [
            [('z2', sq('z'))],
            [('z3', mu('z2', 'z')), ('z4', sq('z2'))],
            [('z5', mu('z4', 'z')), ('z6', sq('z3')), ('z7', mu('z4', 'z3')), ('z8', sq('z4'))],
            [('z9', mu('z8', 'z')), ('z10', mu('z4', 'z6')), ('z11', mu('z8', 'z3')), ('z12', sq('z6'))],
        ]
        pA = lambda c: c['p'][:2]
        pC = lambda c: c['p'][-2:]
        values: list[tuple[str, Any]] = [
            ('xcz2', lambda c: dot([(pC(c)[0], c['z2'])])),
            ('A1', lambda c: horner(c, dot([(c['t1'], c['t1'])]))),
            ('ypz3', lambda c: dot([(pA(c)[1], c['z3'])])),
            ('ycz3', lambda c: dot([(pC(c)[1], c['z3'])])),
            ('tt', lambda c: az_of(c, tau(c))),
        ]
        if fixed:
            values.append(('xpz2', lambda c: dot([(pA(c)[0], c['z2'])])))
        else:
            values += [
                ('XB', lambda c: dot([(c['p'][3], c['zeta'])], plus=[c['p'][2]])),
                ('YB', lambda c: dot([(c['p'][5], c['zeta'])], plus=[c['p'][4]])),
                ('r4', lambda c: dot([(c['r2'], c['r2'])])),
                ('nxpz2', lambda c: dot([(pA(c)[0], c['z2'], -1)])),
            ]
        by_name = dict(values)
        if fixed:
            order = ['xcz2', 'xpz2', 'A1', 'ypz3', 'ycz3', 'tt']
        else:
            order = ['xcz2', 'XB', 'YB', 'r4', 'A1', 'ypz3', 'ycz3', 'nxpz2', 'tt']
        steps = (
            [
                (
                    'push',
                    ['z', 'r', 'r2'],
                    lambda c: [fp.normalize(fp.from_word(w)) for w in c['rz']] + [self.low_word(c['rz'][1])],
                ),
                ('drop', ['rz']),
                ('check', self.on_curve),
            ]
            + [('push', [n for n, _ in L], layer(L)) for L in layers]
            + [
                (
                    'push',
                    ['zeta', 't1', 'cc'],
                    lambda c: [
                        lin([c['z6']], [self.one()]),
                        lc([(c[zn(k)], g) for k, g in poly.FROB_W]),
                        acz(c),
                    ],
                ),
                ('push', order, layer([(n, by_name[n]) for n in order])),
            ]
        )

        def final(c, checks):
            cp = lin([c['cc'], c['z']])
            atm = W(c['tt'].e, *self.az_b)
            atp = lin([atm, c['z'], c['z']])
            vals = {nm: c[zn(int(nm[1:]))] for nm in self.run if nm[0] == 'z' and nm[1:].isdigit()}
            vals.update({nm: c[nm] for nm in self.run if nm in c and nm not in vals})
            vals.update({f'in{i}': c['in'][i] for i in self.ins})
            vals.update(xcz2zeta=dot([(c['xcz2'], c['zeta'])]), cp=cp)
            if fixed:
                vals.update(xpz2zeta=dot([(c['xpz2'], c['zeta'])]))
            run = []
            for nm in self.run:
                v = vals[nm]
                if not nm.startswith('in'):
                    b = GB if nm == 'cp' else KB
                    if v.b0 > b[0] or v.b1 > b[1]:  # a sum: reduced once here, for the bounds of every step
                        v = fp.normalize(v)
                    self.fits(v, b, f'run value {nm}')
                run.append(v)
            # u = E(D) = c'^-1 for D = cp; with a variable B the even sum and the point (B at zeta); the odd sum
            start = [vals['cp'] if vals['cp'].b0 <= GB[0] else fp.normalize(cp)]
            start += ([] if fixed else [fp.const(0), c['XB'], c['YB']]) + [fp.const(0)]
            for nm, v in zip(self.STATE, start, strict=True):
                self.fits(v, B_STATE[nm], f'initial bound: {nm}')
            start = [start[:-1], start[-1]]
            # the last relation N pn - D pd: pi(c'^-1) / tau, numerator and denominator
            endv = {nm: c[zn(int(nm[1:]))] for nm in self.END if nm[0] == 'z' and nm[1:].isdigit()}
            # N pn + D npd for N = fe - fo, D = fe + fo: fe (pn + npd) + fo (npd - pn)
            pn, npd = (lin([c['A1']], [c['t1']]), atm), (lin([c['A1'], c['t1']]), atp, -1)
            endv['pe'] = dot([pn, npd])
            endv['po'] = dot([npd, (*pn, -1)])
            if not fixed:
                xe, ye = ref.PSI_X, -ref.PSI_Y
                endv.update(r4=c['r4'], r=c['r'])
                endv['XE'] = at_zeta_conj(c, c['p'][2], c['p'][3], xe)
                endv['YE'] = at_zeta_conj(c, c['p'][4], c['p'][5], ye)
            end = [endv[nm] for nm in self.END]
            for nm, v in zip(self.END, end, strict=True):
                self.fits(v, KB, f'end value {nm}')
            n_any, n_step = len(self.RUN_ANY), len(self.RUN_STEP)
            run = [[run[:n_any], run[n_any:n_step]], run[n_step:]]
            return be.seq(be.checks([ch.e for ch in checks]), be.pack([fp.pack([start, run]), fp.pack(end)]))

        out = chain(fp, ctx, steps, final)  # type: ignore[arg-type]
        h = self.sha_add(self.sha_init(), list(inputs['words']) + [pts])
        h = self.sha_add(h, [ac[0], ac[1]])
        return be.seq(self.topz(list(pts) + ac[0] + ac[1]), self._with_h(out, h))

    # before the loop
    def _with_h(self, out: Any, h: Any) -> Any:
        """((start, run), end) and h -> ((start, h, run), end)"""
        be = self.be
        if not self.sym:
            (start, run), end = out
            return [[[start, h], run], end]
        shape = [[[self.core_shape(), [self.run_shape(), self.rest_shape()]], wide(len(self.END))], E('', SHA_CTX_W, 0)]
        return be.with_env(
            be.pair(out, h),
            shape,
            lambda a: be.pack([[[be.subtree(a[0][0][0]), a[1]], be.subtree(a[0][0][1])], be.subtree(a[0][1])]),
        )

    # after the loop
    def final(self, state: Any, end: Any, q: Any, rz: Any) -> Term:
        """The last three relations, S(z) = z Q'(z^2) M(z), and r, z against the two hashes."""
        fp, be = self.fp, self.be
        dot, lin, K = fp.dot, fp.lin, self.K
        (st, h), run = state
        runv = {
            nm: K(w, GB if nm == 'cp' else R2B if nm == 'r2' else KB)
            for nm, w in zip(self.run, flat(run))
            if not nm.startswith('in')
        }
        runv.update({nm: K(w) for nm, w in zip(self.END, end)})
        ensure(len(q) * 8 == self.prover.n_q, 'the chunks of Q')
        qz = self.q_value(q, runv)
        c: dict[str, Any] = {nm: K(w, B_STATE[nm]) for nm, w in zip(self.STATE_LAST, flat(st), strict=True)}
        c['qz'] = K(qz, B_STATE['qz'])
        c.update({nm: runv[nm] for nm in (*self.END, 'r2', 'z6')})

        def s_at_z(c):
            last = [(c['so'], c['r2']), (c['fe'], c['pe']), (c['fo'], c['po'])]
            if self.fixed:  # the sum of the committed values' relations with the last one: there is no other
                return dot(last)
            # the slopes' sum with the two relations of the G2 check, the other with the last relation
            se = dot([(c['se'], c['r4']), (c['x'], c['r2']), (c['XE'], c['r2'], -1)], plus=[c['y']], minus=[c['YE']])
            return dot([*last, (se, c['r'])])

        def minus_m(c):  # -M(z) = 2 z^6 - z^12 - 2
            return lin([c['z6'], c['z6']], [c['z12'], fp.const(2)])

        steps = [('let', ['s', 'nzm'], lambda c: [s_at_z(c), minus_m(c)], [*self.STATE_LAST, *self.END, 'r2', 'z6'])]

        def check(c, _):
            return fp.zero_check(dot([(c['qz'], c['nzm'])], plus=[c['s']], fold=False)).e

        identity = chain(fp, c, steps, check)  # type: ignore[arg-type]
        hashes = self.challenges(h, q, rz)
        return be.checks([identity, *hashes]) if self.sym else 0

    def program(self, inputs: dict[str, Any], pts: Any, ac: Any, rz: Any, leaves: Any = None, q: Any = None) -> Term:
        """The whole check.  inputs: {'x': the public inputs (accessors or Vals), 'words': their words for the
        transcript}; pts, ac, rz as in witness_shape().  Sym: a unit-typed E over the environment, which
        reads the leaves and Q from witness nodes of their own; Num: runs the checks."""
        be = self.be
        s0 = self.setup(inputs, pts, ac, rz)
        if not self.sym:
            st0, end = s0
            return self.final(self.loop(st0, leaves), end, q, rz)
        n_q = self.prover.n_q
        qshape: Any = [wide(8) for _ in range(n_q // 8)]
        qshape = qshape[0] if len(qshape) == 1 else qshape
        parts: dict[str, int] = {}

        def body(a):
            (st0, end), rza = a
            st = self.loop(be.subtree(st0), None)
            qa = be.witness(Q_NAME, q_type(n_q), 512 * n_q)
            out = be.with_env(
                be.pack([st, be.subtree(end), qa, be.subtree(rza)]),
                [self.state_shape(last=True), wide(len(self.END)), qshape, wordshape(2)],
                lambda a: self.final(a[0], a[1], [a[2]] if n_q == 8 else a[2], a[3]),
            )
            parts.update(loop=st.c, final=out.c - st.c)
            return out

        out = be.with_env(
            be.pack([s0, be.subtree(rz)]), [[self.state_shape(), wide(len(self.END))], wordshape(2)], body
        )
        self.parts = {'setup': s0.c, **parts}
        return out


# ---------------------------------------------------------------------------------------------------
# The witness of the check: ((points, a_c), (r, z)) in the program's witness, and witness nodes of their
# own for each step's leaf and for Q.  The numeric backend takes all of it as one value (witness_num).
LEAF_NAMES = [f'wl{k}' for k in range(N_STEPS)]
Q_NAME = 'wq'


def leaf_shape(commit: bool, fixed: bool = False) -> Shape | None:
    """(lambda, f): f (8 + 4 elements) if committed.  With B fixed: f alone, or no leaf (None)."""
    if fixed:
        return [wide(8), wide(4)] if commit else None
    return [wide(2)] + ([[wide(8), wide(4)]] if commit else [])


def _T(n: int) -> str:
    return Tbalanced(['2^512'] * n)


def leaf_type(commit: bool, fixed: bool = False) -> str:
    if fixed:
        return f'({_T(8)} * {_T(4)})'
    return Tbalanced([_T(2)] + ([f'({_T(8)} * {_T(4)})'] if commit else []))


def q_type(n_q: int) -> str:
    return Tbalanced([_T(8)] * (n_q // 8))


def witness_shape(fixed: bool = False) -> Shape:
    """The check's part of w_in: ((points, a_c), (r, z)).  fixed: B is a fixed point, the points are two."""
    return [[wide(4 if fixed else 8), [wide(4), wide(2)]], wordshape(2)]


def witness_type(fixed: bool = False) -> str:
    return f'(({_T(4 if fixed else 8)} * ({_T(4)} * {_T(2)})) * (2^256 * 2^256))'


def witness_bits(fixed: bool = False) -> int:
    return 512 * ((4 if fixed else 8) + 6) + 256 * 2


def _split(w: dict[str, Any]) -> tuple[Any, Any, Any, Any]:
    fixed = w.get('fixed', False)

    def leaf(k, lf):
        if fixed:
            return [lf[:8], lf[8:12]] if COMMIT[k] else None
        return [lf[:2]] + ([[lf[2:10], lf[10:14]]] if COMMIT[k] else [])

    qs = [w['q'][i : i + 8] for i in range(0, len(w['q']), 8)]
    return w['points'], [w['ac'][:4], w['ac'][4:]], [leaf(k, lf) for k, lf in enumerate(w['leaves'])], qs


def _num(v: Any) -> Any:
    if v is None:
        return None
    return [_num(x) for x in v] if isinstance(v, list) else split(v)


def witness_num(w: dict[str, Any]) -> list[Any]:
    """The witness as the nested value the numeric backend takes: ((points, a_c), ((r, z), (leaves, Q)))."""
    pts, ac, leaves, qs = _split(w)
    return [[_num(pts), _num(ac)], [[w['r'], w['z']], [_num(leaves), _num(qs)]]]


def _el(x: int) -> WSpec:
    x0, x1 = split(x)
    return wv(512, (x0 << 256) | x1)


def witness_value(w: dict[str, Any]) -> WSpec:
    """The part of the program's witness as a harness value spec."""
    pts, ac, _, _ = _split(w)
    W_ = lambda xs: wbalanced([_el(x) for x in xs])
    return wpair(wpair(W_(pts), wpair(W_(ac[0]), W_(ac[1]))), wpair(wv(256, w['r']), wv(256, w['z'])))


def witness_nodes(w: dict[str, Any]) -> dict[str, WSpec]:
    """The values of the witness nodes of their own, by name (a step without a leaf has none)."""
    _, _, leaves, qs = _split(w)
    W_ = lambda xs: wbalanced([_el(x) for x in xs])
    if w.get('fixed', False):
        leaf = lambda lf: wpair(W_(lf[0]), W_(lf[1]))
    else:
        leaf = lambda lf: balanced([W_(lf[0])] + [wpair(W_(x[0]), W_(x[1])) for x in lf[1:]], wpair)
    out = {nm: leaf(lf) for nm, lf in zip(LEAF_NAMES, leaves) if lf is not None}
    out[Q_NAME] = wbalanced([W_(x) for x in qs])
    return out
