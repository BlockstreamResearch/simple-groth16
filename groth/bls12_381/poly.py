"""F_p12 of BLS12-381 as one extension of degree 12: F_p[w] / (w^12 - 2 w^6 + 2).

The tower of ref.py has u^2 = -1, v^3 = 1 + u, w^2 = v.  So w^6 = 1 + u, and u = w^6 - 1 satisfies
u^2 + 1 = 0, which is M(w) = w^12 - 2 w^6 + 2 = 0.  An element is a polynomial of degree at most 11 in w
with F_p coefficients; F_p2 sits inside as the polynomials a0 + a1 (w^6 - 1) (`phi`).

Polynomials are lists of ints mod p, lowest degree first.  Plain Python: the prover uses it, and the
generator uses it for constants.
"""

from __future__ import annotations

from collections.abc import Sequence

from . import ref

Poly = list[int]  # coefficients mod p, lowest degree first

P = ref.P
M = [2] + [0] * 5 + [P - 2] + [0] * 5 + [1]  # w^12 - 2 w^6 + 2


def trim(a: Sequence[int]) -> Poly:
    a = [x % P for x in a]
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


def add(a: Sequence[int], b: Sequence[int]) -> Poly:
    n = max(len(a), len(b))
    return trim([(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)])


def neg(a: Sequence[int]) -> Poly:
    return trim([-x for x in a])


def sub(a: Sequence[int], b: Sequence[int]) -> Poly:
    return add(a, neg(b))


def scale(a: Sequence[int], k: int) -> Poly:
    return trim([x * k for x in a])


def mul(a: Sequence[int], b: Sequence[int]) -> Poly:
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] += x * y
    return trim(out)


def divmod_m(a: Sequence[int]) -> tuple[Poly, Poly]:
    """(q, r) with a = q M + r, deg r < 12."""
    a = [x % P for x in a] + [0] * max(0, 12 - len(a))
    q = [0] * max(1, len(a) - 12)
    for k in range(len(a) - 1, 11, -1):
        c = a[k]
        if c:
            q[k - 12] = c
            a[k] = 0
            a[k - 6] = (a[k - 6] + 2 * c) % P
            a[k - 12] = (a[k - 12] - 2 * c) % P
    return trim(q), a[:12]


def reduce(a: Sequence[int]) -> Poly:
    return divmod_m(a)[1]


def evaluate(a: Sequence[int], z: int) -> int:
    acc = 0
    for x in reversed(a):
        acc = (acc * z + x) % P
    return acc


def const(c: int) -> Poly:
    return [c % P]


X = [0, 1]


def phi(a: ref.Fp2 | int) -> Poly:
    """The F_p2 element a = a0 + a1 u as the polynomial a0 + a1 (w^6 - 1)."""
    a = ref._fp2(a)
    return trim([a.c0 - a.c1, 0, 0, 0, 0, 0, a.c1])


def from_tower(f: ref.Fp12) -> Poly:
    """A ref.Fp12 as its 12 coefficients in w.  The tower basis element u^a v^b w^c is
    (w^6 - 1)^a w^(2b + c)."""
    out = [0] * 12
    for c, c6 in enumerate((f.c0, f.c1)):
        for b, c2 in enumerate((c6.c0, c6.c1, c6.c2)):
            k = 2 * b + c
            out[k] += c2.c0 - c2.c1
            out[k + 6] += c2.c1
    return [x % P for x in out]


def to_tower(d: Sequence[int]) -> ref.Fp12:
    d = list(d) + [0] * (12 - len(d))
    c2s = [ref.Fp2(d[k] + d[k + 6], d[k + 6]) for k in range(6)]
    # index k = 2b + c
    return ref.Fp12(ref.Fp6(c2s[0], c2s[2], c2s[4]), ref.Fp6(c2s[1], c2s[3], c2s[5]))


# pi(w) = w^p = t_1, the (power, coefficient) of its terms: t_1 = a w + b w^7
FROB_W = [(k, g) for k, g in enumerate(from_tower(to_tower([0, 1]).frobenius(1))) if g]
