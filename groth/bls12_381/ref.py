"""Plain-Python BLS12-381: the tower Fp < Fp2 < Fp6 < Fp12, G1 and G2, the ate pairing, the residue
witness, Groth16 verification.  This is the reference the BLS12-381 generator is tested against; it is
itself checked against py_ecc (tests/test_bls12_381_ref.py).

    x  = -0xd201000000010000
    p  = (x - 1)^2 (x^4 - x^2 + 1) / 3 + x      base field, 381 bits
    r  = x^4 - x^2 + 1                          group order, 255 bits
    E  : y^2 = x^3 + 4                 over Fp       (G1 = E(Fp)[r], cofactor (x - 1)^2 / 3)
    E' : y^2 = x^3 + 4 (1 + u)         over Fp2      (G2 = E'(Fp2)[r], M-type twist)
    Fp2 = Fp[u]/(u^2 + 1), Fp6 = Fp2[v]/(v^3 - (1 + u)), Fp12 = Fp6[w]/(w^2 - v)

The loop of the ate pairing runs over |x|; x is negative, so the pairing is the final exponentiation of
the conjugate of the Miller value.
"""

from __future__ import annotations

import random
from collections.abc import Sequence
from typing import Any, overload

X = -0xD201000000010000
X_ABS = -X
R = X**4 - X**2 + 1
P = (X - 1) ** 2 * R // 3 + X
assert int('1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab', 16) == P
assert R == 0x73EDA753299D7D483339D80809A1D80553BDA402FFFE5BFEFFFFFFFF00000001
H1 = (X - 1) ** 2 // 3  # the cofactor of G1: #E(Fp) = H1 R = p - x
ATE_BITS = bin(X_ABS)[2:]  # the loop's bits, most significant first: 64 of them, 6 set


# Fp2
class Fp2:
    __slots__ = ('c0', 'c1')

    def __init__(self, c0: int, c1: int = 0) -> None:
        self.c0 = c0 % P
        self.c1 = c1 % P

    def __eq__(self, o: object) -> bool:
        if not isinstance(o, (Fp2, int)):
            return NotImplemented
        o = _fp2(o)
        return self.c0 == o.c0 and self.c1 == o.c1

    def __hash__(self) -> int:
        return hash((self.c0, self.c1))

    def __repr__(self) -> str:
        return f'Fp2({self.c0}, {self.c1})'

    def __add__(self, o: Fp2 | int) -> Fp2:
        o = _fp2(o)
        return Fp2(self.c0 + o.c0, self.c1 + o.c1)

    def __sub__(self, o: Fp2 | int) -> Fp2:
        o = _fp2(o)
        return Fp2(self.c0 - o.c0, self.c1 - o.c1)

    def __neg__(self) -> Fp2:
        return Fp2(-self.c0, -self.c1)

    __radd__ = __add__

    def __mul__(self, o: Fp2 | int) -> Fp2:
        if isinstance(o, int):
            return Fp2(self.c0 * o, self.c1 * o)
        o = _fp2(o)
        return Fp2(self.c0 * o.c0 - self.c1 * o.c1, self.c0 * o.c1 + self.c1 * o.c0)

    __rmul__ = __mul__

    def square(self) -> Fp2:
        return Fp2((self.c0 + self.c1) * (self.c0 - self.c1), 2 * self.c0 * self.c1)

    def conj(self) -> Fp2:
        return Fp2(self.c0, -self.c1)

    def mul_by_xi(self) -> Fp2:
        """Multiply by xi = 1 + u."""
        return Fp2(self.c0 - self.c1, self.c0 + self.c1)

    def inv(self) -> Fp2:
        t = pow(self.c0 * self.c0 + self.c1 * self.c1, P - 2, P)
        return Fp2(self.c0 * t, -self.c1 * t)

    def __pow__(self, e: int) -> Fp2:
        r, b = Fp2(1), self
        while e:
            if e & 1:
                r = r * b
            b = b.square()
            e >>= 1
        return r

    def is_zero(self) -> bool:
        return self.c0 == 0 and self.c1 == 0

    def sqrt(self) -> Fp2 | None:
        """A square root, or None (p = 3 mod 4: Adj and Rodriguez-Henriquez, algorithm 9)."""
        a1 = self ** ((P - 3) // 4)
        alpha = a1 * a1 * self
        if (alpha**P) * alpha == Fp2(-1):
            return None
        x0 = a1 * self
        x = Fp2(0, 1) * x0 if alpha == Fp2(-1) else (Fp2(1) + alpha) ** ((P - 1) // 2) * x0
        return x if x.square() == self else None


def _fp2(o: Fp2 | int) -> Fp2:
    return o if isinstance(o, Fp2) else Fp2(o)


XI = Fp2(1, 1)
XI_INV = XI.inv()
TWIST_B = XI * 4  # b' = 4 xi


# Fp6 = Fp2[v]/(v^3 - xi)
class Fp6:
    __slots__ = ('c0', 'c1', 'c2')

    def __init__(self, c0: Fp2 | int, c1: Fp2 | int | None = None, c2: Fp2 | int | None = None) -> None:
        self.c0 = _fp2(c0)
        self.c1 = Fp2(0) if c1 is None else _fp2(c1)
        self.c2 = Fp2(0) if c2 is None else _fp2(c2)

    def __eq__(self, o: object) -> bool:
        return isinstance(o, Fp6) and self.c0 == o.c0 and self.c1 == o.c1 and self.c2 == o.c2

    def __repr__(self) -> str:
        return f'Fp6({self.c0}, {self.c1}, {self.c2})'

    def __add__(self, o: Fp6) -> Fp6:
        return Fp6(self.c0 + o.c0, self.c1 + o.c1, self.c2 + o.c2)

    def __sub__(self, o: Fp6) -> Fp6:
        return Fp6(self.c0 - o.c0, self.c1 - o.c1, self.c2 - o.c2)

    def __neg__(self) -> Fp6:
        return Fp6(-self.c0, -self.c1, -self.c2)

    def __mul__(self, o: Fp6 | Fp2) -> Fp6:
        if isinstance(o, Fp2):
            return Fp6(self.c0 * o, self.c1 * o, self.c2 * o)
        a0, a1, a2 = self.c0, self.c1, self.c2
        b0, b1, b2 = o.c0, o.c1, o.c2
        t0, t1, t2 = a0 * b0, a1 * b1, a2 * b2
        c0 = ((a1 + a2) * (b1 + b2) - t1 - t2).mul_by_xi() + t0
        c1 = (a0 + a1) * (b0 + b1) - t0 - t1 + t2.mul_by_xi()
        c2 = (a0 + a2) * (b0 + b2) - t0 - t2 + t1
        return Fp6(c0, c1, c2)

    def square(self) -> Fp6:
        return self * self

    def mul_by_v(self) -> Fp6:
        """Multiply by v: (c0, c1, c2) -> (xi c2, c0, c1)."""
        return Fp6(self.c2.mul_by_xi(), self.c0, self.c1)

    def inv(self) -> Fp6:
        a0, a1, a2 = self.c0, self.c1, self.c2
        t0 = a0.square() - (a1 * a2).mul_by_xi()
        t1 = a2.square().mul_by_xi() - a0 * a1
        t2 = a1.square() - a0 * a2
        d = (a0 * t0 + (a2 * t1 + a1 * t2).mul_by_xi()).inv()
        return Fp6(t0 * d, t1 * d, t2 * d)

    def is_zero(self) -> bool:
        return self.c0.is_zero() and self.c1.is_zero() and self.c2.is_zero()


# Fp12 = Fp6[w]/(w^2 - v).  Frobenius constants gamma_{1,i} = xi^{i (p-1)/6}
FROB1 = [XI ** (i * (P - 1) // 6) for i in range(6)]
FROB2 = [FROB1[i] * FROB1[i].conj() for i in range(6)]  # xi^{i (p^2-1)/6}
FROB3 = [FROB2[i] * FROB1[i] for i in range(6)]  # xi^{i (p^3-1)/6}
for _g in FROB2:
    assert _g.c1 == 0


class Fp12:
    __slots__ = ('c0', 'c1')

    def __init__(self, c0: Fp6 | Fp2 | int, c1: Fp6 | None = None) -> None:
        self.c0 = c0 if isinstance(c0, Fp6) else Fp6(c0)
        self.c1 = Fp6(0) if c1 is None else c1

    @staticmethod
    def one() -> Fp12:
        return Fp12(Fp6(1))

    def __eq__(self, o: object) -> bool:
        return isinstance(o, Fp12) and self.c0 == o.c0 and self.c1 == o.c1

    def __repr__(self) -> str:
        return f'Fp12({self.c0}, {self.c1})'

    def __add__(self, o: Fp12) -> Fp12:
        return Fp12(self.c0 + o.c0, self.c1 + o.c1)

    def __sub__(self, o: Fp12) -> Fp12:
        return Fp12(self.c0 - o.c0, self.c1 - o.c1)

    def __mul__(self, o: Fp12) -> Fp12:
        a0, a1, b0, b1 = self.c0, self.c1, o.c0, o.c1
        t0, t1 = a0 * b0, a1 * b1
        return Fp12(t0 + t1.mul_by_v(), (a0 + a1) * (b0 + b1) - t0 - t1)

    def square(self) -> Fp12:
        a0, a1 = self.c0, self.c1
        t0 = a0 * a1
        c0 = (a0 + a1) * (a0 + a1.mul_by_v()) - t0 - t0.mul_by_v()
        return Fp12(c0, t0 + t0)

    def conj(self) -> Fp12:
        return Fp12(self.c0, -self.c1)

    def inv(self) -> Fp12:
        t = (self.c0.square() - self.c1.square().mul_by_v()).inv()
        return Fp12(self.c0 * t, -(self.c1 * t))

    def frobenius(self, n: int = 1) -> Fp12:
        """x -> x^(p^n), n in {1, 2, 3}"""
        g = {1: FROB1, 2: FROB2, 3: FROB3}[n]
        cj = (lambda a: a.conj()) if n % 2 else (lambda a: a)
        c0 = Fp6(cj(self.c0.c0), cj(self.c0.c1) * g[2], cj(self.c0.c2) * g[4])
        c1 = Fp6(cj(self.c1.c0) * g[1], cj(self.c1.c1) * g[3], cj(self.c1.c2) * g[5])
        return Fp12(c0, c1)

    def __pow__(self, e: int) -> Fp12:
        r, b = Fp12.one(), self
        while e:
            if e & 1:
                r = r * b
            b = b.square()
            e >>= 1
        return r

    def is_one(self) -> bool:
        return self == Fp12.one()


G1Point = tuple[int, int]  # affine; None is the point at infinity
G2Point = tuple[Fp2, Fp2]


# G1 over Fp
def g1_on_curve(x: int, y: int) -> bool:
    return (y * y - x * x * x - 4) % P == 0


@overload
def g1_neg(pt: G1Point) -> G1Point: ...
@overload
def g1_neg(pt: None) -> None: ...
def g1_neg(pt: G1Point | None) -> G1Point | None:
    return None if pt is None else (pt[0], (-pt[1]) % P)


def g1_add(a: G1Point | None, b: G1Point | None) -> G1Point | None:
    """Affine addition; points are (x, y), None is the point at infinity."""
    if a is None:
        return b
    if b is None:
        return a
    x1, y1 = a
    x2, y2 = b
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        l = 3 * x1 * x1 * pow(2 * y1, P - 2, P) % P
    else:
        l = (y2 - y1) * pow(x2 - x1, P - 2, P) % P
    x3 = (l * l - x1 - x2) % P
    return (x3, (l * (x1 - x3) - y1) % P)


def g1_mul_unreduced(pt: G1Point | None, k: int) -> G1Point | None:
    """[k] pt for any point of E(Fp)."""
    r = None
    for bit in bin(k)[2:]:
        r = g1_add(r, r)
        if bit == '1':
            r = g1_add(r, pt)
    return r


def g1_mul(pt: G1Point | None, k: int) -> G1Point | None:
    """[k] pt for pt in G1 (k is reduced mod r)."""
    return g1_mul_unreduced(pt, k % R)


def g1_in_subgroup(pt: G1Point | None) -> bool:
    return pt is not None and g1_mul_unreduced(pt, R) is None


G1_GEN = (
    int('17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb', 16),
    int('08b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1', 16),
)
assert g1_on_curve(*G1_GEN)


# G2 over Fp2 (affine)
def g2_on_curve(x: Fp2, y: Fp2) -> bool:
    return y.square() == x.square() * x + TWIST_B


@overload
def g2_neg(pt: G2Point) -> G2Point: ...
@overload
def g2_neg(pt: None) -> None: ...
def g2_neg(pt: G2Point | None) -> G2Point | None:
    return None if pt is None else (pt[0], -pt[1])


def g2_add(a: G2Point | None, b: G2Point | None) -> G2Point | None:
    if a is None:
        return b
    if b is None:
        return a
    x1, y1 = a
    x2, y2 = b
    if x1 == x2:
        if (y1 + y2).is_zero():
            return None
        l = x1.square() * 3 * (y1 + y1).inv()
    else:
        l = (y2 - y1) * (x2 - x1).inv()
    x3 = l.square() - x1 - x2
    return (x3, l * (x1 - x3) - y1)


def g2_mul_unreduced(pt: G2Point | None, k: int) -> G2Point | None:
    """[k] pt for any point of the twist."""
    r = None
    for bit in bin(k)[2:]:
        r = g2_add(r, r)
        if bit == '1':
            r = g2_add(r, pt)
    return r


def g2_mul(pt: G2Point | None, k: int) -> G2Point | None:
    """[k] pt for pt in G2 (k is reduced mod r, so not for points outside G2)"""
    return g2_mul_unreduced(pt, k % R)


def g2_random_point(rng: random.Random) -> G2Point:
    """A random point of E'(Fp2); almost surely not in G2."""
    while True:
        x = Fp2(rng.randrange(P), rng.randrange(P))
        y = (x.square() * x + TWIST_B).sqrt()
        if y is not None:
            return (x, y)


def g2_in_subgroup(pt: G2Point | None) -> bool:
    """pt is in G2, the order-r subgroup of E'(Fp2)."""
    return pt is not None and g2_mul_unreduced(pt, R) is None


G2_GEN = (
    Fp2(
        int('024aa2b2f08f0a91260805272dc51051c6e47ad4fa403b02b4510b647ae3d1770bac0326a805bbefd48056c8c121bdb8', 16),
        int('13e02b6052719f607dacd3a088274f65596bd0d09920b61ab5da61bbdc7f5049334cf11213945d57e5ac7d055d042b7e', 16),
    ),
    Fp2(
        int('0ce5d527727d6e118cc9cdc6da2e351aadfd9baa8cbdd3a76d429a695160d12c923ac9cc3baca289e193548608b82801', 16),
        int('0606c4a02ea734cc32acd2b02bc28b99cb3e287e85a763af267492ab572e99ab3f370d275cec1da1aaa9075ff05f79be', 16),
    ),
)
assert g2_on_curve(*G2_GEN)


def g2_frobenius(pt: G2Point) -> G2Point:
    """The p-power Frobenius through the twist (psi).  For an M-type twist the point (x, y) of E' is
    (x / w^2, y / w^3) on E, so psi(x, y) = (conj(x) / gamma_{1,2}, conj(y) / gamma_{1,3})."""
    x, y = pt
    return (x.conj() * PSI_X, y.conj() * PSI_Y)


PSI_X, PSI_Y = FROB1[2].inv(), FROB1[3].inv()


# The affine Miller loop.  The slope lambda of each step is a prover hint.  The line through T with slope
# lambda on the twist, evaluated at P = (xP, yP), is
#     yP - lambda xP w^-1 + (lambda xT - yT) w^-3
# (`affine_line`).  The program uses it times w^3 (`scaled_line`): yP w^3 + c3 xP w^2 + c4 with c3 =
# -lambda and c4 = lambda xT - yT.  A step has two lines, so its two factors w^3 make xi, an element of
# Fp2, which the final exponentiation kills.
def affine_double_slope(T: G2Point) -> Fp2:
    x, y = T
    return x.square() * 3 * (y + y).inv()


def affine_add_slope(T: G2Point, Q: G2Point) -> Fp2:
    return (Q[1] - T[1]) * (Q[0] - T[0]).inv()


def affine_step(T: G2Point, lam: Fp2, Q: G2Point | None = None) -> tuple[G2Point, tuple[Fp2, Fp2]]:
    """Doubling (Q None) or addition with slope lam: (T', (c3, c4)) with c3 = -lam (the factor of xP)
    and c4 = lam xT - yT."""
    x, y = T
    if Q is None:
        assert lam * (y + y) == x.square() * 3
        x2 = lam.square() - x - x
    else:
        assert Q[0] != x
        assert lam * (Q[0] - x) == Q[1] - y
        x2 = lam.square() - x - Q[0]
    y2 = lam * (x - x2) - y
    return (x2, y2), (-lam, lam * x - y)


def affine_line(coeffs: tuple[Fp2, Fp2], Pt: G1Point) -> Fp12:
    """yP + c3 xP w^-1 + c4 w^-3, with w^-1 = v^2 w / xi and w^-3 = v w / xi."""
    c3, c4 = coeffs
    xP, yP = Pt
    return Fp12(Fp6(yP), Fp6(0, c4 * XI_INV, c3 * xP * XI_INV))


def scaled_line(coeffs: tuple[Fp2, Fp2], Pt: G1Point) -> Fp12:
    """The line times w^3: yP w^3 + c3 xP w^2 + c4 = (c4 + c3 xP v) + (yP v) w."""
    c3, c4 = coeffs
    xP, yP = Pt
    return Fp12(Fp6(c4, c3 * xP), Fp6(0, yP))


def multi_miller_loop(pairs: Sequence[tuple[G1Point, G2Point]], hints: list[list[Fp2]] | None = None) -> Fp12:
    """prod_i f_{|x|,Q_i}(P_i) with affine steps; the pairs run in lockstep, one squaring per iteration.
    If `hints` is a list, it receives the slopes of every step of each pair, in loop order."""
    f = Fp12.one()
    Ts = [Q for _, Q in pairs]
    per_pair: list[list[Fp2]] = [[] for _ in pairs]
    for bit in ATE_BITS[1:]:
        f = f.square()
        for k, (Pt, Q) in enumerate(pairs):
            lam = affine_double_slope(Ts[k])
            per_pair[k].append(lam)
            Ts[k], l = affine_step(Ts[k], lam)
            f = f * affine_line(l, Pt)
            if bit == '1':
                lam = affine_add_slope(Ts[k], Q)
                per_pair[k].append(lam)
                Ts[k], l = affine_step(Ts[k], lam, Q)
                f = f * affine_line(l, Pt)
    if hints is not None:
        hints.extend(per_pair)
    return f


def miller_loop(Pt: G1Point, Q: G2Point) -> Fp12:
    return multi_miller_loop([(Pt, Q)])


HARD = (P**4 - P**2 + 1) // R


def final_exponentiation(f: Fp12) -> Fp12:
    # easy part: f^((p^6 - 1)(p^2 + 1))
    f = f.conj() * f.inv()
    f = f.frobenius(2) * f
    # hard part: a plain exponentiation (the program uses the residue witness)
    return f**HARD


def multi_pairing(pairs: Sequence[tuple[G1Point, G2Point]]) -> Fp12:
    """prod e(P_i, Q_i) with one final exponentiation; x < 0, so the Miller value is conjugated."""
    return final_exponentiation(multi_miller_loop(pairs).conj())


def pairing(Pt: G1Point, Q: G2Point) -> Fp12:
    return multi_pairing([(Pt, Q)])


# Residue witness (Novakovic and Eagen, "On Proving Pairings", 2024), in the torus.  Let LAMBDA = p - x =
# p + |x|, a multiple of r (LAMBDA = H1 r), and h = (p^12 - 1) / r.  E(f) = f^(p^6 - 1) lies in the torus
# T2, cyclic of order p^6 + 1, and f^h = E(f)^((p^6 + 1) / r).  So f^h = 1 iff E(f) lies in the subgroup of
# order N2 = (p^6 + 1) / r, and LAMBDA is prime to N2 (gcd(H1, p^6 + 1) = 1 and r^2 does not divide
# p^6 + 1), so then E(f) = c^LAMBDA for exactly one c of that subgroup.  No root of unity is needed.
LAMBDA = P - X
H = (P**12 - 1) // R
N2 = (P**6 + 1) // R
assert LAMBDA == H1 * R and (P**6 + 1) % R == 0
assert pow(LAMBDA, 1, N2) != 0 and __import__('math').gcd(LAMBDA, N2) == 1
LAMBDA_INV = pow(LAMBDA, -1, N2)


def easy(f: Fp12) -> Fp12:
    """E(f) = f^(p^6 - 1) = conj(f) / f, in the torus T2: E(f) conj(E(f)) = 1."""
    return f.conj() * f.inv()


def residue_witness(f: Fp12) -> Fp12 | None:
    """c in T2 with E(f) = c^LAMBDA; None if f^h != 1."""
    u = easy(f)
    if not (u**N2).is_one():
        return None
    c = u**LAMBDA_INV
    assert c**LAMBDA == u
    return c


def residue_check(f: Fp12, c: Fp12) -> bool:
    """The program's form of E(f) = c^LAMBDA: E(f) c^-|x| pi(c^-1) = 1."""
    ci = c.conj()  # the inverse, in T2
    return (easy(f) * ci**X_ABS * ci.frobenius(1)).is_one()


# Groth16
def groth16_verify(
    vk: dict[str, Any], proof: tuple[G1Point | None, G2Point, G1Point | None], public_inputs: Sequence[int]
) -> bool:
    """Groth16 verification: e(A, B) = e(alpha, beta) e(L, gamma) e(C, delta), L = ic[0] + sum a_i ic[i].
    vk = dict(alpha, beta, gamma, delta, ic); proof = (A, B, C).  Also checks that A, C are on the curve,
    that B is in G2 and that the inputs are below r.  A and C need not be in G1: the pairing of a point of
    E(Fp) depends only on its part of order r."""
    A, B, C = proof
    if A is None or C is None or not (g1_on_curve(*A) and g1_on_curve(*C)):
        return False
    if not (g2_on_curve(*B) and g2_in_subgroup(B)):
        return False
    if len(public_inputs) != len(vk['ic']) - 1 or not all(0 <= a < R for a in public_inputs):
        return False
    L = vk['ic'][0]
    for a, pt in zip(public_inputs, vk['ic'][1:]):
        L = g1_add(L, g1_mul(pt, a))
    lhs = multi_pairing([(g1_neg(A), B), (vk['alpha'], vk['beta']), (L, vk['gamma']), (C, vk['delta'])])
    return lhs.is_one()


def groth16_instance(
    n_inputs: int = 2, seed: int = 7, inputs: Sequence[int] | None = None
) -> tuple[dict[str, Any], tuple[G1Point | None, G2Point | None, G1Point | None], list[int]]:
    """A synthetic key and proof for tests: random toxic waste, and A, B, C chosen to satisfy the
    verification equation.  A verifier cannot tell it from a real proof.  Random inputs unless given."""
    r = random.Random(seed)
    alpha, beta, gamma, delta = (r.randrange(1, R) for _ in range(4))
    ic_scalars = [r.randrange(1, R) for _ in range(n_inputs + 1)]
    inputs = [r.randrange(R) for _ in range(n_inputs)] if inputs is None else list(inputs)
    assert len(inputs) == n_inputs
    # choose a, b for the proof; then c solves ab = alpha beta + L gamma + c delta (as exponents)
    a, b = r.randrange(1, R), r.randrange(1, R)
    L = (ic_scalars[0] + sum(s * x for s, x in zip(ic_scalars[1:], inputs))) % R
    c = (a * b - alpha * beta - L * gamma) * pow(delta, -1, R) % R
    vk = {
        'alpha': g1_mul(G1_GEN, alpha),
        'beta': g2_mul(G2_GEN, beta),
        'gamma': g2_mul(G2_GEN, gamma),
        'delta': g2_mul(G2_GEN, delta),
        'ic': [g1_mul(G1_GEN, s) for s in ic_scalars],
    }
    proof = (g1_mul(G1_GEN, a), g2_mul(G2_GEN, b), g1_mul(G1_GEN, c))
    return vk, proof, inputs
