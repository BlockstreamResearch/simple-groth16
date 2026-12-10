#!/usr/bin/env python3
"""The facts about BLS12-381 that groth/bls12_381/pairing.py relies on, checked on the curve itself.

    python3 tests/test_bls_pairing.py    # about two minutes

- The residue witness: gcd(LAMBDA, p^6 + 1) = r, so for f with f^h = 1 there is c' in T2 with
  E(f) = c'^LAMBDA, and r^2 does not divide p^6 + 1.
- B in G2: on E'(F_p2), of order r h2, psi(B) = [x] B holds on G2 and on no other point.  h2 =
  13^2 23^2 2713 11953 262069 q448 (q448 prime), so for each prime l of h2 the points of order l (a plane
  for 13 and 23, a line otherwise) are checked.
- The slopes: the twist's order is odd and no addition of the loop meets T = B (additions_avoid_q).
- A and C need not be in G1: a point of E(F_p) of order prime to r pairs to 1.
- A step of the numeric relations: a tampered committed value is rejected by the identity.
"""

import os
import random
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))

from groth.bls12_381 import pairing as PC
from groth.bls12_381 import ref as B
from groth.core.dsl import CheckFailed


def is_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        d, s = d // 2, s + 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def factor_h2():
    h2, out = PC.TWIST_ORDER // B.R, {}
    for q in range(2, 10**6):
        while h2 % q == 0:
            out[q] = out.get(q, 0) + 1
            h2 //= q
    assert is_prime(h2), 'the cofactor of G2 has one large prime'
    out[h2] = 1
    return out


def psi_is_x(pt):
    return B.g2_add(B.g2_frobenius(pt), B.g2_neg(B.g2_mul_unreduced(pt, B.X % PC.TWIST_ORDER))) is None


def g2_check(rng):
    order = PC.TWIST_ORDER
    assert psi_is_x(B.G2_GEN)
    for l, e in factor_h2().items():
        cof = order // l**e
        gens = []
        while len(gens) < (8 if l < 1000 else 1):
            pt = B.g2_mul_unreduced(B.g2_random_point(rng), cof)
            if pt is None:
                continue
            while B.g2_mul_unreduced(pt, l) is not None:
                pt = B.g2_mul_unreduced(pt, l)
            gens.append(pt)
        if l < 1000:  # every point of order l: the span of two of them, if E'[l] is a plane
            span = {None}
            acc = None
            for _ in range(l):
                acc = B.g2_add(acc, gens[0])
                span.add(acc)
            other = next((g for g in gens if g not in span), None)
            pts = [
                B.g2_add(B.g2_mul_unreduced(gens[0], a), B.g2_mul_unreduced(other, b) if other else None)
                for a in range(l)
                for b in (range(l) if other else [0])
            ]
            dim = 2 if other else 1
        else:
            pts, dim = gens, 1
        assert not any(pt is not None and psi_is_x(pt) for pt in pts), f'psi = [x] on a point of order {l}'
        print(f"order {l if l < 10**6 else 'q448'}^{e}: E'[l] of dimension {dim}, psi != [x] on it")


def main():
    rng = random.Random(1)
    import math

    assert math.gcd(B.LAMBDA, B.P**6 + 1) == B.R and (B.P**6 + 1) % (B.R * B.R)
    print('residue witness: gcd(LAMBDA, p^6 + 1) = r')
    assert PC.TWIST_ORDER % 2 == 1 and PC.additions_avoid_q(PC.STEPS)
    print('slopes: the twist has odd order, and no addition meets T = B')
    g2_check(rng)
    # a point of E(F_p) of order prime to r
    while True:
        x = rng.randrange(B.P)
        y = pow((x**3 + 4) % B.P, (B.P + 1) // 4, B.P)
        if (y * y - x**3 - 4) % B.P == 0:
            break
    ph = B.g1_mul_unreduced((x, y), B.R)
    assert ph is not None and B.final_exponentiation(B.miller_loop(ph, B.G2_GEN)).is_one()
    print('a point of E(F_p) of order prime to r pairs to 1')
    # the identity rejects a tampered committed value
    vk, proof, inputs = B.groth16_instance(1, seed=3)
    pr = PC.Prover(vk['delta'], B.miller_loop(vk['alpha'], vk['beta']), PC.gt_constants(vk['ic'], vk['gamma']))
    pairs = [(B.g1_neg(proof[0]), proof[1]), (proof[2], vk['delta'])]
    v = pr.values(pairs, inputs)
    pr.seal(v, inputs)
    k = max(i for i in range(PC.N_STEPS) if PC.COMMIT[i] and i < PC.N_STEPS - 1)
    v['f'][k] = [(v['f'][k][0] + 1) % B.P] + v['f'][k][1:]
    try:
        pr.seal(v, inputs)
        raise AssertionError('a tampered committed value was accepted')
    except CheckFailed:
        pass
    print('a tampered committed value breaks the identity')
    print('all ok')


if __name__ == '__main__':
    main()
