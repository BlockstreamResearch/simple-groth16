#!/usr/bin/env python3
"""The G1 multi-scalar multiplication on BLS12-381 (groth/bls12_381/msm.py) against the reference.

    python3 tests/test_bls_msm.py [quick]    # quick: without the 128-bit GLV MSM

As tests/test_msm.py: the group law on numbers and in hand, with a wrong hint rejected; the
variable-base MSM with 8-bit columns (no GLV), then with the full 128-bit GLV columns of 4 points; the
fixed-base product of a canonical scalar.  Each is checked against the reference at the estimated cost.
"""

import os
import random
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import harness

from groth.bls12_381 import fp as F
from groth.bls12_381 import msm as M
from groth.bls12_381 import ref as B
from groth.core.curve import Curve
from groth.core.dsl import Tbalanced, wbalanced, wv
from groth.core.fp import Val
from groth.core.sym import E, Num, Sym

P, R = B.P, B.R
QUICK = 'quick' in sys.argv[1:]


def rand_point(rng):
    return B.g1_mul(B.G1_GEN, rng.randrange(1, R))


def elems(xs):
    """Field elements as 512-bit witness values (folded Montgomery words)."""
    return [('e', (lo << 256) | hi) for lo, hi in M.mont(xs)]


def plain(e):
    """The field element of a numeric element."""
    return F.from_mont(F.join(e))


def wspec(vals):
    return wbalanced([wv(512 if k == 'e' else 256, v) for k, v in vals])


def check_point(fp, t, expect):
    """t (an E of a pair of elements within TB) is the point expect."""
    be = fp.be

    def body(a):
        x, y = a
        return be.checks(
            [fp.eq_check(F.W(x, *M.TB), fp.const(expect[0])).e, fp.eq_check(F.W(y, *M.TB), fp.const(expect[1])).e]
        )

    return be.with_env(t, F.wide(2), body)


def run(name, values, build, nodes, ok=True):
    """w_in: the values, elements ('e', v) and words ('w', v); build(fp, accessors) -> unit E."""
    widths = [512 if k == 'e' else 256 for k, _ in values]
    be = Sym(sum(widths))
    fp = F.Fp(be)
    body = build(fp, be._unpack('', [E('', w, 0) for w in widths]))
    be.em.define('w_in', 'witness', f'_ -> {Tbalanced([f"2^{w}" for w in widths])}')
    be.em.define('main', f'comp w_in ({body.t})')
    estimate = 2 * (100 + sum(widths)) + body.c
    r = harness.run(name, be.em.text(), {'w_in': wspec(values), **nodes})
    if not ok:
        harness.expect_rejected(r, name)
        print(f'{name:26} rejected as expected ({r.get("error", "")[:50]})')
        return r
    harness.expect_ok(r, name)
    assert r['cost'] == estimate, (name, r['cost'], estimate)
    print(f'{name:26} cost {r["cost"]:>12,}  prog {r["program_bytes"]:>7,} B  witness {r["witness_bytes"]:>6,} B  ok')
    return r


def group_law(rng):
    t, q = rand_point(rng), rand_point(rng)
    s, h = M.add_hint(t, q)
    d, hd = M.dbl_hint(t)
    fp = F.Fp(Num())
    g = M.G1(fp)
    assert [plain(x) for x in g.add(M.mont(t), M.mont(q), M.mont(h)[0])] == list(s)
    assert [plain(x) for x in g.dbl(M.mont(t), M.mont(hd)[0])] == list(d)

    def build(add, expect):
        def b(fp, a):
            g, sub = M.G1(fp), fp.be.pack
            out = g.add(sub(a[0:2]), sub(a[2:4]), a[4]) if add else g.dbl(sub(a[0:2]), a[2])
            return check_point(fp, out, expect)

        return b

    cost = {}
    cost['add'] = run('g1_add', elems(t) + elems(q) + elems(h), build(True, s), {})['cost']
    cost['dbl'] = run('g1_dbl', elems(t) + elems(hd), build(False, d), {})['cost']
    run('g1_add_wrong_inverse', elems(t) + elems(q) + elems([h[0] + 1]), build(True, s), {}, ok=False)
    run('g1_dbl_wrong_slope', elems(t) + elems([hd[0] + 1]), build(False, d), {}, ok=False)
    # a hint that is not folded: the same slope with a first word above 2^254
    lo, hi = next(F.split(F.to_mont(h[0]) + j * P) for j in range(64) if F.split(F.to_mont(h[0]) + j * P)[0] >> 254)
    vals = elems(t) + elems(q) + [('e', (lo << 256) | hi)]
    run('g1_add_hint_range', vals, build(True, s), {}, ok=False)
    # 2T + Q1 + Q2 in one step (G1.step), and each of its four hints changed
    q2 = rand_point(rng)
    v, hs = M.step_hint(t, [q, q2])
    assert v == B.g1_add(B.g1_add(B.g1_add(t, t), q), q2)
    g = M.G1(F.Fp(Num()))
    assert [plain(x) for x in g.step(M.mont(t), [M.mont(q), M.mont(q2)], M.mont(hs))] == list(v)

    def build_step(fp, a):
        sub = fp.be.pack
        return check_point(fp, M.G1(fp).step(sub(a[0:2]), [sub(a[2:4]), sub(a[4:6])], sub(a[6:10])), v)

    pts = elems(t) + elems(q) + elems(q2)
    cost['step'] = run('g1_step', pts + elems(hs), build_step, {})['cost']
    for i in range(4):
        bad = list(hs)
        bad[i] = (bad[i] + 1) % P
        run(f'g1_step_wrong_hint_{i}', pts + elems(bad), build_step, {}, ok=False)
    print('group law: ok')


def var_msm(rng, n_points, bits, name):
    pts = [rand_point(rng) for _ in range(n_points)]
    if bits == M.HALF_BITS:
        scalars = [rng.randrange(R) for _ in range(n_points)]
    else:
        scalars = [rng.randrange(-(2**bits) + 1, 2**bits) | 1 for _ in range(n_points)]
    w = M.var_witness(pts, scalars, bits)
    expect = M.var_offset(bits)  # the sum carries the start point's multiple
    for pt, k in zip(pts, scalars):
        expect = B.g1_add(expect, B.g1_mul(pt, k % R))
    assert w['result'] == expect
    # Num
    fp = F.Fp(Num())
    t = M.VarMsm(fp, bits=bits).program([M.mont(p) for p in pts], w['cols'], w)[0]
    assert [plain(x) for x in t] == list(expect), 'Num MSM'
    vals = [v for p in pts for v in elems(p)] + [('w', c) for c in w['cols']]

    def build(fp, a):
        n = 2 * n_points
        pts_a = [a[2 * i : 2 * i + 2] for i in range(n_points)]
        t, checks = M.VarMsm(fp, bits=bits).program(pts_a, a[n:])
        return fp.be.checks(checks + [check_point(fp, t, expect)])

    nodes = M.var_nodes(w)
    r = run(name, vals, build, nodes)
    return r, w, vals, build, nodes


def main():
    rng = random.Random(5)
    group_law(rng)
    _, _, vals, build, nodes = var_msm(rng, 4, 8, 'var_msm_8bit')
    # a wrong step hint, and a column word with a bit above its width
    bad = dict(nodes)
    bad['wvs3'] = wspec([('e', 1), ('e', 1)])
    run('var_msm_bad_hint', vals, build, bad, ok=False)
    v2 = list(vals)
    v2[-1] = ('w', v2[-1][1] | 1 << 200)
    run('var_msm_bad_column', v2, build, nodes, ok=False)
    if not QUICK:
        var_msm(rng, 4, M.HALF_BITS, 'var_msm_glv_4_points')
    # fixed base
    v = rng.randrange(R)
    fw = M.fixed_witness(B.G1_GEN, v)
    fp = F.Fp(Num())
    t = M.FixedMsm(fp).program(v, fw['hints'])
    assert [plain(x) for x in t] == list(fw['result'])

    def build_fixed(fp, a):  # the caller checks v < r, which also reads the word's top bits
        rng_chk = Curve(fp).lt_const_check(Val(a[0], 0), R).e
        return fp.be.checks([rng_chk, check_point(fp, M.FixedMsm(fp).program(a[0]), fw['result'])])

    run('fixed_msm', [('w', v)], build_fixed, {f'wf{j}': wspec(elems(h)) for j, h in enumerate(fw['hints'])})
    print('all ok')


if __name__ == '__main__':
    main()
