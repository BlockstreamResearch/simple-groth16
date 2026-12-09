#!/usr/bin/env python3
"""BLS12-381 field arithmetic (groth/bls12_381/fp.py): the program against the numeric model, on random
elements and on words the jets must reduce first.

python3 tests/test_bls_fp.py          # tests (SEED=1, ITERS=2)
python3 tests/test_bls_fp.py bench    # cost of each operation
"""

import os
import random
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import harness

from groth.bls12_381 import fp as F
from groth.core.dsl import Tbalanced, wbalanced, wv
from groth.core.sym import Num, Sym

P = F.P
FULL = (F.WORD_MAX, F.WORD_MAX)  # the bounds of two witness words


def run_case(name, ops, rng, bounds=FULL, n=3, verbose=True, values=None):
    """ops(fp, ins, check) builds the computation and returns its checks.  check(label, val) records the
    two words in the numeric pass and verifies the program's words against them in the symbolic pass."""
    if values is None:
        values = [(rng.randrange(bounds[0] + 1), rng.randrange(bounds[1] + 1)) for _ in range(n)]
    be = Num()
    fp = F.Fp(be)
    expected = {}

    def check_num(label, v):
        assert v.e[0] <= v.b0 and v.e[1] <= v.b1, label
        expected[label] = v.e
        return 0

    ops(fp, [F.W(v, *bounds) for v in values], check_num)
    be = Sym(512 * n)
    fp = F.Fp(be)
    ins = [F.W(be.proj(p, 512), *bounds) for p in F.balanced_paths(n)]
    body = ops(fp, ins, lambda label, v: fp.assert_eq_words(v, expected[label]))
    be.em.define('w_in', 'witness', f'_ -> {Tbalanced(["2^512"] * n)}')
    be.em.define('main', f'comp w_in ({body.t})')
    estimate = 100 + 512 * n + 100 + 512 * n + body.c
    witness = {'w_in': wbalanced([wv(512, (a << 256) | b) for a, b in values])}
    r = harness.run(name, be.em.text(), witness)
    harness.expect_ok(r, name)
    ok = r['cost'] == estimate
    if verbose:
        print(
            f'{name:28} cost {r["cost"]:>10}  estimate {estimate:>10}  {"ok" if ok else "MISMATCH"}  '
            f'prog {r["program_bytes"]} B  ({r["seconds"]:.1f}s)'
        )
    assert ok, (r['cost'], estimate)
    return values, expected


def fv(e):
    """The field element of a value (X0, X1)."""
    return F.from_mont(F.join(e))


def ops_basic(fp, ins, check):
    be = fp.be
    a, b, c = (fp.normalize(x) for x in ins)
    out = [check('a', a), check('b', b), check('c', c)]

    def body(v, lift):
        a, b, c = v
        m = fp.mul(a, b)
        out.append(check('a*b', m))
        s = fp.sqr(a)
        out.append(check('a^2', s))
        t = fp.add(m, s)
        out.append(check('ab+a^2', t))
        n = fp.neg(t)
        out.append(check('-(ab+a^2)', n))
        u = fp.sub(a, n)
        out.append(check('a+(ab+a^2)', u))
        d = fp.double(u)
        out.append(check('2(...)', d))
        mc = fp.mul_const(d, 12345)
        out.append(check('*12345', mc))
        dt = fp.dot([(a, b), (c, a, -1), (b, b), (c, c, -1)])
        out.append(check('ab-ca+bb-cc', dt))
        dp = fp.dot([(a, b), (b, c, -1)], plus=[c, a], minus=[b])
        out.append(check('ab-bc+c+a-b', dp))
        z = fp.dot([(a, b)], minus=[fp.mul(a, b)], fold=False)
        out.append(fp.zero_check(z).e)
        out.append(fp.eq_check(fp.mul(a, b), fp.mul(b, a)).e)
        return be.checks(out[3:])

    inner = fp.let([a, b, c], body)
    tm = fp.to_mont(ins[0])
    fm = fp.from_mont(tm)
    return be.checks(out[:3] + [inner, check('to_mont(a_raw)', tm), check('from_mont', fm)])


def ops_chain(fp, ins, check):
    """A long multiplication chain through `let`, then sums."""
    be = fp.be
    a, b, c = (fp.normalize(x) for x in ins)

    def step(i, x, a, b, c):
        if i == 12:
            y = fp.lin([x, a, b, c])
            return be.checks([check('chain12', x), check('sum4', y), check('y*b', fp.mul(y, b))])
        nxt = fp.mul(x, b) if i % 2 == 0 else fp.sqr(x)
        return fp.let([nxt], lambda nv, lift: step(i + 1, nv[0], lift(a), lift(b), lift(c)))

    return fp.let([a, b, c], lambda nv, lift: step(0, nv[0], nv[0], nv[1], nv[2]))


def ops_dot(fp, ins, check):
    """A long dot product, and one of raw witness words with elements."""
    be = fp.be
    a, b, c = (fp.normalize(x) for x in ins)

    def body(v, lift):
        a, b, c = v
        terms = [(a, b), (b, c), (c, a), (a, a), (b, b), (c, c)] * 2
        neg = [(x, y, -1 if i % 2 == 0 else 1) for i, (x, y) in enumerate(terms[:6])]
        return be.checks([check('dot12', fp.dot(terms)), check('dot6neg', fp.dot(neg))])

    return fp.let([a, b, c], body)


def main():
    rng = random.Random(int(os.environ.get('SEED', '1')))
    top = 2**256 - 1
    edge = [(top, top), (Num.P_SECP + 5, Num.N_SECP + 7), (Num.N_SECP + 7, Num.P_SECP + 5)]
    for it in [*range(int(os.environ.get('ITERS', '2'))), 'edge']:
        values = edge if it == 'edge' else None
        vals, d = run_case(f'bls_fp_basic_{it}', ops_basic, rng, values=values)
        a, b, c = (fv(d[k]) for k in 'abc')
        assert a == fv(vals[0]) and b == fv(vals[1]) and c == fv(vals[2])
        assert fv(d['a*b']) == a * b % P and fv(d['a^2']) == a * a % P
        assert fv(d['ab+a^2']) == (a * b + a * a) % P and fv(d['-(ab+a^2)']) == -(a * b + a * a) % P
        assert fv(d['a+(ab+a^2)']) == (a + a * b + a * a) % P
        assert fv(d['2(...)']) == 2 * (a + a * b + a * a) % P
        assert fv(d['*12345']) == 12345 * 2 * (a + a * b + a * a) % P
        assert fv(d['ab-ca+bb-cc']) == (a * b - c * a + b * b - c * c) % P
        assert fv(d['ab-bc+c+a-b']) == (a * b - b * c + c + a - b) % P
        assert fv(d['to_mont(a_raw)']) == F.join(vals[0]) % P
        assert F.join(d['from_mont']) % P == F.join(vals[0]) % P
        vals, d = run_case(f'bls_fp_chain_{it}', ops_chain, rng, values=values)
        a, b, c = (fv(v) for v in vals)
        x = a
        for i in range(12):
            x = x * b % P if i % 2 == 0 else x * x % P
        assert fv(d['chain12']) == x and fv(d['sum4']) == (x + a + b + c) % P
        assert fv(d['y*b']) == (x + a + b + c) * b % P
        vals, d = run_case(f'bls_fp_dot_{it}', ops_dot, rng, values=values)
        a, b, c = (fv(v) for v in vals)
        assert fv(d['dot12']) == 2 * (a * b + b * c + c * a + a * a + b * b + c * c) % P
        assert fv(d['dot6neg']) == (-a * b + b * c - c * a + a * a - b * b + c * c) % P
    print('all ok')


def bench():
    """Cost of each operation on folded elements (the outputs of earlier reductions), net of reading the
    operands and of the check that observes the result."""
    bounds = (F.FQ.FOLD0, F.FQ.FOLD1 + F.K128)

    def one(label, fn):
        def ops(fp, ins, check):
            touch = [check(f'in{i}', v) for i, v in enumerate(ins)]
            res = [] if fn is None else [check(label, fn(fp, ins))]
            return fp.be.checks(touch + res)

        be = Sym(512 * 3)
        fp = F.Fp(be)
        ins = [F.W(be.proj(p, 512), *bounds) for p in F.balanced_paths(3)]
        return ops(fp, ins, lambda label, v: fp.assert_eq_words(v, (0, 0))).c

    base = one('base', None)
    read = one('read', lambda fp, v: v[0])
    cases = [
        ('mul', lambda fp, v: fp.mul(v[0], v[1])),
        ('sqr', lambda fp, v: fp.sqr(v[0])),
        ('mul_const', lambda fp, v: fp.mul_const(v[0], 7)),
        ('add', lambda fp, v: fp.add(v[0], v[1])),
        ('neg', lambda fp, v: fp.neg(v[0])),
        ('sub', lambda fp, v: fp.sub(v[0], v[1])),
        ('mul + value', lambda fp, v: fp.dot([(v[0], v[1])], plus=[v[2]])),
        ('dot2', lambda fp, v: fp.dot([(v[0], v[1]), (v[1], v[2])])),
        ('dot2 (one term negated)', lambda fp, v: fp.dot([(v[0], v[1]), (v[1], v[2], -1)])),
        ('dot4', lambda fp, v: fp.dot([(v[0], v[1]), (v[1], v[2]), (v[2], v[0]), (v[0], v[0])])),
    ]
    for label, fn in cases:
        print(f'{label:26} {one(label, fn) - read:>8} mWU')
    print(f'(observing a result: {read - base} mWU)')


if __name__ == '__main__':
    if len(sys.argv) > 1 and sys.argv[1] == 'bench':
        bench()
    else:
        main()
