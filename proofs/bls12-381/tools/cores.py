#!/usr/bin/env python3
"""The fixed parts of fp.py's reduction, as a program: theories/Arith/Blocks.v proves them once.

    cores.py out.simpl

A sum of products (fp.Fp._dot) is, after its operands' tree and its lanes, four stages and a finish whose text
depends only on three flags: whether column 0 has a high part (h, the cut of a first word in halves), whether
values are added (z), and whether the result is folded.  This writes one dot for each (h, z) and for each fold,
and names their parts:

    A_<h><z>, D_<h><z>, E_<h><z>   Fp._reduce's stages a to c, d, and e
    F                              Fp._finish without a fold: (Z0, Z1)
    FOLD1, FOLD2, FOLD3            Fp._finish with a fold: the select by the top 4 bits of Z0, the reordering,
                                   and the additions in place

as definitions of a program text, translated by simpl2rocq.py --only.  A wrong cut of the text makes the proofs
that use these parts fail by conversion, so this file is not trusted.  An unchanged file is not rewritten.
"""

from __future__ import annotations

import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..'))

from groth.bls12_381 import fp as F  # noqa: E402
from groth.bls12_381.pairing import TOP  # noqa: E402
from groth.core.sym import Sym  # noqa: E402

TOKEN_OPEN, TOKEN_CLOSE = '(', ')'


def parse(t: str) -> list:
    """A Simplicity expression as a nested list: [head, arg, ...] or a leaf string."""
    toks = t.replace('(', ' ( ').replace(')', ' ) ').split()
    pos = 0

    def expr() -> object:
        nonlocal pos
        tok = toks[pos]
        if tok == '(':
            pos += 1
            e = expr()
            assert toks[pos] == ')'
            pos += 1
            return e
        pos += 1
        arity = {'comp': 2, 'pair': 2, 'case': 2, 'take': 1, 'drop': 1, 'injl': 1, 'injr': 1}.get(tok, 0)
        if tok == 'const':
            lit = toks[pos]
            pos += 1
            return ['const', lit]
        return [tok] + [expr() for _ in range(arity)] if arity else tok

    e = expr()
    assert pos == len(toks)
    return e


def text(e: object) -> str:
    if isinstance(e, str):
        return e
    head, *args = e
    if head == 'const':
        return f'const {args[0]}'
    return head + ''.join(f' ({text(a)})' for a in args)


def dot_parts(e: list, fold: bool) -> list[str]:
    """The parts of a dot's text: comp (comp (comp (comp cols A) D) E) finish, the finish with a fold being
    comp (comp (comp R FOLD1) FOLD2) FOLD3."""
    if fold:
        assert e[0] == 'comp'
        r2, f3 = e[1], e[2]
        assert r2[0] == 'comp'
        r1, f2 = r2[1], r2[2]
        assert r1[0] == 'comp'
        red, f1 = r1[1], r1[2]
        fin = [text(f1), text(f2), text(f3)]
    else:
        assert e[0] == 'comp'
        red, f = e[1], e[2]
        fin = [text(f)]
    assert red[0] == 'comp' and red[1][0] == 'comp' and red[1][1][0] == 'comp'
    a, d, ee = red[1][1][2], red[1][2], red[2]
    return [text(a), text(d), text(ee)] + fin


def program() -> str:
    be = Sym(1024 + 512)
    fp = F.Fp(be)
    # operands: two witness elements (any first word: a product of them is cut, so column 0 has a high part),
    # and two folded values (no cut); a value to add
    u = F.W(be.proj('OOH', 512), F.WORD_MAX, TOP)
    v = F.W(be.proj('OIH', 512), F.WORD_MAX, TOP)
    a = F.W(be.proj('IOH', 512), F.FQ.FOLD0, TOP)
    b = F.W(be.proj('IIH', 512), F.FQ.FOLD0, TOP)
    defs = {}
    for h in (True, False):
        for z in (True, False):
            x, y = (u, v) if h else (a, b)
            d = fp.dot([(x, y)], plus=[a] if z else [], fold=False)
            parts = dot_parts(parse(d.e.t if not d.e.t.startswith('n') else be.em.lookup(d.e.t)), False)
            tag = f'{"H" if h else "N"}{"Z" if z else "N"}'
            defs[f'A_{tag}'], defs[f'D_{tag}'], defs[f'E_{tag}'] = parts[:3]
            defs['F'] = parts[3]
    d = fp.dot([(a, b)], fold=True)
    parts = dot_parts(parse(d.e.t), True)
    defs['FOLD1'], defs['FOLD2'], defs['FOLD3'] = parts[3:]
    for name, t in defs.items():
        be.em.define(name, t)
    be.em.define('w_in', 'witness', '_ -> ((2^512 * 2^512) * (2^512 * 2^512))')
    be.em.define('main', 'comp w_in unit')
    return be.em.text()


def main(out: str) -> None:
    t = program()
    if os.path.exists(out) and open(out).read() == t:
        return
    with open(out, 'w') as f:
        f.write(t)
    print(f'wrote {out}')


if __name__ == '__main__':
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    main(sys.argv[1])
