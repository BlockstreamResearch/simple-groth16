#!/usr/bin/env python3
"""The block IR (theories/Cert/IR.v) of functions of a BLS12-381 program, as a Rocq module.

    ir2rocq.py verification_key.json Module.v NAME,NAME,...

It generates the program as `groth16_snarkjs.py program <key> --values 1` does, recording the parameters of every
sum of products (fp.Fp._dot: its terms, the cut of each, the products left out, the column offsets, the values
added, the fold) and of every sum without products (fp.Fp._lin's word path) by the text it writes.  Then it reads
each named function's text: a part whose text is a recorded block becomes BDot / BLin, pairs, comps, projections
and the unit become the structural blocks, a constant element becomes BKonst, and anything else BAny (the term
itself).  The module defines ir_<NAME> : blk for each function.

The IR is not trusted: theories/ proves `compile ir_<NAME> = <NAME>` by conversion, so a wrong IR only makes that
check fail (D-A-11).  An unchanged module is not rewritten.
"""

from __future__ import annotations

import os
import re
import sys
from typing import Any

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', '..', '..'))

from groth.bls12_381 import fp as F  # noqa: E402
from groth.bls12_381 import snarkjs as SJ  # noqa: E402
from groth.bls12_381 import verifier as V  # noqa: E402

DOTS: dict[str, str] = {}
LINS: dict[str, str] = {}
_last_plan: dict[str, Any] = {}

_orig_plan, _orig_dot, _orig_lin = F.Fp._plan, F.Fp._dot, F.Fp._lin


def _plan(self, terms, cut, nz, bz):
    out = _orig_plan(self, terms, cut, nz, bz)
    _last_plan['v'] = (list(terms), set(cut), out)
    return out


def opnd(v: F.W) -> str:
    if v.k is not None:
        return f'(OKonst {v.k[0]:#x} {v.k[1]:#x})'
    path = v.e.path
    assert path is not None, 'an operand must be a projection or a constant'
    return '(OPath [' + '; '.join('true' if ch == 'I' else 'false' for ch in path) + '])'


def zop(v: F.W) -> str:
    lo = 'true' if v.b0 else 'false'
    hi = 'true' if v.b1 else 'false'
    return f'{{| zo := {opnd(v)}; zlo := {lo}; zhi := {hi} |}}'


TPARTS = {True: [(0, 'lo', 'L'), (1, 'lo', 'H'), (2, 'lo', 'hi'), (2, 'hi', 'lo'), (3, 'hi', 'hi')],
          False: [(0, 'lo', 'lo'), (2, 'lo', 'hi'), (2, 'hi', 'lo'), (3, 'hi', 'hi')]}


def _dot(self, terms, plus, minus, fold=True):
    out = _orig_dot(self, terms, plus, minus, fold)
    if not self.sym:
        return out
    tl, cut, (prods, off, B, z_max) = _last_plan['v']
    assert tl == list(terms)
    dts = []
    for i, (x, y, s) in enumerate(terms):
        c = i in cut
        if c and x.k is not None and y.k is None:
            x, y = y, x
        mask = ['true' if self._bound(x, px) * self._bound(y, py) else 'false' for _, px, py in TPARTS[c]]
        dts.append(f'{{| tx := {opnd(x)}; ty := {opnd(y)}; tneg := {"true" if s < 0 else "false"}; '
                   f'tcut := {"true" if c else "false"}; tmask := [{"; ".join(mask)}] |}}')
    if plus or minus:
        nz = sum(v.hi for v in minus)
        dz = f'Some ([{"; ".join(zop(v) for v in plus)}], [{"; ".join(zop(v) for v in minus)}], {nz:#x})'
    else:
        dz = 'None'
    offs = ', '.join(f'{o:#x}' for o in off)
    DOTS[out.e.t] = (f'BDot {{| dterms := [{"; ".join(dts)}]; doff := ({offs}); dz := {dz}; '
                     f'dfold := {"true" if fold else "false"} |}}')
    return out


def _lin(self, plus, minus, canon=False):
    out = _orig_lin(self, plus, minus, canon)
    if not self.sym:
        return out
    s0, s1 = sum(v.b0 for v in plus), sum(v.b1 for v in plus)
    m0, m1 = sum(v.b0 for v in minus), sum(v.b1 for v in minus)
    k = (0, 0) if not minus else self._offset(m0, m1, F.RHO - s0)
    if not canon and k is not None and s0 + k[0] < F.RHO and s1 + k[1] < F.N_SECP:
        LINS[out.e.t] = (f'BLin [{"; ".join(zop(v) for v in plus)}] [{"; ".join(zop(v) for v in minus)}] '
                         f'{k[0]:#x} {k[1]:#x}')
    return out


F.Fp._plan, F.Fp._dot, F.Fp._lin = _plan, _dot, _lin

TOKEN = re.compile(r'\(|\)|[^\s()]+')
ARITY = {'comp': 2, 'pair': 2, 'case': 2, 'take': 1, 'drop': 1, 'injl': 1, 'injr': 1}


def parse(text: str) -> Any:
    toks = TOKEN.findall(text)
    pos = 0

    def expr():
        nonlocal pos
        tok = toks[pos]
        if tok == '(':
            pos += 1
            e = expr()
            pos += 1  # ')'
            return e
        pos += 1
        if tok == 'const':
            lit = toks[pos]
            pos += 1
            return ('const', lit)
        if tok in ARITY:
            return (tok, *[expr() for _ in range(ARITY[tok])])
        return (tok,)

    e = expr()
    return e


def canon(e: Any) -> str:
    head = e[0]
    if head == 'const':
        return f'const {e[1]}'
    if len(e) == 1:
        return head
    return head + ''.join(f' ({canon(a)})' for a in e[1:])


def rocq(e: Any) -> str:
    """The Rocq term of an expression (as common/tools/simpl2rocq.py writes it)."""
    head = e[0]
    names = {'comp': 'Comp', 'pair': 'Pair', 'case': 'Case', 'take': 'Take', 'drop': 'Drop', 'injl': 'InjL',
             'injr': 'InjR', 'iden': 'Iden', 'unit': 'Unit'}
    if head == 'const':
        lit = e[1]
        if lit.startswith('0x'):
            width, value = 4 * len(lit[2:]), int(lit[2:], 16)
        else:
            width, value = len(lit[2:]), int(lit[2:], 2)
        return f'(Const {width.bit_length() - 1} {value:#x})'
    if head in names:
        if len(e) == 1:
            return names[head]
        return '(' + names[head] + ' ' + ' '.join(rocq(a) for a in e[1:]) + ')'
    if head.startswith('jet_'):
        sys.path.insert(0, os.path.join(HERE, '..', '..', 'common', 'tools'))
        import simpl2rocq  # noqa: E402

        if head == 'jet_sig_all_hash':
            return f'({simpl2rocq.TX})'
        return f'(Jet {simpl2rocq.JETS[head[4:]]})'
    return head  # a name


class Emitter:
    def __init__(self, defs: dict[str, str]):
        self.defs = defs
        self.trees = {}
        self.blocky: dict[str, bool] = {}

    def tree(self, name: str) -> Any:
        if name not in self.trees:
            self.trees[name] = parse(self.defs[name])
        return self.trees[name]

    def has_block(self, e: Any) -> bool:
        c = canon(e)
        if c in DOTS or c in LINS:
            return True
        if len(e) == 1 and e[0] in self.defs and self.defs[e[0]] not in ('witness',):
            n = e[0]
            if n not in self.blocky:
                self.blocky[n] = False
                self.blocky[n] = self.defs[n] in DOTS or self.defs[n] in LINS or self.has_block(self.tree(n))
            return self.blocky[n]
        if e[0] == 'const':
            return False
        return any(self.has_block(a) for a in e[1:])

    def path(self, e: Any) -> list[bool] | None:
        out = []
        while e[0] in ('take', 'drop'):
            out.append(e[0] == 'drop')
            e = e[1]
        return out if e[0] == 'iden' else None

    def emit(self, e: Any) -> str:
        c = canon(e)
        if c in DOTS:
            return '(' + DOTS[c] + ')'
        if c in LINS:
            return '(' + LINS[c] + ')'
        head = e[0]
        if len(e) == 1 and head in self.defs:
            text = self.defs[head]
            if text in DOTS:
                return '(' + DOTS[text] + ')'
            if text in LINS:
                return '(' + LINS[text] + ')'
            m = re.fullmatch(r'comp unit \(const 0x([0-9a-f]{128})\)', text)
            if m:
                v = int(m.group(1), 16)
                return f'(BKonst {v >> 256:#x} {v & ((1 << 256) - 1):#x})'
            if self.has_block(e):
                return self.emit(self.tree(head))
            return f'(BAny {head})'
        p = self.path(e)
        if p is not None:
            return '(BPath [' + '; '.join('true' if b else 'false' for b in p) + '])'
        if head == 'comp':
            return f'(BComp {self.emit(e[1])} {self.emit(e[2])})'
        if head == 'pair':
            return f'(BPair {self.emit(e[1])} {self.emit(e[2])})'
        if head == 'unit':
            return 'BUnit'
        return f'(BAny {rocq(e)})'


def main(key: str, out: str, names: list[str]) -> None:
    vk = SJ.groth16_key(SJ.load(key))
    text, g, _ = V.Groth16.compile(vk, 1)
    defs = {name: expr for name, expr, _ in g.fp.be.em.defs}
    em = Emitter(defs)
    lines = [
        f'(* Generated by proofs/bls12-381/tools/ir2rocq.py from {os.path.basename(key)}: do not edit. *)',
        '',
        'From Stdlib Require Import ZArith List.',
        'From Common Require Import Simplicity.Jets Simplicity.Term.',
        'From BLS12381 Require Import Arith.Dot Cert.IR Generated.Functions.',
        'Import ListNotations.',
        'Open Scope Z_scope.',
        '',
    ]
    for name in names:
        lines.append(f'Definition ir_{name} : blk := {em.emit(em.tree(name))}.')
        lines.append('')
    t = '\n'.join(lines)
    if os.path.exists(out) and open(out).read() == t:
        return
    with open(out, 'w') as f:
        f.write(t)
    print(f'wrote {out}: {len(names)} functions, {len(DOTS)} dots and {len(LINS)} sums recorded')


if __name__ == '__main__':
    if len(sys.argv) != 4:
        sys.exit(__doc__)
    main(sys.argv[1], sys.argv[2], sys.argv[3].split(','))
