#!/usr/bin/env python3
"""Translate a .simpl program (rust-simplicity's human-readable encoding, as simple-groth16 writes it)
into Rocq definitions over the model in theories/Simplicity/Term.v.

    simpl2rocq.py program.simpl Module.v [--sub NAME DEF PATH] [--only NAME,NAME,... [--outside Rocq.Module NAME,NAME,...]]

With --only, the module has only the named definitions and the ones they use: the same text, translated
the same way, so a proof about it is about those definitions of the program (without compiling all of it).
A definition the translation refuses (below) stops it only if the module has it.  With --outside, the
module leaves out the definitions it names and the ones they use, and requires Rocq.Module (a full logical path,
such as BN254.Generated.Functions), which has them (the
caller checks that it is the same text, as the justfile does with the 9 functions' sha256).

With --sub, the program gains the definition NAME: DEF's subexpression at PATH, a string of child indices
(1 or 2: a comp, pair or case's first or second part; 1: a take, drop, injl or injr's part).  It names a part of
a definition the module cannot have whole (one with a construct the model lacks); a proof about the whole
definition later checks that the part is in it.

Each line `name := expr` (optionally `: type`) becomes `Definition name : term := ...`, in an order
where every name is defined before it is used.  The translation is one-to-one on the constructs the
model has:

    iden, unit, injl e, injr e, take e, drop e, comp e e, case e e, pair e e
    jet_<name>      Jet <Name>          (only the jets theories/Simplicity/Jets.v defines)
    const 0x<hex>   Const k x           a word of 4 * digits = 2^k bits
    const 0b<bin>   Const k x           a word of digits = 2^k bits
    witness         Witness "name"      the witness node of that definition
    jet_sig_all_hash  Const 8 sighash   ONE -> TWO^256, the transaction's hash: the definitions go in a section
                    with `Variable sighash : Z`, so the ones that use it (and only those) take it as an argument

Anything else (assertl, assertr, fail, disconnect, hidden nodes, a jet the model lacks) is refused,
so a proof about the generated module is about the whole program, not a part of it.  Type
annotations are not translated: the model is untyped (theories/Simplicity/Term.v says why that is
sound for the theorems).

This file and the model are the trusted link between the .simpl text and the Rocq term: the header
records the SHA-256 of the input.
"""

from __future__ import annotations

import hashlib
import os
import re
import sys

# rust-simplicity jet name -> constructor in Jets.v
JETS = {
    'fe_add': 'FeAdd',
    'fe_multiply': 'FeMultiply',
    'fe_negate': 'FeNegate',
    'fe_square': 'FeSquare',
    'scalar_add': 'ScalarAdd',
    'scalar_multiply': 'ScalarMultiply',
    'scalar_square': 'ScalarSquare',
    'eq_64': 'Eq64',
    'eq_256': 'Eq256',
    'lt_64': 'Lt64',
    'and_1': 'And1',
    'or_1': 'Or1',
    'complement_1': 'Complement1',
    'verify': 'Verify',
    'sha_256_ctx_8_init': 'Sha256Ctx8Init',
    'sha_256_ctx_8_finalize': 'Sha256Ctx8Finalize',
    'sha_256_block': 'Sha256Block',
    'scalar_negate': 'ScalarNegate',
    'scalar_is_zero': 'ScalarIsZero',
    'fe_is_zero': 'FeIsZero',
    'is_zero_64': 'IsZero64',
    'and_8': 'And8',
    'sha_256_iv': 'Sha256Iv',
    # sha_256_ctx_8_add_(2^n) for 1 to 512 bytes
    **{f'sha_256_ctx_8_add_{1 << n}': f'(Sha256Ctx8Add {n})' for n in range(10)},
}
UNARY = {'injl': 'InjL', 'injr': 'InjR', 'take': 'Take', 'drop': 'Drop'}
BINARY = {'comp': 'Comp', 'case': 'Case', 'pair': 'Pair'}
NULLARY = {'iden': 'Iden', 'unit': 'Unit'}
# names a definition may not take: Rocq keywords and the model's own names
RESERVED = {
    'as', 'at', 'cofix', 'else', 'end', 'exists', 'exists2', 'fix', 'for', 'forall', 'fun', 'if', 'IF',
    'in', 'let', 'match', 'mod', 'Prop', 'return', 'Set', 'SProp', 'then', 'Type', 'using', 'where',
    'with', 'struct', 'value', 'term', 'jet', 'env', 'eval', 'encode', 'decode',
    *NULLARY.values(), *UNARY.values(), *BINARY.values(), 'Jet', 'Const', 'Witness',
    *(j for j in JETS.values() if not j.startswith('(')), 'Sha256Ctx8Add', 'sighash', 'Tx',
}
# jet_sig_all_hash: on its only input (unit) it gives the transaction's hash, a word, so it is the constant
# word of the section variable sighash (Const's eval is that word on unit and fails otherwise, as the jet
# would on an ill-typed input)
TX = 'Const 8 sighash'
NAME = re.compile(r'[A-Za-z_][A-Za-z0-9_]*\Z')
# paths in the generated headers are relative to the repository, so the file does not depend on the
# working directory (and make does not rebuild it)
REPO = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
TOKEN = re.compile(r'\(|\)|[^\s()]+')


# Opens the section of a module that has jet_sig_all_hash (closed by `End Tx.`).
section_open = [
    '(* sig_all_hash reads the transaction: sighash is its hash, and the definitions that use it take it as',
    '   their first argument after the section. *)',
    'Section Tx.',
    'Variable sighash : Z.',
    '',
]


class Refused(Exception):
    pass


def word(literal: str) -> tuple[int, int]:
    """(k, value) of a constant: a word of 2^k bits."""
    if literal.startswith('0x'):
        digits, width = literal[2:], 4 * len(literal[2:])
        value = int(digits, 16)
    elif literal.startswith('0b'):
        digits, width = literal[2:], len(literal[2:])
        value = int(digits, 2)
    else:
        raise Refused(f'a constant must be 0x... or 0b...: {literal}')
    if not digits or width & (width - 1):
        raise Refused(f'a constant of {width} bits: not a power of two')
    return width.bit_length() - 1, value


def parse(tokens: list[str], pos: int, names: set[str], uses: set[str], this: str) -> tuple[str, int]:
    """One expression from tokens[pos:]: (Rocq text, next position)."""
    if pos >= len(tokens):
        raise Refused('the expression ends early')
    tok = tokens[pos]
    if tok == '(':
        text, pos = parse(tokens, pos + 1, names, uses, this)
        if pos >= len(tokens) or tokens[pos] != ')':
            raise Refused('a parenthesis is not closed')
        return text, pos + 1
    if tok in NULLARY:
        return NULLARY[tok], pos + 1
    if tok in UNARY:
        arg, pos = parse(tokens, pos + 1, names, uses, this)
        return f'({UNARY[tok]} {arg})', pos
    if tok in BINARY:
        left, pos = parse(tokens, pos + 1, names, uses, this)
        right, pos = parse(tokens, pos, names, uses, this)
        return f'({BINARY[tok]} {left} {right})', pos
    if tok == 'const':
        if pos + 1 >= len(tokens):
            raise Refused('const without a value')
        k, value = word(tokens[pos + 1])
        return f'(Const {k} {value:#x})', pos + 2
    if tok == 'witness':
        return f'(Witness "{this}"%string)', pos + 1
    if tok == 'jet_sig_all_hash':
        return f'({TX})', pos + 1
    if tok.startswith('jet_'):
        name = tok[4:]
        if name not in JETS:
            raise Refused(f'the model has no jet {name}')
        return f'(Jet {JETS[name]})', pos + 1
    if tok in names:
        uses.add(tok)
        return tok, pos + 1
    raise Refused(f'unknown or unsupported: {tok}')


def sub_source(text: str, defn: str, path: str) -> str:
    """The source text of definition defn's subexpression at path."""
    for line in text.splitlines():
        name, sep, rest = line.split('--', 1)[0].strip().partition(' := ')
        if sep and name.strip() == defn:
            tokens = TOKEN.findall(rest.partition(' : ')[0])
            break
    else:
        raise Refused(f'no definition {defn}')

    def node(pos: int) -> tuple[int, list[int]]:  # (end, the children's start positions)
        tok = tokens[pos]
        if tok == '(':
            end, kids = node(pos + 1)
            return end + 1, kids
        if tok in UNARY:
            end, _ = node(pos + 1)
            return end, [pos + 1]
        if tok in BINARY:
            mid, _ = node(pos + 1)
            end, _ = node(mid)
            return end, [pos + 1, mid]
        return pos + (2 if tok == 'const' else 1), []

    pos = 0
    for c in path:
        kids = node(pos)[1]
        if c not in '12' or int(c) > len(kids):
            raise Refused(f'{defn} has no part at {path}')
        pos = kids[int(c) - 1]
    sub = tokens[pos : node(pos)[0]]
    if 'witness' in sub:
        raise Refused(f'the part of {defn} at {path} has a witness node of its own')
    return ' '.join(sub)


def translate(text: str) -> tuple[list[str], dict[str, str], dict[str, set[str]], dict[str, str]]:
    """(the definitions in an order where each name comes after the names it uses, name -> Rocq text,
    name -> the names it uses, name -> why its expression is refused)."""
    lines = []
    for n, line in enumerate(text.splitlines(), 1):
        line = line.split('--', 1)[0].strip()
        if not line:
            continue
        name, sep, rest = line.partition(' := ')
        if not sep:
            raise Refused(f'line {n}: not `name := expr`')
        lines.append((n, name.strip(), rest.partition(' : ')[0]))
    names = {name for _, name, _ in lines}
    defs: dict[str, str] = {}
    deps: dict[str, set[str]] = {}
    refused: dict[str, str] = {}
    for n, name, expr in lines:
        if not NAME.match(name) or name in RESERVED:
            raise Refused(f'line {n}: {name!r} cannot be a Rocq name')
        if name in defs:
            raise Refused(f'line {n}: {name} is defined twice')
        tokens = TOKEN.findall(expr)
        uses: set[str] = set()
        try:
            body, end = parse(tokens, 0, names, uses, name)
        except Refused as e:
            refused[name] = f'line {n} ({name}): {e}'  # an error only if the module has this definition
            defs[name], deps[name] = '', set()
            continue
        if end != len(tokens):
            raise Refused(f'line {n} ({name}): text after the expression')
        defs[name], deps[name] = body, uses
    order: list[str] = []
    state: dict[str, int] = {}  # 1: being visited, 2: done
    for root in defs:
        if state.get(root):
            continue
        state[root] = 1
        stack = [(root, iter(sorted(deps[root])))]
        while stack:
            node, it = stack[-1]
            nxt = next(it, None)
            if nxt is None:
                stack.pop()
                state[node] = 2
                order.append(node)
            elif state.get(nxt) == 1:
                raise Refused(f'{nxt} is defined in terms of itself')
            elif not state.get(nxt):
                state[nxt] = 1
                stack.append((nxt, iter(sorted(deps[nxt]))))
    return order, defs, deps, refused


def main(argv: list[str]) -> None:
    outside, outside_mod, sub = [], None, None
    if len(argv) > 6 and argv[3] == '--sub':
        sub, argv = argv[4:7], argv[:3] + argv[7:]
    if len(argv) == 8 and argv[3] == '--only' and argv[5] == '--outside':
        outside_mod, outside = argv[6], argv[7].split(',')
        argv = argv[:5]
    if len(argv) == 5 and argv[3] == '--only':
        only = argv[4].split(',')
    elif len(argv) == 3:
        only = None
    else:
        sys.exit(__doc__)
    src, out = argv[1], argv[2]
    with open(src, 'rb') as f:
        raw = f.read()
    try:
        text = raw.decode()
        if sub is not None:
            text += f'\n{sub[0]} := {sub_source(text, sub[1], sub[2])}\n'
        order, defs, deps, refused = translate(text)
        if only is not None:
            missing = [n for n in only if n not in defs]
            if missing:
                raise Refused(f'no definition {", ".join(missing)}')
            keep, todo = set(), list(only)
            while todo:
                n = todo.pop()
                if n not in keep:
                    keep.add(n)
                    todo.extend(deps[n])
            missing = [n for n in outside if n not in defs]
            if missing:
                raise Refused(f'no definition {", ".join(missing)}')
            out_of, todo = set(), list(outside)
            while todo:
                n = todo.pop()
                if n not in out_of:
                    out_of.add(n)
                    todo.extend(deps[n])
            order = [n for n in order if n in keep and n not in out_of]
        kept = set(order)
        for n, why in refused.items():  # the first by line
            if n in kept:
                raise Refused(why)
        # a definition that --outside leaves out must not read the transaction: its module would have it as a
        # function of sighash, and this module's text would not apply it
        if outside_mod is not None:
            tx = {n for n in defs if TX in defs[n]}
            users, todo = set(tx), True
            while todo:
                todo = False
                for n in defs:
                    if n not in users and deps[n] & users:
                        users.add(n)
                        todo = True
            shared = sorted(n for n in out_of if n in users and any(n in deps[m] for m in kept))
            if shared:
                raise Refused(f'{shared[0]} reads sig_all_hash and is outside: the module cannot use it')
    except Refused as e:
        sys.exit(f'simpl2rocq.py: {src}: {e}')
    lines = [
        f'(* Generated by proofs/common/tools/simpl2rocq.py from {os.path.relpath(os.path.abspath(src), REPO)}: do not edit.',
        f'   sha256 of the source: {hashlib.sha256(raw).hexdigest()}'
        + ('' if sub is None else f'\n   with {sub[0]}: the part of {sub[1]} at {sub[2]}')
        + ('' if only is None else f'\n   only {", ".join(only)} and the definitions they use')
        + ('' if outside_mod is None else f',\n   but not {", ".join(outside)} and the ones they use: {outside_mod} has them')
        + ' *)',
        '',
        'From Stdlib Require Import ZArith String.',
        'From Common Require Import Simplicity.Jets Simplicity.Term.',
        *([] if outside_mod is None else [f'Require Import {outside_mod}.']),
        '',
        *(section_open if (tx_used := any(TX in defs[name] for name in order)) else []),
        *(f'Definition {name} : term := {defs[name]}.' for name in order),
        *(['', 'End Tx.'] if tx_used else []),
    ]
    text = '\n'.join(lines) + '\n'
    try:
        with open(out) as f:
            if f.read() == text:
                return  # unchanged: keep the file, so that make does not rebuild it
    except FileNotFoundError:
        pass
    with open(out, 'w') as f:
        f.write(text)
    print(f'{out}: {len(order)} definitions from {src}')


if __name__ == '__main__':
    main(sys.argv)
