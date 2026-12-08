"""The Groth16 verifier on BLS12-381: e(A, B) = e(alpha, beta) e(L, gamma) e(C, delta).

The same verifier as groth/groth16/verifier.py (BN254), which describes the witness, the transaction
bindings, fixed signals and shorter signals; here the curve is BLS12-381, the pairing check is
bls12_381/pairing.py and a field element is two words (bls12_381/fp.py).  The witness node w_in holds

    main = (public inputs, the check's witness (pairing.witness_shape))

paired, with a binding by the tree, with the siblings of leaf 0.  Public inputs and siblings are plain
big-endian words; the public inputs are range-checked (a_i < r, 255 bits).

Padding.  The verifier costs several times what its program and witness weigh, and an input's budget is
1,000 mWU per byte of its witness stack: a spend pads its witness with blocks of zeros (the fflonk
verifier's Padding), as many as `pad_for` says.
"""

from __future__ import annotations

from collections.abc import Mapping, Sequence
from typing import Any

from ..core.binding import SIGNAL_BITS, bound_signal, check_bits, leaf, root_check
from ..core.budget import budget_ok
from ..core.curve import Curve
from ..core.dsl import CheckFailed, Tbalanced, WSpec, balanced_paths, ensure, wbalanced, wpair, wv
from ..core.fp import Val
from ..core.sym import E, Sym, Term, is_sym, words
from ..fflonk.verifier import PAD_BLOCK, PAD_GROUPS, Padding
from . import pairing, ref
from .fp import Fp
from .pairing import PairingCheck

R = ref.R
VerifyingKey = dict[str, Any]  # alpha, beta, gamma, delta (ref points) and ic (a list of G1 points)
Proof = tuple[ref.G1Point, ref.G2Point, ref.G1Point]


def fix_inputs(vk: VerifyingKey, fixed: Mapping[int, int]) -> VerifyingKey:
    """The key of the same statement with some public signals fixed: `fixed` maps a signal's index (from
    0) to its value; the term of a fixed signal joins IC_0 and its point leaves the key."""
    n = len(vk['ic']) - 1
    ensure(all(0 <= k < n for k in fixed), 'a fixed signal: the key has no such public signal')
    ensure(all(0 <= v < R for v in fixed.values()), 'a fixed signal: its value is not below r')
    ic0 = vk['ic'][0]
    for k, v in fixed.items():
        ic0 = ref.g1_add(ic0, ref.g1_mul(vk['ic'][k + 1], v))
    ensure(ic0 is not None, 'the fixed signals send IC_0 to the point at infinity')
    return {**vk, 'ic': [ic0] + [pt for k, pt in enumerate(vk['ic'][1:]) if k not in fixed]}


class Groth16:
    """Generator of the verifier of vk = dict(alpha, beta, gamma, delta, ic) (ref points).  depth: depth of
    the public-signal Merkle tree; sighash_input: the first public input is the sighash instead (depth 0
    and no sighash_input: no transaction binding); signal_bits: the bits of the bound signal; measure: allow
    a shorter signal without a binding (see below)."""

    def __init__(
        self,
        fp: Fp,
        vk: VerifyingKey,
        depth: int = 0,
        sighash_input: bool = False,
        signal_bits: int = SIGNAL_BITS,
        measure: bool = False,
    ) -> None:
        self.fp, self.be = fp, fp.be
        self.cv = Curve(fp)  # type: ignore[arg-type]
        self.vk, self.depth, self.sighash_input = vk, depth, sighash_input
        self.signal_bits = check_bits(signal_bits)
        self.n = len(vk['ic']) - 1
        ensure(self.n >= 1, 'the key has no public input')
        ensure(depth >= 0 and (depth == 0 or self.n == 1), 'a bound circuit has one public signal')
        ensure(not (sighash_input and depth), 'one binding: by the tree or by the input')
        # `measure`: the program without its binding, only to learn its size in a dummy environment
        ensure(signal_bits == SIGNAL_BITS or depth or sighash_input or measure, 'a shorter signal needs a binding')
        bits = [pairing.INPUT_BITS] * self.n
        if signal_bits != SIGNAL_BITS:
            bits[0] = signal_bits
        self.pc = PairingCheck(
            fp, vk['delta'], ref.miller_loop(vk['alpha'], vk['beta']), pairing.gt_constants(vk['ic'], vk['gamma']), bits
        )

    # prover side
    def witness(
        self,
        proof: Proof,
        inputs: Sequence[int],
        sighash: bytes | int | None = None,
        siblings: Sequence[bytes | int] | None = None,
    ) -> dict[str, Any] | None:
        """The witness of the proof (A, B, C) for the public inputs, as a dict; None if the proof does not
        verify, or if the binding does not give the first input."""
        A, B, C = proof
        ensure(len(inputs) == self.n and all(0 <= a < R for a in inputs), 'public inputs')
        wit = self.pc.prover.witness([(ref.g1_neg(A), B), (C, self.vk['delta'])], inputs)
        if wit is None:
            return None
        wit.update(scalars=list(inputs))
        if self.depth:
            if sighash is None or siblings is None or len(siblings) != self.depth:
                raise CheckFailed('the sighash and its siblings')
            wit['sighash'] = int.from_bytes(leaf(sighash), 'big')
            wit['siblings'] = [int.from_bytes(leaf(x), 'big') for x in siblings]
            if bound_signal(wit['sighash'], wit['siblings'], self.signal_bits) != inputs[0]:
                return None
        elif self.sighash_input:
            if sighash is None:
                raise CheckFailed('the sighash')
            wit['sighash'] = int.from_bytes(leaf(sighash), 'big')
            if bound_signal(wit['sighash'], [], self.signal_bits) != inputs[0]:
                return None
        return wit

    def _with_siblings(self, main: Any, siblings: Any) -> list[Any]:
        return [main, siblings] if self.depth else [main]

    def witness_type(self) -> str:
        main = f'({_words_type(self.n)} * {pairing.witness_type()})'
        return f'({main} * {_words_type(self.depth)})' if self.depth else main

    def witness_bits(self) -> int:
        return 256 * (self.n + self.depth) + pairing.witness_bits()

    def witness_value(self, wit: dict[str, Any], pad: int = 0) -> dict[str, WSpec]:
        """The witness dict as harness value specs, by witness node: w_in, the leaves, Q and the padding."""
        W = lambda ws: wbalanced([wv(256, x) for x in ws])
        main = wpair(W(wit['scalars']), pairing.witness_value(wit))
        w_in = wpair(main, W(wit['siblings'])) if self.depth else main
        return {'w_in': w_in, **pairing.witness_nodes(wit), **Padding.value(pad)}

    def witness_shape(self) -> list[Any]:
        return self._with_siblings([words(self.n), pairing.witness_shape()], words(self.depth))

    def num_input(self, wit: dict[str, Any]) -> list[Any]:
        """The witness dict as the nested value `verify` takes on the numeric backend."""
        main = [wit['scalars'], pairing.witness_num(wit)]
        if self.sighash_input:
            return [main, wit['sighash']]
        return self._with_siblings(main, [wit.get('sighash'), wit.get('siblings')])

    # the verifier
    def verify(self, acc: Any) -> Term:
        """All checks on the witness accessors `acc` (nested like witness_shape).  Sym: a unit-typed E
        over the witness environment; Num: runs the checks on the values."""
        be = self.be
        if is_sym(be):  # in an environment of main alone
            main_bits = self.witness_bits() - 256 * self.depth
            out = be.with_env(be.proj(balanced_paths(len(acc))[0], main_bits), self.witness_shape()[0], self.checks)
        else:
            out = self.checks(acc[0])
        if self.depth:
            bind = self.binding(acc[0][0][0], acc[1])
            if is_sym(be):
                out = be.checks([out, bind])
        elif self.sighash_input:
            bind = self.binding(acc[0][0][0], [] if is_sym(be) else (acc[1], []))
            if is_sym(be):
                out = be.checks([out, bind])
        if not is_sym(be):
            return 0
        self.padding = Padding(be)
        pad = self.padding.program()
        self.parts['padding'] = pad.c
        return be.checks([out, pad])

    def checks(self, main: Any) -> Term:
        """The pairing check on (-A, B, C) and the public inputs, and the range checks of the inputs."""
        be, cv = self.be, self.cv
        if is_sym(be):
            (scalars, ((pts, ac), rz)), leaves, q = main, None, None
        else:
            scalars, ((pts, ac), (rz, (leaves, q))) = main
        chk = self.pc.program({'x': [Val(a, R - 1) for a in scalars], 'words': scalars}, pts, ac, rz, leaves, q)
        ranges = [cv.lt_const_check(Val(a, 0), R) for a in scalars]
        if not is_sym(be):
            return 0
        self.parts = dict(self.pc.parts)
        self.parts['range checks'] = sum(v.e.c for v in ranges)
        return be.checks([chk] + [v.e for v in ranges])

    def binding(self, a1: Term, siblings: Any) -> Term:
        """The first public input equals the masked root of the path from the sig_all_hash jet through
        the siblings.  Num: siblings is (sighash, siblings)."""
        be = self.be
        if not is_sym(be):
            sighash, sibs = siblings
            ensure(bound_signal(sighash, sibs, self.signal_bits) == a1, 'transaction binding failed')
            return 0
        out = root_check(be, a1, siblings, self.signal_bits)
        self.parts['binding'] = out.c
        return out

    def program(self) -> E:
        """Sym: the unit-typed E of the whole verifier over the witness environment."""
        self.be.env[0] = self.witness_bits()
        return self.verify(self.be._unpack('', self.witness_shape()))

    # the budget
    def cost(self, estimate: int, pad: int) -> int:
        """The cost of a spend with `pad` blocks of padding: compile's estimate counts every group."""
        return estimate - self.padding.saved(pad)

    def pad_for(self, estimate: int, program_bytes: int, witness_bytes: int, slack: int = 64) -> int:
        """The fewest blocks of padding whose budget covers the cost, given the pruned program's and the
        witness's bytes without padding (lower bounds; `slack` bytes are taken off besides)."""
        for blocks in range(2**PAD_GROUPS):
            if budget_ok(self.cost(estimate, blocks), program_bytes - slack, witness_bytes + PAD_BLOCK * blocks):
                return blocks
        raise CheckFailed('the padding cannot cover the cost')

    @classmethod
    def compile(
        cls,
        vk: VerifyingKey,
        depth: int = 0,
        sighash_input: bool = False,
        signal_bits: int = SIGNAL_BITS,
        measure: bool = False,
    ) -> tuple[str, Groth16, int]:
        """The verifier of a key: (program text, its generator, cost bound in mWU with every group of
        padding taken)."""
        be = Sym(0)
        g = cls(Fp(be), vk, depth=depth, sighash_input=sighash_input, signal_bits=signal_bits, measure=measure)
        body = g.program()
        be.em.define('w_in', 'witness', f'_ -> {g.witness_type()}')
        be.em.define('main', f'comp w_in ({body.t})')
        # each witness node is read once: a spender may unshare a node and give each copy its own value
        uses = be.em.tree_uses()
        nodes = [name for name, expr, _ in be.em.defs if expr == 'witness']
        ensure(len(nodes) == 2 + pairing.N_STEPS + 1 + PAD_GROUPS, 'the witness nodes')
        ensure(all(uses.get(name) == 1 for name in nodes), 'a witness node is read more than once')
        return be.em.text(), g, 2 * (100 + g.witness_bits()) + body.c


def _words_type(n: int) -> str:
    return Tbalanced(['2^256'] * n)
