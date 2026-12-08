"""BLS12-381's scalar field r for the fflonk verifier: the one-word arithmetic of core/fp.py with less room.

r has 255 bits (0.453 of 2^256), where BN254's primes have 254 (0.19): a CRT accumulator, bounded by
(n_s - r) p_s, holds one product of two reduced values where BN254's holds a dozen.  Fr is core's Fp with
the two operations of straight-line code (frprog.py) cut to fit: a sum of products, or of constant
multiples, that exceeds the accumulator is reduced in parts, and the parts are added by a reduction of
their own (each times the constant 1, which is small: R mod r is 0.094 of 2^256).  The bounds are
checked as everywhere, when the program is generated.

A bound value is kept below KB = 1.21 r: what normalising any word gives.
"""

from __future__ import annotations

from collections.abc import Sequence
from typing import Any

from ..core import fp as core
from ..core.dsl import ensure
from ..core.fp import Field, Val
from . import ref

FR = Field(ref.R)
HINT_MAX = 2**255 - 1  # a hint (an inverse) is a word with its top bit 0


class Fr(core.Fp):
    """Operations modulo r over a backend."""

    KB = ref.R * 121 // 100  # frprog: the bound of a bound value

    def __init__(self, be: Any) -> None:
        super().__init__(be, FR)

    def _parts(self, items: Sequence[Any], bound: Any) -> list[list[Any]]:
        """The items in order, in the fewest runs whose bounds each fit a CRT accumulator."""
        parts: list[list[Any]] = []
        total = 0
        for it in items:
            b = bound(it)
            ensure(b < self.F.CRT_MAX, 'one term exceeds the CRT accumulator')
            if parts and total + b < self.F.CRT_MAX:
                parts[-1].append(it)
                total += b
            else:
                parts.append([it])
                total = b
        return parts

    def reduce_dot(self, pairs: Sequence[tuple[Val, Val]]) -> Val:
        parts = self._parts(pairs, lambda t: t[0].hi * t[1].hi)
        if len(parts) == 1:
            return super().reduce_dot(pairs)
        return self.lin_const([(super(Fr, self).reduce_dot(p), 1) for p in parts])

    def lin_const(self, terms: Sequence[tuple[Val, int]]) -> Val:
        parts = self._parts(terms, lambda t: t[0].hi * self.F.to_mont(t[1] % self.P))
        if len(parts) == 1:
            return super().lin_const(terms)
        return self.lin_const([(super(Fr, self).lin_const(p), 1) for p in parts])
