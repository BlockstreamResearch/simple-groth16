"""snarkjs's Groth16 and fflonk JSON files for BLS12-381 (0.7.6, `"curve": "bls12381"`) as numbers and
points.  The fflonk files are those of tools/snarkjs_bls12381.mjs: snarkjs's own fflonk setup writes a key
for the wrong field on this curve.

Every point is checked as in groth/core/snarkjs.py: affine (z = 1), coordinates below p, on the curve or
the twist.  The points of G2 are checked to have order r, and so are the key's points of G1 (E(F_p) has a
cofactor here); the proof's A and C are only checked on the curve, as the verifier program does: the
pairing of a point of E(F_p) depends only on its part of order r.  The checks raise CheckFailed.
"""

from __future__ import annotations

import json
from collections.abc import Sequence
from typing import Any

from ..core.dsl import ensure
from ..core.snarkjs import FFLONK_EVALS, FFLONK_POINTS
from . import ref as B

CURVES = ('bls12381', 'bls12-381', 'bls12_381')


def load(path: str) -> Any:
    with open(path) as f:
        return json.load(f)


def is_bls(j: Any) -> bool:
    """The JSON is a snarkjs file for BLS12-381."""
    return isinstance(j, dict) and str(j.get('curve', '')).lower() in CURVES


def g1(pt: Sequence[Any], subgroup: bool = False) -> B.G1Point:
    """A snarkjs G1 point [x, y, "1"] (decimal strings)."""
    x, y, z = (int(v) for v in pt)
    ensure(z == 1, 'a G1 point: z is not 1 (snarkjs writes affine points; it would read this one as Jacobian)')
    ensure(0 <= x < B.P and 0 <= y < B.P, 'a G1 point: coordinates below p')
    ensure(B.g1_on_curve(x, y), 'G1 point not on the curve')
    ensure(not subgroup or B.g1_in_subgroup((x, y)), 'G1 point not in the order-r subgroup')
    return (x, y)


def g2(pt: Sequence[Any]) -> B.G2Point:
    """A snarkjs G2 point [x, y, ["1", "0"]], each coordinate in F_p2 as two decimal strings."""
    ensure(all(0 <= int(c) < B.P for v in pt for c in v), 'a G2 point: coordinates below p')
    x, y, z = (B.Fp2(int(v[0]), int(v[1])) for v in pt)
    ensure(z == B.Fp2(1), 'a G2 point: z is not 1 (snarkjs writes affine points; it would read this one as Jacobian)')
    ensure(B.g2_on_curve(x, y), 'G2 point not on the twist')
    ensure(B.g2_in_subgroup((x, y)), 'G2 point not in the order-r subgroup')
    return (x, y)


def public_signals(j: Sequence[Any]) -> list[int]:
    """public.json: the public signals, each below r."""
    out = [int(v) for v in j]
    ensure(all(0 <= v < B.R for v in out), 'a public signal is not below r')
    return out


def groth16_key(j: dict[str, Any]) -> dict[str, Any]:
    """verification_key.json: alpha, beta, gamma, delta and the IC points."""
    ensure(j.get('protocol') == 'groth16' and is_bls(j), 'not a snarkjs groth16/bls12381 key')
    vk = {
        'alpha': g1(j['vk_alpha_1'], subgroup=True),
        'beta': g2(j['vk_beta_2']),
        'gamma': g2(j['vk_gamma_2']),
        'delta': g2(j['vk_delta_2']),
        'ic': [g1(p, subgroup=True) for p in j['IC']],
    }
    ensure(len(vk['ic']) == j.get('nPublic', -1) + 1, 'the key has IC points for a different number of public signals')
    return vk


def groth16_proof(j: dict[str, Any]) -> tuple[B.G1Point, B.G2Point, B.G1Point]:
    """proof.json: (A, B, C)."""
    ensure(j.get('protocol') == 'groth16' and is_bls(j), 'not a snarkjs groth16/bls12381 proof')
    return (g1(j['pi_a']), g2(j['pi_b']), g1(j['pi_c']))


# fflonk
def fflonk_key(j: dict[str, Any]) -> dict[str, Any]:
    """verification_key.json: the domain's constants, C0 and [x]_2.  w3 and wr are checked to be what the
    verifier takes them for (a primitive cube root of unity; a cube root of the domain's generator w):
    snarkjs's own setup writes BN254's on every curve."""
    ensure(j.get('protocol') == 'fflonk' and is_bls(j), 'not a snarkjs fflonk/bls12381 key')
    vk: dict[str, Any] = {k: int(j[k]) for k in ('nPublic', 'power', 'k1', 'k2', 'w', 'w3', 'w4', 'w8', 'wr')}
    r = B.R
    ensure(
        all(0 <= vk[k] < r for k in ('k1', 'k2', 'w', 'w3', 'w4', 'w8', 'wr')), 'a constant of the key is not below r'
    )
    ensure(
        vk['w3'] != 1 and pow(vk['w3'], 3, r) == 1,
        'w3 is not a primitive cube root of unity (a key of snarkjs itself?)',
    )
    ensure(pow(vk['wr'], 3, r) == vk['w'], 'wr is not a cube root of w (a key of snarkjs itself?)')
    vk['C0'] = g1(j['C0'], subgroup=True)
    vk['X_2'] = g2(j['X_2'])
    return vk


def scalar(v: Any) -> int:
    """A field element as snarkjs reads one: a decimal string below 2^256, reduced mod r."""
    ensure(isinstance(v, str) and v.isascii() and v.isdigit(), 'a scalar: not a decimal string')
    x = int(v)
    ensure(x < 1 << 256, 'a scalar: not below 2^256')
    return x % B.R


def fflonk_proof(j: dict[str, Any]) -> dict[str, Any]:
    """proof.json: the 4 points (on the curve; see the module's docstring) and the 15 evaluations."""
    ensure(j.get('protocol') == 'fflonk' and is_bls(j), 'not a snarkjs fflonk/bls12381 proof')
    out: dict[str, Any] = {k: g1(j['polynomials'][k]) for k in FFLONK_POINTS}
    out.update({k: scalar(j['evaluations'][k]) for k in FFLONK_EVALS})
    return out
