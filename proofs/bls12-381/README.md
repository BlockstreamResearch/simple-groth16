# BLS12-381 proofs (not started)

Proofs about the BLS12-381 verifiers of `groth/bls12_381/`: Groth16 first (`verifier.py`, `pairing.py`), fflonk
later (`fflonk.py`, `msm.py`). Logical root `BLS12381`: add `-Q bls12-381/theories BLS12381` to `../_CoqProject`
with the first file. Nothing here may be imported by `common/`.

## What carries over

From `common/` (root `Common`), unchanged:

- the Simplicity model (`Simplicity/`), `Cert/Lift.v`, and the translators `simpl2rocq.py`, `wit2rocq.py`;
- `Math/Prime.v`: Pocklington certificates, for p (381 bits) and r (255 bits);
- `Math/Affine.v`, `Math/GroupLaw.v`, `Math/PointGroup.v`, `Math/Hasse.v`, `Math/GroupModel.v`: y^2 = x^3 + b over
  any field, as a group, with the slope-checked model for group-order certificates. BLS12-381's E has b = 4.

From `groth16-bn254/` as a pattern, not as code: the block IR and its checker (`Cert/IR.v`), the loop invariant
(`Main/LoopInv.v`), the relations over a ring (`Pairing/Relations.v`), the fields in MathComp (`Math/Fields.v`).

## What is new

| Area | BN254 (done) | BLS12-381 (to do) | Source |
| --- | --- | --- | --- |
| F_p arithmetic | one word, `Arith/Blocks.v` | two words in base rho, Montgomery with R = rho^2, five products per term | `fp.py` |
| F_r | not needed by Groth16 | one word with less room (fflonk only) | `fr.py` |
| tower | u^2 = -1, v^3 = 9 + u | u^2 = -1, v^3 = 1 + u, w^2 = v | `ref.py` |
| flat F_p12 | w^12 - 18 w^6 + 82 | w^12 - 2 w^6 + 2 | `poly.py` |
| curves | b = 3, D-type twist | b = 4, b' = 4 (1 + u), M-type twist | `ref.py` |
| loop | 88 steps, NAF, Frobenius additions | 68 steps over \|x\| = 0xd201000000010000: 63 doublings, 5 additions, no Frobenius additions | `pairing.py` |
| loop value | the torus fraction N / D | D alone, twelve coefficients; conj(D) at the end only | `pairing.py` |
| G1, G2 orders | #E(F_p) = r | cofactors h1 = (x - 1)^2 / 3 and h2; G2 membership from the loop | `pairing.py`, `tests/test_bls_pairing.py` |
| residue witness | | LAMBDA = p - x, a multiple of r, prime to (p^6 + 1) / r | `ref.py`, `pairing.py` |

The plain-Python reference `groth/bls12_381/ref.py` is not cross-checked against py_ecc (its docstring names
`tests/test_bls12_381_ref.py`, which does not exist); `tests/test_bls_pairing.py` checks the curve facts numerically.

## Recipes

`just bls::main` (or `just main` here) writes simple-groth16's BLS12-381 Groth16 program for
`examples/multiplier_bls12381`'s key, one public input, into `build/proofs/bls12-381/main.simpl`: 8.3 MB, 142.9 M mWU
before padding, about 5 s. `just bls::translate` translates it with `common/tools/simpl2rocq.py`; `just bls::prove`
builds `theories/` once it has files.

## First gap: jets the model lacks

`translate` stops today: the program uses seven jets that `common/theories/Simplicity/Jets.v` (and the
translator's table) do not have. Counts are uses in `main.simpl`:

| jet | uses | note |
| --- | --- | --- |
| `scalar_negate` | 206 | |
| `is_zero_64` | 160 | |
| `fe_is_zero`, `scalar_is_zero` | 1 each | |
| `and_8` | 1 | |
| `sha_256_iv` | 1 | |
| `sig_all_hash` | 1 | the binding; BN254's `main` needs it too (its M7b) |

Adding them to the common model (their `jet_sem`, and the translator's table) is the first step here, and a
common one: BN254's M7b needs `sig_all_hash` as well.

## Order

As for BN254 (`../groth16-bn254/roadmap.md`): the math (fields, curves, group orders: the M6a of this curve) can
start at once on `common/`; the implementation (two-word blocks, then the step functions, then `main`) needs the
two-word block library first.

The plan, for two sessions in parallel: [CLAUDE.md](CLAUDE.md) (start here), [roadmap.md](roadmap.md) (the split,
the sync point, the merge, the join), [roadmap-impl.md](roadmap-impl.md) (track A, the program) and
[roadmap-math.md](roadmap-math.md) (track B, the math).
