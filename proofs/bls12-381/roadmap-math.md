# Roadmap, track B: the math (fields, curves, pairing, spec)

Track B proves that the facts track A gets at z imply the pairing equation, with B in G2, unless a challenge was
bad. Its end theorems are `root_count` and `relations_sound`, plus the spec and the key's constants, in
`CheckMath.v`. They may rest only on the labelled axioms. This is BN254's M6a (done there), M6b and M7a (open
there). Read [CLAUDE.md](CLAUDE.md) first: it has the ownership table, the copy rule, the decision log and the
checklist for stopping.

Session: branch `feat/rocq-bls-math`, worktree `simple-groth16-bls-math/` (next to `simple-groth16/`). Commit
prefix: `bls-math:`.

## Resume here

- **Branch:** `feat/rocq-bls-math` (if the app gave this session another branch, write its name here).
- **Stopped at:** not started. It needs G0 ticked in [roadmap.md](roadmap.md). Next: B1.
- **S1 (A's `Pairing/Relations.v`):** not merged yet. B1–B7 do not need it; B8 does. When B8 is next, read A's
  **Resume here** (`git show feat/rocq-bls-impl:proofs/bls12-381/roadmap-impl.md`) for the published commit.
- **Libraries:** MathComp 2.6 (ssreflect, algebra, field; `ring`/`field` built in) is in the switch, as BN254 uses
  it. Check with `rocq --version` and a one-line `From mathcomp Require Import ssralg.` file, and log the versions.

## Requests

To the coordinator or track A. Each one gets an ID (R-B-nn), a date and its status (open, answered, dropped).

- none

## Facts to rely on (from `groth/bls12_381/ref.py`, `poly.py`, `pairing.py`)

- x = −0xd201000000010000, r = x⁴ − x² + 1, p = (x − 1)²·r/3 + x (381 bits), h1 = (x − 1)²/3, #E(F_p) = h1·r = p − x.
- The tower: F_p2 = F_p[u]/(u² + 1) (p ≡ 3 mod 4); F_p6 = F_p2[v]/(v³ − ξ) with ξ = 1 + u; F_p12 = F_p6[w]/(w² − v).
- The flat form: F_p[w]/M, with M = w¹² − 2w⁶ + 2 (u = w⁶ − 1). The Frobenius t = w^p is `poly.FROB_W`, two terms.
- E: y² = x³ + 4; the twist E′: y² = x³ + 4ξ, of type M. The untwist is (x, y) ↦ (x/w², y/w³). The line through T
  with slope λ, at P, times w³: yP·w³ + c3·xP·w² + c4, with c3 = −λ and c4 = λ·xT − yT.
- #E′(F_p2) = h2·r (`pairing.TWIST_ORDER`). h2 has the prime powers 13² and 23². ψ (the Frobenius through the twist)
  is [x] on G2, and ψ − [x] vanishes on G2 only (`tests/test_bls_pairing.py` checks it prime by prime). The twist
  has odd order. At every addition k − 1 is prime to the order (`additions_avoid_q`).
- The loop: |x|'s bits give 63 doublings and 5 additions. Its endpoint must be [|x|]B = −ψ(B).
- The residue witness: Λ = p − x is a multiple of r and is prime to (p⁶ + 1)/r. With h = (p¹² − 1)/r: f^h = 1 iff
  E(f) = c′^Λ for some c′ in T2, where E(f) = conj(f)/f and c′ = (a_c + w)/(a_c − w).
- The end: P = D·(π(a_c) + t)·(a_τ + w) must be in F_p6, that is conj(P) − P = 0. P ≠ 0.

## Reuse map

The BN254 sources are in `../groth16-bn254/theories/` and `../groth16-bn254/tools/`. Status is one of `todo`,
`copied`, `adapted` (it compiles) or `proven`. Where a BN254 file imports an implementation file (`Arith.Constants`,
`Cert.Zp`, `Pairing.Relations`, `Main.SetupChecks`, `Main.Final`) only for a constant or a helper, import
`Base.Params`/`Base.Zp`/`Base.OnCurve` instead. If `Base/` lacks the constant, define it in your own file and log it. J1 checks it
against A's constant by computation.

| BLS file | Copy from (BN254) | What changes | Status |
| --- | --- | --- | --- |
| `Math/BLS12381.v` | `Math/BN254.v` | x, p, r, h1, Λ, h from `Base.Params`; the step counts (63 D, 5 A) by computation | todo |
| `Math/Primes.v`, `tools/prime_cert.py` | same names | certificates for p (381 bits) and r (255 bits); `Common.Math.Prime` unchanged | todo |
| `Math/Fields.v` | `Math/Fields.v` | ξ = 1 + u (was 9 + u); new exponents and Z-pair results for "ξ is not a cube" and "v is not a square"; card lemmas | todo |
| `Math/Flat.v` | `Math/Flat.v` | M = w¹² − 2w⁶ + 2; phi: a0 + a1·u ↦ (a0 − a1) + a1·w⁶ | todo |
| `Math/Curves.v` | `Math/Curves.v` | b = 4, b′ = 4ξ; the M-type untwist (x/w², y/w³); `on_g1_E`, `on_g2_E'` from `Base.OnCurve.on_g1`/`on_g2` (not `Main.SetupChecks`) | todo |
| `Math/Lines.v` | `Math/Lines.v` | the M-type line times w³ | todo |
| `Math/Frobenius.v` | `Math/Frobenius.v` | γ = ξ^((p−1)/6) with ξ = 1 + u; `FROB_W` from `Base.Params`; π⁶(w) = −w; untwist ∘ ψ = π ∘ untwist for the M-type map | todo |
| `Math/Constants.v` | `Math/Constants.v` | only the constants BLS uses (no κ, no T6); defined here, not imported from `Main.Final` | todo |
| `Math/CofactorPrimes.v`, `Math/GroupData.v`, `Math/GroupCerts.v`, `Math/GroupOrders.v`, `tools/group_data.py` | same names | #E(F_p) = h1·r (a cofactor now), #E′(F_p2) = h2·r; the generators; ψ = [x] on G2 | todo |
| (none) | `Math/Fp2.v` | not needed in B: it relates A's blocks to MathComp. If J1 needs it, the coordinator copies it into `Join/` | – |
| `Algebra/*.v`, `Spec/*.v`, `Keys/*.v` | no BN254 proof (BN254's M6b and M7a are open) | write new, following M6b's and M7a's boxes in BN254's roadmap | todo |
| `CheckMath.v` | `Check.v` | track B's theorems only | todo |

`common/` is used as it is: `Math/Prime.v`, `Affine.v`, `GroupLaw.v` (any field, with 2, 3, b ≠ 0: true for b = 4
and b′ = 4ξ), `PointGroup.v`, `Hasse.v` (the labelled axiom), `GroupModel.v`.

## Milestones

| # | Milestone | Level | Needs | Size (sessions) |
| --- | --- | --- | --- | --- |
| B1 | Integers and primes | L2 | G0 | 1 |
| B2 | The tower is a field | L2 | B1 | 2–3 |
| B3 | The flat form | L2 | B2 | 1–2 |
| B4 | Curves and lines (M-type) | L2 | B3 | 1–2 |
| B5 | Frobenius, ψ, constants | L2 | B4 | 2 |
| B6 | Group orders, G2 membership | L2 | B5 | 3–4 |
| B7 | The torus and the residue witness | L3 | B5 | 3–5 |
| B8 | Relations ⇒ pairing (`root_count`, `relations_sound`) | L3 | B6, B7, **S1** | 4–8 |
| B9 | Spec, Groth16 Verify, the key's constants | L4 | B8 | 3–4 |

B6 and B7 are independent of each other.

### B1: Integers and primes (L2)

- [ ] `Math/BLS12381.v` (copy `Math/BN254.v`): `Base.Params`'s p and r are the formulas in x; h1·r = p − x; Λ = p − x
  and r | Λ; |x|'s bits are 64, with 6 of them set, so `STEPS` has 63 D and 5 A (by computation).
- [ ] `tools/prime_cert.py` (copy) and `Math/Primes.v` (generated once and committed, as in BN254): `p_prime`,
  `r_prime` through `Common.Math.Prime`'s certificate checker. Record the build time.

### B2: The tower is a field (L2)

- [ ] `Math/Fields.v` (copy): F_p as `'F_pn` with pn sealed (`PNI`); `neg1_not_square` (p ≡ 3 mod 4); the F_p2
  morphism `psi2` from `Base.Params`' Z pairs; ξ = 1 + u is not a cube (ξ^((p²−1)/3) ≠ 1, computed on Z pairs); v
  is not a square; `h6_mi`, `h12_mi`, `card_F2`, `card_F6`, `card_F12`. Copy BN254's traps (unary `Pos.to_nat`).

### B3: The flat form (L2)

- [ ] `Math/Flat.v` (copy): M(w) = 0 in F_p12, since w⁶ = ξ = 1 + u gives (w⁶ − 1)² + 1 = u² + 1 = 0; `to_flat` is
  a ring morphism, and is bijective; `from_tower` is `poly.from_tower`; `to_flat_phi`.

### B4: Curves and lines, M-type (L2)

- [ ] `Math/Curves.v` (copy): `on_g1_E`, `on_g2_E'` (from `Base.OnCurve`); `b2_xi`: b′ = 4ξ; the untwist
  (x, y) ↦ (x/w², y/w³) maps E′(F_p2) into E(F_p12) (w⁶ = ξ), and it commutes with the affine formulas (`scale_*`,
  `untwist_add`, `untwist_dbl`).
- [ ] `Math/Lines.v` (copy): the untwisted line at P equals yP − λ·xP/w + (λ·xT − yT)/w³; times w³ it is
  `Relations`' line yP·w³ + c3·xP·w² + c4. State it in the flat form's terms, so that B8 can use it without
  `Relations.v`.

### B5: Frobenius, ψ, constants (L2)

- [ ] `Math/Frobenius.v` (copy): π^n(w) = t_n (`FROB_W`); π⁶(w) = −w, so π⁶ is the conjugation w ↦ −w; ψ =
  `g2_frobenius` (`FROB1_2`, `FROB1_3` from `Base.Params`); untwist ∘ ψ = π ∘ untwist; ψ maps E′ to E′ and keeps
  the group law.
- [ ] `Math/Constants.v` (copy): whatever constants of the end and the windows BLS uses, each checked against its
  definition. Log any constant that must equal one in A's files (J1 checks the pair).

### B6: Group orders, G2 membership (L2)

- [ ] `tools/group_data.py`, `prime_cert.py --cofactor` (copy); `Math/CofactorPrimes.v`, `Math/GroupData.v`,
  `Math/GroupCerts.v`: the certificates for E(F_p) (order h1·r) and E′(F_p2) (order h2·r).
- [ ] `Math/GroupOrders.v` (copy): `card_E` (#E(F_p) = h1·r), `card_E'` (#E′(F_p2) = h2·r), from Hasse plus the
  generators; the twist has odd order, so no 2-torsion.
- [ ] G2 membership: on E′(F_p2), ψ(Q) = [x]Q iff Q has order dividing r. Prove it prime by prime of h2, including the
  13² and 23² parts. So the loop's end check [|x|]B = −ψ(B) gives B ∈ G2.
- [ ] `additions_avoid_q` by computation: at each addition T ≠ ±B, so the slope relation determines the slope.

### B7: The torus and the residue witness (L3)

No BN254 proof to copy: follow the boxes of BN254's M6b.

- [ ] `Algebra/Torus.v`: T2 = { f in F_p12 : conj(f)·f = 1 }, a subgroup; E(f) = conj(f)/f is in T2;
  E(a + w) = (a − w)/(a + w) for a in F_p6; a GT constant's T2 form a.
- [ ] `Algebra/Residue.v`: r | Λ and gcd(Λ, (p⁶ + 1)/r) = 1 (by computation), and the theorem: f^h = 1 iff
  E(f) = c′^Λ for some c′ in T2. The final exponentiation is 1 iff the Miller value's is (x < 0, so the pairing
  uses its conjugate).

### B8: Relations ⇒ pairing (L3; needs S1)

- [ ] **Merge S1:** `git merge <hash>` of `feat/rocq-bls-impl` at the commit A published. Log the hash. From then on,
  read A's files and never edit them.
- [ ] `Algebra/Param.v`: `Relations`' relations over `num_ring z` are the relations over the flat polynomial ring,
  evaluated at z.
- [ ] `Algebra/RootCount.v` → `root_count`: if combine(relations)(z) = Q(z)·M(z) for z = SHA(r, Q), with r =
  SHA(transcript), then each relation holds in F_p[w]/M, or r or z is a bad challenge (a root of a nonzero
  polynomial of known degree). State the bad cases explicitly.
- [ ] `Algebra/Steps.v`: the slope relations say each step is the group law on E′ (one slope; T ≠ ±B by B6), and
  each line is `Math/Lines.v`'s line.
- [ ] `Algebra/G2.v`: the end relations give [|x|]B = −ψ(B), so B ∈ G2 (B6).
- [ ] `Algebra/Sound.v` → `relations_sound`: the relations as polynomial identities imply e(A, B) = e(α, β)·
  e(L, γ)·e(C, δ) (the product of Miller values is c′^Λ times the constants, then B7), modulo exactly the labelled
  axioms in `roadmap.md`.

### B9: Spec, Groth16 Verify, the key's constants (L4)

- [ ] `Spec/BLS12381.v`: the curves, the affine Miller loop over |x| (with the conjugate for x < 0), the final
  exponentiation; `Spec/Groth16.v`: Verify in product form. Run them in Rocq on the fixture's proof, and on any
  differential cases there are. Without cases, make a few with the harness and log it.
- [ ] `tools/keys2rocq.py` and `Keys/Constants.v`: a checker, proven sound, for the key's constants that `main`
  uses: δ's fixed lines (`pairing.fixed_lines`), the (α, β) value, the window constants (T2 form of e(IC_i, γ)
  products), and the τ table. Here they are checked against the key. J2 checks that `main`'s constants are these.
- [ ] `CheckMath.v`: `Print Assumptions` of `root_count`, `relations_sound` and the key checker lists exactly the
  labelled axioms. **Track B done:** tell the coordinator in **Resume here**.

## Decisions

- none yet (the decisions behind the split are D-G-01..D-G-09 in `roadmap.md`)

## Log

- 2026-12-10: roadmap written by the coordinator. Not started.
