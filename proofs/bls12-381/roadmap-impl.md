# Roadmap, track A: the program (implementation)

Track A proves what `main` computes: from its text to facts at z. Its end theorem is `main_impl` in `CheckImpl.v`,
closed. These are levels L0–L3, as BN254's M1–M5 (`../groth16-bn254/roadmap.md`). Read [CLAUDE.md](CLAUDE.md)
first: it has the ownership table, the copy rule, the decision log and the checklist for stopping.

Session: branch `feat/rocq-bls-impl`, worktree `simple-groth16-bls-impl/` (next to `simple-groth16/`). Commit
prefix: `bls-impl:`.

## Resume here

- **Branch:** `feat/rocq-bls-impl` (if the app gave this session another branch, write its name here).
- **Stopped at:** not started. It needs G0 ticked in [roadmap.md](roadmap.md). Next: A1.
- **Published for track B:** nothing yet. S1 is `Pairing/Relations.v`, done in A3.
- **Waiting on:** nothing. Track A needs nothing from track B.

## Independence: no math from track B

Track A can run on its own, from start to `main_impl`, even if track B never runs.

- **It needs only** `Base/` (G0) and `../common/`. It uses Stdlib's `Z`, `ring` and `lia`, and never MathComp.
- **`Pairing/` is not pairing theory.** It is named after `groth/bls12_381/pairing.py`, the Python file it ports.
  `Relations.v` lists the equations the program checks, written as integer arithmetic mod p (or over any ring
  given by its operations). `Bounds.v` holds the generator's numeric bounds. `Bridge.v` says that each step of the
  program computes one step of those equations at z. BN254's three files import only `ZArith`, `List` and `Ring`.
- **"On the curve"** means here the integer equation y² ≡ x³ + 4 (mod p) (`Base.OnCurve`), not a group.
- **`main_impl` is a complete result by itself:** if `main` accepts, these equations hold at the point z, z and r
  are the SHA-256 challenges, and the ranges and binding hold. Why these equations imply e(A, B) = … is track B's
  question, and joining the two is J1–J3 in `roadmap.md`. BN254 is in the same state today: its implementation
  side is proven, while its M6b (the math) is still open.
- **The only link to track B goes out:** A publishes `Relations.v` at S1, and B reads it. A never imports B's
  files and never waits for B.

## Requests

To the coordinator or track B. Each one gets an ID (R-A-nn), a date and its status (open, answered, dropped).

- none

## What `main` is

These were measured on 2026-12-10 at simple-groth16 `a0290b7` (the pins are in `roadmap.md`, under **Target**).

- 8,252,008 bytes and 26,039 definitions, of which 19,702 are constants (`k…`). It has 80 witness nodes: `w_in`,
  the 68 leaves `wl0`..`wl67`, `wq` (Q), `wpsel`, and the 9 padding nodes `wpad0`..`wpad8`.
- **It has no named functions.** BN254's program had `BITS8`, `STEP_D`, …; this one has only `n…` definitions. The
  shared step bodies are shared definitions, one per `pairing.PairingCheck.fn_of(k)` = (kind, commit, takes g,
  is last). Find them by sharing, as BN254's `Main/Bodies.v` found its shared bodies.
- Jet uses: `scalar_multiply` 1967, `scalar_add` 1819, `fe_multiply` 1527, `fe_add` 1376, `scalar_negate` 206,
  `eq_256` 178, `and_1` 170, `is_zero_64` 160, `verify` 99, `or_1` 85, `fe_negate` 53, the SHA-256 context jets,
  `complement_1` 7, `lt_64` 4, `eq_64` 3, `sha_256_block` 2, and one use each of `sig_all_hash`, `sha_256_iv`,
  `scalar_is_zero`, `fe_is_zero`, `and_8`. **The model lacks these seven:** `scalar_negate`, `is_zero_64`,
  `fe_is_zero`, `scalar_is_zero`, `and_8`, `sha_256_iv`, `sig_all_hash`.
- **Field elements** (`groth/bls12_381/fp.py`) are two words in base ρ = p_s, in Montgomery form with R = ρ². A
  product is three columns, each a CRT pair (mod ρ and mod n_s). A full term is 5 word products (Y0 is split in
  128-bit halves); with small first words it is 4. The reduction is two Montgomery steps, one per column. A *fold*
  then replaces the top 4 bits of the first word with one of 16 constants (A_t, B_t). A zero check uses a reduction
  with `fold=False`. Witness elements have their second word below 2^128 (the element is below 2^384), checked
  with `is_zero_64`.
- **The loop** (`pairing.py`): 68 steps over |x| = 0xd201000000010000, 63 doublings and 5 additions, with no
  Frobenius additions. Its state is `CORE = (D, se, x, y)` plus `so`; after the last step it is
  `(fe, fo, se, x, y)`. The commit schedule is `COMMIT = schedule(DEG_CAP = 171)`. The windows are 8 bits
  (`window_plan`); a window's factor is a − w, with a the T2 form of a GT constant. The step bounds are `B_STATE`,
  `KB`, `GB`, `R2B`, `RAW`.
- **The end:** `END = (pe, po, r4, r, z12, XE, YE)`. The relations x − x(−ψ(B)) and y − y(−ψ(B)), and
  conj(P) − P for P = D·(π(a_c) + t)·(a_τ + w). They are combined as S = S_c + r·S_s by Horner in r2 (the low 128
  bits of the challenge). The check is S(z) = Q(z)·M(z), with M(z) = z¹² − 2z⁶ + 2.
- **Outside the check:** a_i < r (255 bits); the Merkle binding (`core.binding.root_check`, which uses
  `sig_all_hash`); the padding (`fflonk.verifier.Padding`).

## Reuse map

The BN254 sources are in `../groth16-bn254/theories/` and `../groth16-bn254/tools/`. Status is one of `todo`,
`copied`, `adapted` (it compiles) or `proven`.

| BLS file | Copy from (BN254) | What changes | Status |
| --- | --- | --- | --- |
| `Run/RunVerifier.v` | `Run/RunVerifier.v` | the BLS fixture; `main` only (BLS has no export) | todo |
| `Pairing/Relations.v` | `Pairing/Relations.v` (from `ring_ops` on; the F_p2 helpers and constants are in `Base/Params.v`) | `pairing.relations` for BLS: D alone (no N), the ring ops `even`, `full`, `conj_full`, `conj_sub`, M-type lines times w³, additions D·(a_c + w)·l_B·l_C, window factors a − w, `last_relation`, `combine` with r2, `COMMIT` | todo |
| `Tests/RelationsTest.v`, `tools/rel2rocq.py` | same names | the BLS fixture's witness | todo |
| `Arith/Constants.v` | `Arith/Constants.v` | q (381 bits); ρ = p_s, n_s, R = ρ², C1 = −q⁻¹ mod ρ; `CRT_RANGE` = ρ·n_s; `FOLD` (A_t, B_t), t < 16 | todo |
| `Arith/Montgomery.v` | `Arith/Montgomery.v` | two Montgomery steps; both divisions exact; Z ≡ X·Y·R⁻¹ (mod q), with Z's bound; the fold keeps the residue | todo |
| `Arith/Blocks.v` | `Arith/Blocks.v` | rewritten after `fp.py`: two-word values, a term's 5 or 4 products, the columns, reduction, fold, `plus`/`minus`, `lin`, neg/sub with a multiple of q, the zero and equality checks, the 2^384 check | todo |
| `Examples/FpMulCorrect.v` | `Examples/FpMulCorrect.v` | the pilot: one two-word product cut from `main` | todo |
| `Tests/BlocksMain.v` | `Tests/BlocksExport.v`, and the justfile's `samples` list (nodes cut with `simpl2rocq.py --only`) | the blocks are `main`'s text, by conversion | todo |
| `Cert/IR.v`, `Cert/Decompile.v`, `Cert/Guards.v` | same names | `AWord` with two bounds (b0, b1); the block cases of `Blocks.v`; the 2^384 guard in place of `TOP2` | todo |
| `Pairing/Bounds.v` | `Pairing/Bounds.v` | `B_STATE`, `KB`, `GB`, `R2B`, `RAW` (`pairing.folded`) | todo |
| `Functions/Eval.v`, `Functions/QChunk.v` | same names | `az_body` (a(z)) and `qchunk_body` | todo |
| `Functions/StepD.v`, `Functions/StepA.v` | same names | the doubling and addition bodies (commit / takes g / last variants) | todo |
| `Pairing/Bridge.v` | `Pairing/Bridge.v` | each body's spec is one `Relations.step` at z | todo |
| `Main/Steps.v`, `Main/Loop.v`, `Main/Bodies.v`, `tools/loop2rocq.py` | same names | 68 steps; kinds from `Base.Params.STEPS`; commits from `COMMIT` | todo |
| `Main/StepOk.v`, `Main/LoopInv.v`, `Main/Values.v` | same names | `step_ok` per body, `loop_inv`, `LINES`, `values_of`, `main_loop_ok` | todo |
| `Main/Windows.v`, `Main/WinStep.v`, `Main/WinSteps.v`, `Main/WinLoop.v` | same names | factors a − w (no T6 compression, no κ); the window plan's steps | todo |
| (none) | `Main/WindowsF.v`, `Main/WinStepF.v`, `Functions/T6.v`, `Functions/Words.v` | not needed: no Frobenius additions, no T6. `Words.v` only if `main` selects table entries by bits (check in A8) | – |
| `Main/Setup.v`, `Main/SetupChecks.v`, `Main/SetupEnd.v`, `Main/Start.v` | same names | on-curve checks with `Base.OnCurve.on_g1`/`on_g2` (b = 4, b′ = 4ξ); powers of z, t(z), a_c, τ, the initial D; `END` | todo |
| `Main/Horner.v`, `Main/Final.v`, `Main/FinalMain.v`, `Main/Range.v` | same names | S = S_c + r·S_s; Q(z); M(z) = z¹² − 2z⁶ + 2; the end relations; the challenges; a_i < r | todo |
| `Main/Impl.v` | `Main/Impl.v` | padding, binding, `main_impl` | todo |
| (none) | `Main/Export.v`, `tools/export.py` | not needed: no BLS export (D-G-08) | – |
| `CheckImpl.v` | `Check.v` | track A's theorems only | todo |

## Milestones

| # | Milestone | Level | Needs | Size (sessions) |
| --- | --- | --- | --- | --- |
| A1 | The missing jets; `main` translates | L0 | G0 | 1–2 |
| A2 | `main` runs in the model on the fixture | L0 test | A1 | 1 (the run may be long) |
| A3 | `Pairing/Relations.v` + differential test → **S1** | L3 spec | G0 | 1–2 |
| A4 | Two-word Montgomery + pilot | L1 | A1 | 2–3 |
| A5 | The two-word block library | L1 | A4 | 3–5 |
| A6 | The checker for two-word blocks (**gate**) | L1 | A5 | 2–3 |
| A7 | The loop's shape and shared bodies | L0 | A1 | 1–2 |
| A8 | Step specs, bridge, loop invariant, windows → `main_loop_ok` | L1→L3 | A3, A6, A7 | 3–5 |
| A9 | Setup: curve checks, start values, END | L1→L3 | A8 | 2–4 |
| A10 | Final: Horner, Q(z), the identity, the challenges, the ranges | L1→L3 | A9 | 2–4 |
| A11 | Padding, binding, `main_impl`, `CheckImpl.v` | L3 | A10 | 2–3 |

A3, A4 and A7 need only A1 (A3 needs only G0). Do A3 early so that track B is never kept waiting.

### A1: The missing jets; `main` translates (L0)

This milestone edits `../common/`, which A owns for this purpose only.

- [ ] Add `scalar_negate`, `is_zero_64`, `fe_is_zero`, `scalar_is_zero`, `and_8` and `sha_256_iv` to
  `../common/theories/Simplicity/Jets.v` (their `jet_sem`, after Simplicity's spec and simplicity-sys 0.8's C), and
  to `../common/tools/simpl2rocq.py`'s table. Test the arithmetic ones by computation against Python, in a new
  file `../common/theories/Tests/JetTests.v` written by `gen_tests.py`.
- [ ] `sig_all_hash`: decide how the model sees the transaction, for example as a field of the environment or as a
  section variable. **Log it as a decision**, since BN254's M7b needs the same jet. If BN254's session has already
  added it on `feat/rocq-proofs-bls`, merge that commit instead of writing a second one, and log that.
- [ ] Check that `just bls::translate` writes `Generated/Main.v` (move its output under `theories/Generated/`, in
  `gen-impl`), and that it compiles. Record the compile time. If the padding or the binding uses a construct
  the model lacks (`assertl`, `assertr`, hidden nodes), cut it out with `--sub`/`--only` as BN254 did, and log it.
- [ ] Record the sha256 of the translation of the shared step bodies, once A7 has found them (as BN254's
  `functions_sha256`).

### A2: `main` runs in the model on the fixture (L0 test)

- [ ] `gen-impl` writes the fixture's witness with `../../tools/groth16_snarkjs.py witness` (from
  `examples/multiplier_bls12381`'s `proof.json`, `public.json`, with `--leaves leaves.json` and the `--pad` that
  `tests/test_bls_example.py` uses), then translates it with `../common/tools/wit2rocq.py` into
  `Generated/Witness.v`.
- [ ] `Run/RunVerifier.v` (copy): `main` accepts the fixture's witness, as the Bit Machine does. Run it by the
  `prove-run` recipe, not by `prove`. If the run takes more than about 60 minutes, stop it, log the time and the
  memory used, and leave this box as optional (a decision).
- [ ] The `_other_sighash` files are a second valid spend with another sighash (`tests/test_bls_example.py` runs
  both). `main` accepts it as well, with its own sighash.

### A3: `Pairing/Relations.v` and its differential test → S1 (L3 spec)

- [ ] `Pairing/Relations.v` (copy from `ring_ops` on): `pairing.relations`, `last_relation`, `frob_w`,
  `frob_even`, `parities`, `combine` and `schedule`/`COMMIT`, over `ring_ops`, which gains `full` and `conj_full`.
  `num_ring z` is `pairing.NumRing`. It imports `Base.Params` (the F_p2 helpers, `XI`, `FROB*`, `FROB_W`, `STEPS`)
  and `Base.Zp`, and nothing else from BLS12381.
- [ ] `tools/rel2rocq.py` (copy) and `Tests/RelationsTest.v`: on the fixture's witness, the relations at z and their
  combination S are the generator's.
- [ ] **Publish S1:** commit, then write `Published for track B: Pairing/Relations.v at <hash>` under **Resume
  here**. After that, changes to `Relations.v` only add to it. A change to an existing definition is a decision
  entry plus a request to track B.

### A4: Two-word Montgomery and a pilot (L1)

- [ ] `Arith/Constants.v` (copy): q (it must equal `Base.Params.p`, by reflexivity), C1, the CRT constants, `FOLD`
  (the 16 pairs (A_t, B_t), with A_t + B_t·ρ ≡ t·2^252 (mod q) by computation), and the word facts.
- [ ] `Arith/Montgomery.v` (copy): the two-step reduction. Both divisions are exact; the result is
  Z ≡ X·Y·R⁻¹ (mod q); the bound on Z is the one fp.py's docstring gives. The fold keeps the residue, and after
  it the first word is below 2^253 and the second below 2^137.
- [ ] Pilot `Examples/FpMulCorrect.v`: cut the smallest product out of `main` (or generate one with fp.py), then
  prove that it accepts exactly the right words, as BN254's `fp_mul_correct` does.

### A5: The two-word block library (L1)

- [ ] `Arith/Blocks.v`: values, then products (the column sums in CRT form, the split of Y0, the 4-product term for
  small first words, `reduce`, `fold`). Each lemma gives both words, their bounds, and the element mod q.
- [ ] Linear blocks: `lin`, `plus`/`minus` after a reduction, `neg`/`sub` with a multiple of q whose words exceed
  the operands', and the blocks that use `scalar_negate` (the negated columns).
- [ ] Checks: the zero check (on a reduction with `fold=False`), equality, the 2^384 check (`is_zero_64` on the top
  half of the second word), `lt_const` for a_i < r, `fe_is_zero` and `scalar_is_zero` where `main` uses them.
- [ ] `Tests/BlocksMain.v`, with a `samples` list in A's justfile section (as BN254's): definitions cut from `main`
  *are* the blocks, by conversion.
  Cover every block kind that `main` uses; list any kind that is left out.

### A6: The checker for two-word blocks (L1, gate)

- [ ] `Cert/IR.v` (copy): `aval` with `AWord2 (b0 b1 : Z) (f : pexpr)`; one `blk` case, one `acheck` case and one
  soundness case per A5 block; `acheck_sound`.
- [ ] `Cert/Decompile.v` (copy): `decompile` for the new templates (do not let it grow; use `decompile_ck`), and
  `Cert/Guards.v` (the 2^384 guard, `guards_sound`).
- [ ] **Gate:** a doubling body that does not commit must check by `vm_compute` in a few seconds. Record the time.
  If it is far slower, decide what to do (split the body, cache sub-results, or something else) and log the
  decision before A8.

### A7: The loop's shape and its shared bodies (L0)

- [ ] `tools/loop2rocq.py` (copy) and `Main/Loop.v`, `Main/Steps.v` (copy): the 68 steps rebuild the program's loop;
  step k is of kind `STEPS[k]` and commits as `COMMIT[k]`.
- [ ] `Main/Bodies.v` (copy): the distinct bodies (one per `fn_of` value), and that each step uses its body. Write the
  number of distinct bodies here.
- [ ] `Pairing/Bounds.v` (copy): the generator's bounds.

### A8: Step specs, bridge, loop invariant, windows → `main_loop_ok` (L1→L3)

- [ ] `Functions/StepD.v`, `Functions/StepA.v` (copy): each body through `acheck` keeps `B_STATE`, and its words at
  z are one step of `Relations.step` (`ring` in `Base.Zp`).
- [ ] `Functions/Eval.v` (a(z)) and `Functions/QChunk.v` (Q's chunks), if `main` computes them in the loop's bodies.
- [ ] `Pairing/Bridge.v` and `Main/StepOk.v` (copy): each step keeps `linv`, and with it the transcript.
- [ ] `Main/LoopInv.v` (copy): `loop_inv`, `shared_step_ok`.
- [ ] Windows (copy `Main/Windows.v`, `WinStep.v`, `WinSteps.v`, `WinLoop.v`, simplified): the factor a − w of each
  window at its step; check whether τ and the tables are selected by bits (if so, copy `Functions/Words.v`).
- [ ] `Main/Values.v` (copy): `LINES` (δ's fixed lines; the constants are checked against the key in J2),
  `values_of`, `main_loop_ok`.

### A9: Setup (L1→L3)

- [ ] `Main/Setup.v` (copy): the setup is cut out of `main`, and the loop starts from it.
- [ ] `Main/SetupChecks.v` (copy, without the definitions that moved to `Base/OnCurve.v`): −A and C are on E
  (`Base.OnCurve.on_g1`, b = 4), and B is on E′ (`on_g2`, b′ = 4ξ).
- [ ] `Main/Start.v` (copy): the start values at z (the powers of z, t(z), a_c and π(a_c), the initial D); then
  `main_start_ok`.
- [ ] `Main/SetupEnd.v` (copy): the `END` values (pe, po, r4, r, z12, XE, YE), and τ selected → `main_end`.

### A10: Final (L1→L3)

- [ ] `Main/Horner.v` (copy): after the loop, `se` and `so` are the Horner sums of S_c and S_s in r2, so
  S = S_c + r·S_s.
- [ ] `Main/Final.v`, `Main/FinalMain.v` (copy): Q(z) from `wq`'s chunks; the zero check of S(z) − Q(z)·M(z); the
  end relations (x and y of −ψ(B), conj(P) − P); r and z recomputed with SHA-256 from the transcript →
  `main_final_identity`, `main_final_hashes`.
- [ ] `Main/Range.v` (copy): a_i < r; and every witness element is below 2^384.

### A11: Padding, binding, `main_impl` (L3)

- [ ] Padding: the `wpad*`/`wpsel` part succeeds or fails independently of the check, and changes no value the
  check reads (read `fflonk.verifier.Padding` first).
- [ ] The binding: `root_check` with `sig_all_hash` (from A1): the public input is the leaf bound to the
  transaction. Each witness node is used once in the tree unfolding (by computation), so the environment by name
  is sound.
- [ ] `Main/Impl.v` (copy): `main_impl`: acceptance implies the curve checks, a_i < r, the committed words below
  2^384, combine of the relations at z = Q(z)·M(z), r = SHA(transcript), z = SHA(r, Q), and the binding. Its
  assumptions on the witness's types are as in BN254 (`words_ok`, `leaves_typed`). State it with the names of
  `Base/` and `Pairing/Relations.v` only, so that J1 can compose it with B's theorems.
- [ ] `CheckImpl.v` (copy `Check.v`'s pattern): `Print Assumptions` of the main theorems prints "Closed under the
  global context". Run `just bls::prove` from clean and record the time. **Track A done:** tell the coordinator
  in **Resume here**.

## Decisions

- none yet (the decisions behind the split are D-G-01..D-G-09 in `roadmap.md`)

## Log

- 2026-12-10: roadmap written by the coordinator. Not started.
