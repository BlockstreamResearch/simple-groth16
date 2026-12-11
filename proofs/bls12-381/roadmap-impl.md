# Roadmap, track A: the program (implementation)

Track A proves what `main` computes: from its text to facts at z. Its end theorem is `main_impl` in `CheckImpl.v`,
closed. These are levels L0–L3, as BN254's M1–M5 (`../groth16-bn254/roadmap.md`). Read [CLAUDE.md](CLAUDE.md)
first: it has the ownership table, the copy rule, the decision log and the checklist for stopping.

Session: branch `feat/rocq-bls-impl`, worktree `simple-groth16-bls-impl/` (next to `simple-groth16/`). Commit
prefix: `bls-impl:`.

## Resume here

- **Branch:** `feat/rocq-proofs-bls`, folder `simple-groth16/` (one branch since 2026-12-10, D-G-14; the work up
  to `5954872` was on `feat/rocq-bls-impl`, merged at `e1c909a`).
- **Stopped at:** A6 done, A5 but its checks box (2026-12-11). The checker is sound (`acheck_sound`), the IR of
  `STEP_D_` compiles to its text and checks. **Next: A8** for `STEP_D_`: (1) `Functions/StepD.v`: the abstract input
  of `STEP_D_` (core (D, se, x, y) with `B_STATE`'s bounds, the run values with KB / R2B, λ and d with U bounds),
  `acheck ir_STEP_D_ stepd_in = Some R` by `vm_compute`, so by `acheck_sound` a run's result matches R; (2) R's
  `pexpr`s at a valuation are `Relations.step`'s values over `num_ring z` (`ring` modulo q, the pattern of BN254's
  `Functions/StepD.v`); (3) the 2^384 checks (`n1401`, `n1405`): A5's check box. Then `ir2rocq.py` for `STEP_D`,
  `STEP_A`, `STEP_DG`, `STEP_DGE`, `AZ`, `QCHUNK` (justfile `ir_functions`). Check: `cd proofs && just bls::prove`
  (`bls12-381: built 23 files`).
- **Published for track B:** Pairing/Relations.v at c47f2f3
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
| `Pairing/Relations.v` | `Pairing/Relations.v` (from `ring_ops` on; the F_p2 helpers and constants are in `Base/Params.v`) | `pairing.relations` for BLS: D alone (no N), the ring ops `even`, `full`, `conj_full`, `conj_sub`, M-type lines times w³, additions D·(a_c + w)·l_B·l_C, window factors a − w, `last_relation`, `combine` with r2, `COMMIT` | proven |
| `Tests/RelationsTest.v`, `tools/rel2rocq.py` | same names | the BLS fixture's witness | proven |
| `Arith/Constants.v` | `Arith/Constants.v` | q (381 bits); ρ = p_s, n_s, R = ρ², C1 = −q⁻¹ mod ρ; `CRT_RANGE` = ρ·n_s; `FOLD` (A_t, B_t), t < 16 | proven |
| `Arith/Montgomery.v` | `Arith/Montgomery.v` | two Montgomery steps; both divisions exact; Z ≡ X·Y·R⁻¹ (mod q), with Z's bound; the fold keeps the residue | proven |
| `Arith/Blocks.v` | `Arith/Blocks.v` | rewritten after `fp.py`: two-word values, a term's 5 or 4 products, the columns, reduction, fold, `plus`/`minus`, `lin`, neg/sub with a multiple of q, the zero and equality checks, the 2^384 check | todo |
| `Examples/FpMulCorrect.v` | `Examples/FpMulCorrect.v` | the pilot: one two-word product, generated by `tools/fp_mul.py` (D-A-07) | proven |
| `Tests/BlocksMain.v` | `Tests/BlocksExport.v`, and the justfile's `samples` list (nodes cut with `simpl2rocq.py --only`) | the blocks are `main`'s text, by conversion | todo |
| `Cert/IR.v`, `Cert/Decompile.v`, `Cert/Guards.v` | same names | `AWord` with two bounds (b0, b1); the block cases of `Blocks.v`; the 2^384 guard in place of `TOP2` | todo |
| `Pairing/Bounds.v` | `Pairing/Bounds.v` | `B_STATE`, `KB`, `GB`, `R2B`, `RAW` (`pairing.folded`) | proven |
| `Functions/Eval.v`, `Functions/QChunk.v` | same names | `az_body` (a(z)) and `qchunk_body` | todo |
| `Functions/StepD.v`, `Functions/StepA.v` | same names | the doubling and addition bodies (commit / takes g / last variants) | todo |
| `Pairing/Bridge.v` | `Pairing/Bridge.v` | each body's spec is one `Relations.step` at z | todo |
| `Main/Steps.v`, `Main/Loop.v`, `Main/Bodies.v`, `tools/loop2rocq.py` | same names | 68 steps; kinds from `Base.Params.STEPS`; commits from `COMMIT` | proven |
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

- [x] Add `scalar_negate`, `is_zero_64`, `fe_is_zero`, `scalar_is_zero`, `and_8` and `sha_256_iv` to
  `../common/theories/Simplicity/Jets.v` (their `jet_sem`, after Simplicity's spec and simplicity-sys 0.8's C), and
  to `../common/tools/simpl2rocq.py`'s table. Test the arithmetic ones by computation against Python, in a new
  file `../common/theories/Tests/JetTests.v` written by `gen_tests.py`.
  Done: `Jets.v` (constructors `ScalarNegate`, `ScalarIsZero`, `FeIsZero`, `IsZero64`, `And8`, `Sha256Iv`; lemmas
  `scalar_negate_word`, `scalar_is_zero_word`, `fe_is_zero_word`, `is_zero_64_word`, `and_8_words`,
  `sha_256_iv_unit`), `simpl2rocq.py`'s table, `gen_tests.py --jets` → `Tests/JetTests.v` (51 examples, the IV from
  the square roots of the first 8 primes), `just bls::jet-tests` (D-A-02).
- [x] `sig_all_hash`: decide how the model sees the transaction, for example as a field of the environment or as a
  section variable. **Log it as a decision**, since BN254's M7b needs the same jet. If BN254's session has already
  added it on `feat/rocq-proofs-bls`, merge that commit instead of writing a second one, and log that.
  Done: `jet_sig_all_hash` is translated as `Const 8 sighash` inside `Section Tx` with `Variable sighash : Z`
  (D-A-01). BN254's session has not added it.
- [x] Check that `just bls::translate` writes `Generated/Main.v` (move its output under `theories/Generated/`, in
  `gen-impl`), and that it compiles. Record the compile time. If the padding or the binding uses a construct
  the model lacks (`assertl`, `assertr`, hidden nodes), cut it out with `--sub`/`--only` as BN254 did, and log it.
  Done: `gen-impl` writes `Generated/Main.v` (26,039 definitions, none refused, nothing cut: `main` has no
  `assertl`, `assertr`, hidden nodes); it compiles in 147 s with 13.2 GB resident (14.1 GB peak), a 205 MB `.vo`,
  so only `prove-run` compiles it (D-A-03).
- [x] Record the sha256 of the translation of the shared step bodies, once A7 has found them (as BN254's
  `functions_sha256`).
  Done: `main` has named functions after all (D-A-10); `gen-impl` translates `BITS4, DIGIT4, AZ, STEP_A, STEP_D_,
  STEP_D, STEP_DG, STEP_DGE, QCHUNK, BITS8, DIGIT8` into `Generated/Functions.v` (3,830 definitions, 1.8 s) and stops
  unless their sha256 is `functions_sha256` (`1e5f1a90…`).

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

- [x] `Pairing/Relations.v` (copy from `ring_ops` on): `pairing.relations`, `last_relation`, `frob_w`,
  `frob_even`, `parities`, `combine` and `schedule`/`COMMIT`, over `ring_ops`, which gains `full` and `conj_full`.
  `num_ring z` is `pairing.NumRing`. It imports `Base.Params` (the F_p2 helpers, `XI`, `FROB*`, `FROB_W`, `STEPS`)
  and `Base.Zp`, and nothing else from BLS12381.
  Done: `values`, `ring_ops` (+ `rfull`, `rconj_full`), `end_point`, `step`, `xpow`, `frob_w`, `frob_even`,
  `last_relation`, `relations`, `combine_rels` (r and r2 given), `parities`, `num_ring`, `deg_ring`, `shape`,
  `schedule`, `COMMIT` (written out), `commit_schedule` (= `schedule 171`), `commit_shape` (104 relations, degree
  158), `commit_count` (33 committed). It imports only `Base.Params` (D-A-04). 0.9 s.
- [x] `tools/rel2rocq.py` (copy) and `Tests/RelationsTest.v`: on the fixture's witness, the relations at z and their
  combination S are the generator's.
  Done: `relations_fixture`, `relations_fixture_length`, `combine_fixture`, `steps_fixture`
  (`Generated/RelTest.v`: 8 s; `Tests/RelationsTest.v`: 30 s; `rel2rocq.py`: 5 s).
- [x] **Publish S1:** commit, then write `Published for track B: Pairing/Relations.v at <hash>` under **Resume
  here**. After that, changes to `Relations.v` only add to it. A change to an existing definition is a decision
  entry plus a request to track B.
  Done: published at `c47f2f3` (2026-12-10).

### A4: Two-word Montgomery and a pilot (L1)

- [x] `Arith/Constants.v` (copy): q (it must equal `Base.Params.p`, by reflexivity), C1, the CRT constants, `FOLD`
  (the 16 pairs (A_t, B_t), with A_t + B_t·ρ ≡ t·2^252 (mod q) by computation), and the word facts.
  Done: `q_eq`, `q_split` (q = Q0 + Q1 ρ), `C1_spec`, `C3_spec`, `R_inv_spec`, `fold_table_ok` (the 16 pairs: A_t <
  2^250, B_t <= FOLD1 < 2^132, A_t + B_t ρ ≡ t 2^252 mod q), `FOLD0_bounds` (< 2^253), `fold_room`, `ns_lt_ps`.
- [x] `Arith/Montgomery.v` (copy): the two-step reduction. Both divisions are exact; the result is
  Z ≡ X·Y·R⁻¹ (mod q); the bound on Z is the one fp.py's docstring gives. The fold keeps the residue, and after
  it the first word is below 2^253 and the second below 2^137.
  Done: `reduce2` (the jets' computation on the columns' residues, in `Fp._reduce`'s order), `reduce2_spec`
  (Z ρ² = c0 + 2^128 h + ρ c1 + ρ² c2 + ρ² z + (m + m2 ρ) q; both divisions exact through `step_exact`, `div_rho_exact`),
  `reduce2_words` (Z0 < ρ, Z = Z0 + Z1 ρ <= `red_zmax`), `reduce2_mod_q` (Z ≡ (…) R⁻¹ + z), `fold2_spec` (Z0' =
  Z0 mod 2^252 + A_t <= FOLD0, Z1' = Z1 + B_t <= Z1 + FOLD1, same residue). The hypotheses are `Fp._plan`'s
  bounds (`red_tmax`, `red_t2max` < n_s, `red_zmax` < ρ n_s). Z1' below 2^137 follows from the operands' bounds:
  A5's blocks state it (D-A-05). All closed, 0.5 s.
- [x] Pilot `Examples/FpMulCorrect.v`: cut the smallest product out of `main` (or generate one with fp.py), then
  prove that it accepts exactly the right words, as BN254's `fp_mul_correct` does.
  Done: `fp_mul_correct` (both directions, closed): the program of `tools/fp_mul.py` accepts exactly two elements
  below 2^384 with fe(a)·fe(b) = fe(E). Lemmas: `n86_eval`, `core_eval` (the reduction's stages compute
  `reduce2_lanes` on any lanes), `lanes_eval`, `zero_flag_spec`, `plan_bounds`, `body_input`, `n71_eval`;
  `fp_mul_accepts_w0`. 9.5 s.

### A5: The two-word block library (L1)

- [x] `Arith/Blocks.v`: values, then products (the column sums in CRT form, the split of Y0, the 4-product term for
  small first words, `reduce`, `fold`). Each lemma gives both words, their bounds, and the element mod q.
  Done: `Arith/Blocks.v` (the fixed parts: `core_eval`, `fin_eval`, `fold_eval`) and `Arith/Dot.v` (`dot_t`,
  `tree_eval`, `lane_eval`, `zl_eval`, `dot_spec`) (D-A-11).
- [x] Linear blocks: `lin`, `plus`/`minus` after a reduction, `neg`/`sub` with a multiple of q whose words exceed
  the operands', and the blocks that use `scalar_negate` (the negated columns).
  Done: `lin_t`, `lin_spec`, `lin_value` (`Fp._lin`'s word path, the only one `main` uses); subtracted products and
  values are part of `dot_spec`.
- [ ] Checks: the zero check (on a reduction with `fold=False`), equality, the 2^384 check (`is_zero_64` on the top
  half of the second word), `lt_const` for a_i < r, `fe_is_zero` and `scalar_is_zero` where `main` uses them.
- [x] `Tests/BlocksMain.v`, with a `samples` list in A's justfile section (as BN254's): definitions cut from `main`
  *are* the blocks, by conversion.
  Cover every block kind that `main` uses; list any kind that is left out.
  Done differently: whole functions, `compile ir_<F> = <F>` by conversion, the IR written by `tools/ir2rocq.py`
  (`ir_STEP_D__text`). Every `dot`/`lin` of a function is then `dot_t`/`lin_t` of its parameters.

### A6: The checker for two-word blocks (L1, gate)

- [x] `Cert/IR.v` (copy): `aval` with `AWord2 (b0 b1 : Z) (f : pexpr)`; one `blk` case, one `acheck` case and one
  soundness case per A5 block; `acheck_sound`.
  Done: `AElem b0 b1 f`, `BDot`, `BLin`, `BKonst`, `BAny`; `dcheck` recomputes `Fp._plan`'s conditions;
  `dcheck_sound`, `lcheck_sound`, `acheck_sound` (partial correctness: a block may fail), closed.
- [x] `Cert/Decompile.v` (copy): `decompile` for the new templates (do not let it grow; use `decompile_ck`), and
  `Cert/Guards.v` (the 2^384 guard, `guards_sound`).
  Replaced by `tools/ir2rocq.py` (D-A-11). The 2^384 checks are `BAny` in the IR; their meaning (the second words
  below 2^128) is taken where a body's input is checked (A8), with A5's check blocks.
- [x] **Gate:** a doubling body that does not commit must check by `vm_compute` in a few seconds. Record the time.
  If it is far slower, decide what to do (split the body, cache sub-results, or something else) and log the
  decision before A8.
  Passed: `acheck ir_STEP_D_` succeeds by `vm_compute` at once (D-A-12).

### A7: The loop's shape and its shared bodies (L0)

- [x] `tools/loop2rocq.py` (copy) and `Main/Loop.v`, `Main/Steps.v` (copy): the 68 steps rebuild the program's loop;
  step k is of kind `STEPS[k]` and commits as `COMMIT[k]`.
- [x] `Main/Bodies.v` (copy): the distinct bodies (one per `fn_of` value), and that each step uses its body. Write the
  number of distinct bodies here.
  Done: 3 shared bodies, `n7159` (D, no commit, `STEP_D_`, 31 steps), `n11830` (D, commit, `STEP_D`, 27 steps),
  `n11822` (A without windows, `STEP_A`, steps 4 and 51): `body_d_`, `body_dc`, `body_a`. 6 steps have their own
  body (computed arguments): 1, 8, 18 (additions with windows), 63, 65, 67 (committing doublings with window
  factors; 67 is the last): `main_loop_own`. `main_loop_term` (the list rebuilds `n25176`), `main_loop_kinds`.
- [x] `Pairing/Bounds.v` (copy): the generator's bounds.
  Done: `folded`, `KB`, `GB`, `R2B`, `UB`, `RAW`, `bD`..`bqz` as word pairs; `bounds_values` against the generator.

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

The decisions behind the split are D-G-01..D-G-09 in `roadmap.md`; the toolchain and G0's are D-G-10..D-G-13.

- D-A-01 (2026-12-10) **`sig_all_hash` is the constant word `Const 8 sighash`, in a section `Tx` with `Variable
  sighash : Z`.** Options: (a) a field of the environment (`Term.v`'s `env` and `eval` change); (b) a jet
  constructor carrying the hash, `SigAllHash (h : Z)`, written in a section; (c) the jet as the existing `Const`
  of a section variable. The jet's type is ONE -> TWO^256 and its value depends only on the transaction, so on
  its only input it is that word, and `Const 8 x` evaluates to it on `VUnit` (and fails otherwise, as an
  ill-typed input would). Tried (b) first: `common/theories/Cert/Lift.v`'s `jet_eq_dec` (`decide equality; apply
  Nat.eq_dec`) fails on a `Z` argument ("Unable to unify sumbool (@eq nat ..) with sumbool (@eq Z h h0)"), and
  `Lift.v` is not A's to edit; (a) changes `Term.v`, which every BN254 proof unfolds. Chose (c): only
  `simpl2rocq.py` changes. After the section, the definitions that use the jet (in `main`: `n25910` and the ones
  above it) take `sighash` as their first argument, so a theorem about `main sighash` holds for every
  transaction. `--outside` refuses to leave out a definition that reads it. BN254's M7b can use the same.
- D-A-02 (2026-12-10) **The six jets read their input as the C does, and are tested by `gen_tests.py --jets`.**
  Checked against rust-simplicity's `simplicity-sys` 0.9.0 C (`jets-secp256k1.c`, `jets.c`; the roadmap says
  0.8, the 0.9 sources are the ones on this machine, `../rust-simplicity`): `read_scalar` reduces mod n_s,
  `read_fe` mod p_s, so `scalar_is_zero a` is `a mod n_s = 0` and `fe_is_zero a` is `a mod p_s = 0`;
  `scalar_negate a` is `(−a) mod n_s`; `sha_256_iv` writes the 8 IV words, one 256-bit word (Sha256.v's `IV`);
  `and_8`, `is_zero_64` are the `AND_`/`IS_ZERO_` macros. `JetTests.v` is listed in A's `_CoqProject` block and
  rewritten by `just bls::jet-tests` (`../common/justfile` is not A's). `Sha256Tests.v` is unchanged by the new
  generator (checked by `cmp`). The generated BN254 modules are unchanged by the new translator (compared from
  line 2 on: line 1 holds the source path, which differs between worktrees).
- D-A-03 (2026-12-10) **`Generated/Main.v`, the whole of `main`, is written by `gen-impl` and compiled only by
  `prove-run`.** It compiles in 147 s and needs 13.2 GB resident (14.1 GB peak) for a 205 MB `.vo`: on this 24 GB
  machine, every `prove` from clean would pay it, and two tracks building at once could run out of memory. As in
  BN254 (`Verifier.v` only in `prove-run`), the proofs use parts cut with `--only`/`--sub`. `prove-run` compiles it
  with `rocq compile` (it is not in `_CoqProject`, because `prove` builds every `bls12-381/` line). A2 decides how
  `Run/RunVerifier.v`, which needs it, is listed.
- D-A-04 (2026-12-10) **The port of `pairing.relations`.** Only the check with B a variable point (`lines_b`, B
  fixed, serves fflonk: D-G-08). `values` has `vf` (the committed f, 12 coefficients, [] elsewhere) in place of
  BN254's `va`, and `vwin` as the a's of each step's factors. The state carries `lfl`, the last committed value,
  for `last_relation`'s conj(f). `combine_rels` takes the elements r and r2 (from_mont of the challenge's word and
  of its low 128 bits, `pairing.combine`); that they are made so from the word is A10's. `frob_w` starts from its
  first term, as the generator (BN254's from `k 0`). `COMMIT` is written out, and `commit_schedule` proves it is
  `schedule 171` over `deg_ring` (a port of `DegRing` and `_shape`). It imports `Base.Params` only (`Base.Zp` is
  not needed: the constants 2 and 3 replace BN254's `half3`).
- D-A-05 (2026-12-10) **`reduce2` is the jets' computation on integers, one function for every variant.** It
  takes the exact columns c0, h, c1, c2 and the added value z and reads only their residues (`x mod ρ`, `x mod
  n_s`), with `fadd`/`fmul`/`sadd`/`smul`/`sneg` for the jets, in the order of `Fp._reduce`'s stages a–e and
  `_finish`. A reduction without h (`has_h` false) or without z (`has_z` false) is `reduce2` with h = 0 or z = 0:
  A5 shows the shorter text computes the same words. The hypotheses are the generator's own bounds (`Fp._plan`:
  t_max, t2_max < n_s, z_max < ρ n_s), so A5 discharges them with the bounds `fp.py` computes. `fold2` selects
  (A_t, B_t) by t = Z0 / 2^252 (the program selects by the top 4 bits: A5). Rejected: one lemma per variant
  (BN254's `reduce` had one shape only). Note: n_s < ρ, so a word below ρ is not always below n_s.

- D-A-06 (2026-12-10) **`reduce2` is `reduce2_lanes` on the residues, and a generated reduction is proven equal to
  `reduce2_lanes` on any lane words.** First tried: evaluate the pilot's whole product (`n86`) symbolically on four
  witness words in one go (`cbn [eval]` and rewriting each jet). It stopped where b0 is read both whole and in
  halves (a `match encode 8 b0` that `cbn` cannot reduce, and no Ltac pattern for it), and once that was fixed
  the integer expressions grew by copying through each stage (61 s for the first Montgomery step, Z1 printed over
  thousands of lines), too large to compare with `reduce2`. Chose: split n86 into its stages (`parts`, by
  `match` on the generated term, so nothing is copied by hand), give the tree of products its own lemma (split b0,
  then join the halves with `join7`), and prove the reduction's stages over ten variables, `core_eval` (about
  4 s, `reflexivity` after the jets are rewritten). This is the trap "state lemmas for any input". `reduce2_lanes`
  takes the ten lane words; `reduce2` applies it to `x mod ρ`, `x mod n_s`, and `Montgomery.v`'s proofs are
  unchanged. A5's block lemmas will use the same split.
- D-A-07 (2026-12-10) **The pilot program is written by `tools/fp_mul.py`, a new track A tool, with `fp.py`'s own
  blocks.** Options: cut a product out of `main` (its products are inside the step bodies, with folds, sums and
  shared environments: hard to isolate), or generate one as BN254's `examples/fp_mul.py`. Chose to generate:
  `w_in` is two elements; `topz` (the 2^384 checks, as `PairingCheck.topz`) for both; then `fp.zero_check(fp.dot([(a,
  b)], minus=[E], fold=False))`, so the program uses the cut of b0 into halves (h), a subtracted constant (the z
  lanes and the offset OFF0), both Montgomery steps and the zero check. The fold is left to A5 (its own test).
  `gen-impl` writes `build/proofs/bls12-381/fp_mul.simpl` and `Generated/FpMul.v` (88 definitions, 77 jets).
- D-A-08 (2026-12-11) **Closed parts of a generated term are proven by `vm_compute`, not by `sym_eval`.** The z
  lanes of the pilot are constants only (E − E): `sym_eval` took 30 s on them (each jet rewritten on closed
  constants, with bound side goals); `vm_compute` on the whole goal takes under 1 s, as the term does not read
  its input. `sym_eval` stays for terms that read symbolic words. The pilot went from 39 s to 9.5 s.
- D-A-09 (2026-12-11) **`Generated/MainLoop.v` (the loop, 18,059 definitions) is in `prove`, with its constants.** Its
  7.1 MB are 16,640 constants, almost all the window tables (8-bit windows of a 255-bit input, 256 entries of
  six coefficients); the definitions themselves are 450 KB. It compiles in 122 s with 10.6 GB resident, once per
  clean build. Considered: a separate module for the constants (the same cost, only moved), or keeping the loop
  out of `prove` like `Main.v` (D-A-03; but A8's theorems need it). Chose to keep it; `prove` has no other large
  file, so `make -j` stays within 24 GB.
- D-A-10 (2026-12-11) **`main` has named functions; the roadmap's "It has no named functions" was wrong.** `main` defines
  `BITS4, DIGIT4, AZ, STEP_A, STEP_D_, STEP_D, STEP_DG, STEP_DGE, QCHUNK, BITS8, DIGIT8` and the padding's `PADW*,
  PAD0..PAD8`. So the BN254 plan holds as it was: the step functions are proven once each (A8), and their text is
  pinned by `functions_sha256` (A1's last box). The loop's module leaves them out (`--outside`).

- D-A-11 (2026-12-11) **A5/A6's design: blocks as text written from parameters, proven once for any operands; a
  function's IR written by a Python tool, checked by conversion.** A `dot` is a variable part (the operands' tree,
  the lanes, the z lanes: `Arith/Dot.v`, generic lemmas by induction as BN254's `crt_dot_spec`) and fixed parts
  that depend only on (h, z, fold) (`Generated/Cores.v`, proven once over variables in `Arith/Blocks.v`, as the
  pilot's `core_eval`). Considered: (a) a reflective abstract interpreter on Simplicity terms with polynomials
  mod ρ, n_s, q (no text to reproduce, but exact divisions and the fold's case tree need path-sensitive
  reasoning: a larger proof); (b) BN254's Rocq `decompile` (parsing the dot's tree, lanes and z lanes back into
  parameters is long and brittle). Chose the template approach with the parameters recorded by the generator
  itself (`tools/ir2rocq.py`, to come): the tool cannot make a wrong proof, because `compile ir = F` is checked by
  `reflexivity`. Traps met: `apply` of a lemma with a different shape (`0 <= ?x mod 2^128 < _` against a
  variable) made the unifier reduce a modulus for minutes (bounds now by goal shape, `bnd`); `rewrite <-
  !lemma` loops when the result matches again; `exact H` where H differs from the goal only by convertible
  witnesses unfolded `encode 8` (24 s; use `eexists` from H).

- D-A-12 (2026-12-11) **The A6 gate passes: `acheck` on `STEP_D_`'s IR succeeds by `vm_compute` at once.** The
  BN254 gate's question (is a checker fast enough on a doubling body?) is answered without splitting or caching:
  the IR is 6 KB, `compile ir_STEP_D_ = STEP_D_` checks in 0.2 s and `acheck` returns at once, with the new
  state's bounds equal to `Fp._plan`'s. So the A8 plan stays BN254's: one checker run per step function.

## Log

- 2026-12-10: roadmap written by the coordinator. Not started.
- 2026-12-10: track A started after G0 (`6d8fe1d`), in the same session as the coordinator (D-G-13). `just bls::prove`
  in the fresh worktree, without BN254's generated files: 17 s, `bls12-381: built 3 files`.
- 2026-12-10: A1 boxes 1–3 and A3 boxes 1–2 done (one session). `Main.v` translation 0.2 s, compile 147 s, 13.2 GB.
  `Relations.v` 0.9 s, `RelTest.v` 8 s, `RelationsTest.v` 30 s, `JetTests.v` 0.4 s. Trap: a jet constructor with a
  `Z` argument breaks `Lift.v`'s `jet_eq_dec` (D-A-01). A4's Extra High effort: the user switched to it on
  2026-12-10.
- 2026-12-10: A4 boxes 1–2 done: `Arith/Constants.v` 0.2 s, `Arith/Montgomery.v` 0.5 s, all closed. `just bls::prove`
  from clean 61 s (8 files). Traps: `rewrite A by lia || rewrite B` parses `lia || rewrite B` as A's side tactic
  (parenthesize); nested `fadd`s need flattening innermost first (`flat_adds`); `&&` in an Ltac pattern needs
  `andb`.
- 2026-12-10: A4 pilot started. `tools/fp_mul.py` → `Generated/FpMul.v` (88 definitions). `FpMulCorrect.v` so far:
  `n86_parts`, `tree_eval`, `core_eval` (compiles in about 4 s). One-shot symbolic evaluation abandoned (D-A-06).
  `just bls::prove`: 10 files.
- 2026-12-10: moved to the one branch `feat/rocq-proofs-bls` (D-G-14): track A's branch merged at `e1c909a`.
- 2026-12-11: A4 done: the pilot `fp_mul_correct` (both directions, closed under the global context, 9.5 s). Sessions for
  A4: 1 (estimate 2–3). Traps: `Ltac` names that equal constants (`E1`) cannot be intro patterns; `injection H as
  <-` substitutes the wrong way when H is `Some v = Some (input ..)` (use `subst`); `Z.div_unique_pos` states `q' = a
  / b`; `ltac:(lia)` arguments are elaborated before later evars are known (give the values).
- 2026-12-11: A7 done (and A1's last box): `Main/Steps.v`, `Main/Loop.v`, `Main/Bodies.v`, `Pairing/Bounds.v`,
  `tools/loop2rocq.py`; `Generated/Functions.v` 1.8 s, `Generated/MainLoop.v` 122 s and 10.6 GB (D-A-09). `just
  bls::prove` 132 s, 17 files. Sessions for A7: under 1.

- 2026-12-11: A5 in progress: `Generated/Cores.v` (185 definitions), `Arith/Blocks.v` 7 s, `Arith/Dot.v` 25 s (its
  `dot_spec` Qed 23 s: a kernel conversion to find later). `dot_t` equals the pilot's product by `reflexivity`.
- 2026-12-11: A6 done (gate passed, D-A-12); A5 done but its checks box. `Cert/IR.v` 1 s (`acheck_sound`,
  `dcheck_sound`, `lcheck_sound`, closed). `tools/ir2rocq.py`: 131 dots and 36 lins recorded in `main`, 4 s.
  Sessions so far for A5 + A6: about 1.
