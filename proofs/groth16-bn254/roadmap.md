# Roadmap: Rocq proofs of the Groth16 verifier

The milestones, and what is done. Tick a box when its step is done, and add one line on what was found under
**Log**, so that a new session can resume from this file alone. Each level is proved from the *statements* of the
level below, never from its code.

## Resume here

- **Where:** `proofs/groth16-bn254/` (root `BN254`) on branch `feat/rocq-proofs-bls` of simple-groth16, which merged
  `rocq-proofs` onto `origin/main` with BLS12-381 (2026-12-10). What does not depend on the curve or on Groth16 is in
  `proofs/common/` (root `Common`): the Simplicity model, `Cert/Lift.v`, `Math/{Prime,Affine,GroupLaw,PointGroup,
  Hasse,GroupModel}.v`, and the tools `simpl2rocq.py`, `wit2rocq.py`, `gen_tests.py`. Paths below are relative to
  the part's `theories/` or `tools/`. Run `just --list` in `proofs/` for the recipes.
- **Target order:** `main` first, then `export` (see **Target**). M4's functions serve both: their text is the same.
- **Stopped at:** M5 done for `export` (`export_impl`, `Main/Export.v`, from main's by `Cert/Lift.v`) and for `main` modulo its binding (M7b); `main`'s setup, final, the range check and `main_impl` (binding as a parameter, `Main/Impl.v`) done (`main_final_identity`, `main_final_hashes`, `Main/FinalMain.v`; `main_range`, `Main/Range.v`); before them, setup: its END values (`main_end`, `Main/SetupEnd.v`) and on-curve checks (`main_on_curve`, `Main/SetupChecks.v`); before that, setup then the loop from main's input words (`main_start_ok`, `Main/Start.v`). The loop as a whole: `main_loop_ok` (`Main/Values.v`): a run of the loop that
  succeeds ends in `Relations`' state at z, for the witness's values (`values_of`) and the program's line constants
  (`LINES`), given `leaves_typed w` (each leaf has its declared type), `0 <= X < 2^256` and `m1_ok` (from commit
  `fd4b25b` on).
  Proven: the loop's shape (`Main/{Steps,Loop}.v`: 88 steps rebuild the program, step kinds, commits); the shared
  bodies (`Main/Bodies.v`); each shared step keeps the invariant (`Main/StepOk.v`: `step_d_ok`, `step_dc_ok`,
  `step_ap_ok`, `step_am_ok`, with `n1501_neg`: `n1501` is −Y_B); the induction (`Main/LoopInv.v`): `loop_inv`
  (if every step keeps `linv`, a run of the loop that succeeds ends in a state matching `fold_left pstep ksteps`,
  i.e. `Relations.step`'s fold at z with se, so the program's Horner sums) and `shared_step_ok` (the shared steps
  keep `linv`, given `leaf_ok n`). `linv` now fixes run_rest's last part to a section variable `mo`.
  Windows: `Main/Windows.v` (one window: `wcall_ok` = `select_const` + `T6`; κ at ζ; `wfac_ok`: κ, the windows,
  then fin's products by `acheck`; `t6_wf`: T6's results are `wf1`/`wf2` at z), `Main/WinStep.v` (`step_wa_ok`:
  an A± step with windows keeps the state, given `fin_ok l R`), `Main/WinSteps.v` (steps 39, 46, 52, 67, 76: body
  equation, tables `wok`, `acheck`, `fin_ok` by `fin_tac`), `Main/WinLoop.v` (`win_step_ok`, `step39_ok` ..
  `step76_ok`: `step_ok` with `mo = VPair m1 (encode 8 X)`, given `0 <= X < 2^256` and `wleaf_ok k kd l d`).
  F1, F2: `Main/WindowsF.v` (the window factors with env ((X, z), (z^2, zeta)), no base), `Main/WinStepF.v`
  (`step_wf_ok`; F1's point is m1, which `m1_ok` says is psi(B) at z; F2's is (X_B * N(FROB1_2), Y_B), by
  `frob2_x`, `frob2_y`), their instances in `WinSteps.v` and `step86_ok`, `step87_ok`, `steps_ok` in `WinLoop.v`.
  Values: `Main/Values.v`: `LINES` (each step's constant, 4 words below p, as `wentry`, by computation),
  `values_of P B C ac tau w X` (lambda, a: `fe` of the leaves' words; windows: the tables at X's bytes),
  `leaf_ok_all`, `wleaf_gen` (the step lemmas' premises), `main_steps_ok`, `main_loop_ok`.
  Horner: `Main/Horner.v`: `horner_loop`, `combine_relations` (item (4) below). Transcript: item (3) below.
- **On-curve checks (done):** `Main/SetupChecks.v`: `setup_on_curve` (a run of `main_setup` that succeeds has
  −A, C on E: y^2 = x^3 + 3 and B on E': y^2 = x^3 + b', b' = `TWIST_B` = 3/ξ, in `sr_in`'s variables 1–8) and
  `main_on_curve` (the same for `input_of W`, rho i = `fe (W i)`). How: `Cert/IR.v`'s `BEq` (the program's
  `eq_check`: `Verify` of `is_zero_flag` of `sub`), `BUnder q b`, `cfacts` and `cfacts_sound` (the equations a
  run that succeeds satisfies mod p); `Cert/Decompile.v`'s `decompile_ck` (eq-check template + Comp/Pair/Take/Drop
  recursion, on top of `decompile`, which must not grow: 175 MB .vo); `setup_ck` (the 8 lets, then the checks)
  decompiles to `ck_ir` (`ck_ir_ok` by reflexivity), whose 4 facts give the curve equations by `ring` in
  `Cert/Zp.v`'s setoid ring (`eqp_via`: through the fact).
- **END values (done):** `Main/SetupEnd.v`. τ comes from a 64-entry table by bits 248..253 of the public input
  word X0 (`select_const`, not aligned: bit by bit, `btree`), which the checker cannot read. So: `sh2 s t`
  (`eval_sh2`: on (τ, y), each occurrence of s on t's own input becomes `Take Iden`) takes τ's select (`tsel`, 2
  occurrences) out of `en_t`; `en2` decompiles with plain `decompile`, and `acheck` runs on (`tau_in`, `y_out`):
  τ's 6 words are the variables 17–22 (bound p − 1, `tau_tab_ok` by computation), `y_out` the 8 lets' aval
  (`y_ir`). `tsel_eval`: τ = `tau_val (tau_digit X0)` (`y_word`: the bit paths reach X0 through setup's first
  repacking layer). `setup_end_spec`: matches `en_out`; `en_out_ok`: its expressions are `end_val` (pn, −pd =
  `last_relation`'s factors without N, D; r^4, z r, z^12, z^14, z^16), by `eqp_prod4`(`_neg`) then one `ring`
  per factor (~1 min per product: the a_n are degree 70 in z; SetupEnd.vo takes ~3 min). `setup_end_ok`: the END
  values are at [false; true] of `main_setup`'s output; `main_end`: for `input_of W`, with `wtau W` (W, then τ's
  words at 17–22) as the valuation.
- **Final (done):** `Main/Final.v` (~23 s): `ID_t` (the identity check, `main_final_eq`) decompiles with
  `decompile_ck` (`Cert/IR.v` `BZero`: the program's `zero_check`, a `Verify` of the or-chain); its input's h (a
  SHA context) is never read (`Cert/Guards.v` `noread`/`setp`), Q's words are below 2^254 by `QCHUNK`'s guards
  lifted through the argument packs (`guardsp`, `cfacts_guarded`); `cfacts` gives one fact: `id_identity`. Its
  variables (`env_av`): state 0–20, c_p c_m X_B Y_B 21–24, X1 Y1 25 26, X 27, END 28–34, Q's 10 chunks 35–114
  (chunk k at 35 + 8k, Q's tree ((((0,1),(2,3)),(4,5)),((6,7),(8,9)))), r z 115 116.
  `Main/FinalMain.v` (~13 s): `rho_f`/`env_matches` (the real input matches), `final_s` (`combine_relations`, with
  `r1_eq`: FROB3_2 = ω FROB1_2, `r2_eq`: −FROB3_3 = FROB1_3, `last_rel_eq`), `final_qz`, `setup_rz`,
  `main_final_identity`, `main_final_hashes` (`eqv_ok`, `z_ctx`). Q is an assumption on the witness:
  `eval w wq VUnit = Some (q_value Qw)`, its 80 words below 2^256 (as `leaves_typed`). `loop_end` now also gives
  0 <= X < 2^256. Lessons: under a section with the `Zp` setoid ring, Z's own `ring` is shadowed (prove pure-Z
  steps outside it); `f_equal` and conversion `reflexivity` between differently spelled loop folds hang (state
  lemmas over abstract values, e.g. `final_s_val` with `en j` equations, and instantiate them).
- **Range check (done):** `Main/Range.v`: `main_range` (W 0 < r, r = `FR`).
- **main_impl (done, binding as a parameter):** `Main/Impl.v`: `main_impl` for `main_with B`, any binding term
  B (the binding uses `sig_all_hash`: M7b). Assumptions: `words_ok W` (w_in's value is (`input_of W`, e)),
  `leaves_typed w`, wq's value is `q_value Qw` with 80 words below 2^256.
- **Committed words below 2^254 (done, option (a)):** `main_impl` states a_c, every committed leaf
  (`leaf_low w n`, `Main/LoopInv.v`) and Q's words below 2^254.
- **export_impl (done, option (b) chosen 2026-12-04):** `Main/Export.v`. The export is main's check
  (`main_body` = `Comp (Pair (Comp main_setup main_final) n10965) Unit`, on main's input m) with three changes,
  found by a structural diff that expands definitions (same names can differ through their dependencies: the
  export's `n10965` is `lt_const_t [false; false]`, main's `[false]`): (1) every read p of m becomes `Take p` (the
  export's input is (m, hints)), (2) the 88 leaves `wl_i` and `wq` become projections `Drop q` of the hints,
  (3) the loop starts one `Take` deeper (its input is (a, hints)); the bodies are the same terms. Solution:
  `Cert/Lift.v`: the checker `lift tb t t'` (rules: t' = `Take t`; `Comp`/`Pair` congruence, the second part of a
  `Comp` equal, or `Comp (Pair s' (Drop Iden)) u'` (the hints passed along); `Witness n` vs `Drop q` with (n, q)
  in `tb`), `lift_ok` (sound on an env whose witness n is q of H; by `fix`: the hints rule recurses on a
  sub-subterm), `wfree`/`wfree_eval`, `collect` (the table from the two terms). `Main/Export.v`: `TB` (89
  entries, by `vm_compute`), `export_lift`, `export_wfree` (0.3 s), `henv H` (main's witness that H stands for),
  `export_main`: eval w export (m, H) = eval (henv H) main_body m, any w; `export_impl`: `impl_spec` of main's
  words with the witness `henv (L, q_value Qw)`. `Main/Impl.v`: `main_impl`'s body factored out as
  `check_impl` (about `main_body`), its conclusion named `impl_spec`. `Generated/Verifier.v` (48 s) is now built by
  `just prove`.
- **M6a (in progress, switched to on 2026-12-04, before M7b: M7b needs M6b and M7a, which need M6a):** first
  box done (BN254's integers, on Stdlib's `Z`); fields box done (`Math/Fields.v`, the first MathComp file); flat-form
  box done (`Math/Flat.v`); F_p2-helpers box done (`Math/Fp2.v`); curves box done (`Math/Curves.v`); constants box
  done (`Math/Constants.v`, `FROB_W` moved to the Frobenius box); lines box done (`Math/Lines.v`); Frobenius box done (`Math/Frobenius.v`); group-law box done (`Math/GroupLaw.v`,
  algebra-tactics, built into MathComp 2.6); group-orders box done (`Math/GroupOrders.v`). **Stopped at
  (2026-12-07):** after the group-orders box (committed); the user asked to stop there and turn to other work. Next
  (needs the user's approval): M6a's last box, the cross-check against `bn254.py`. Former open choice for the group-law box: fiat-crypto's
  `Curves/Weierstrass` (a download, needs approval) or our own proof (Stdlib's `ring`/`nsatz` do not work on
  MathComp fields, see the lines box; MathComp's `algebra-tactics` would be a download too). The fields box needed
  MathComp (**Libraries**: `coq-mathcomp-ssreflect`, `-algebra`, `-field`, pinned for Rocq 9.0.1): not installed
  in the switch yet, a download the user approves (approved and installed 2026-12-04: MathComp 2.6.0 for the
  switch's pinned Rocq 9.1.0, not 9.0.1 as written above). Plan for the fields box: F_p as MathComp's 'F_p
  with p as `Z.to_nat p` (never computed: nat is unary), its primality bridged from `p_prime` (Stdlib's `prime`
  on Z ⇔ MathComp's `prime` on nat); u²+1 irreducible as −1 is not a square (x² = −1 ⇒ x^(p−1) = (−1)^((p−1)/2)
  = −1, p ≡ 3 mod 4, against Fermat); x³ − ξ and x² − v irreducible (degree ≤ 3, no root) as ξ is not a cube
  and v not a square, by the power ξ^((p²−1)/3) ≠ 1 (v^((p⁶−1)/2) ≠ 1) computed on Z pairs and carried to
  the field by a morphism; the tower by `field/qfpoly.v`'s `{poly %/ p with mi}` (monic irreducible). First box:
  `Math/BN254.v`: p, r, t from x, `ATE_NAF` = NAF(6x+2), `STEPS` has 65 doublings and 23 additions (by
  computation); `Math/Prime.v`: Fermat's little theorem (the permutation argument), Pocklington's criterion
  (F | N−1, F² > N, a^(N−1) ≡ 1, gcd(a^((N−1)/q) − 1, N) = 1 for the primes q of F), and a checker of list-shaped
  certificates (each factor proven earlier in the list or 2), so p and r prime with no axioms (Stdlib has neither
  Fermat nor Pocklington; CoqPrime would be a download).
- **M7b (paused):** (c) M7b (the model gains `sig_all_hash`, then main = `main_with` its
  binding by reflexivity, and the binding box). Earlier plan for `main_impl` (main's
  whole run: `main = comp w_in (comp (pair (comp @O (comp X unit)) (comp (pair n10970 @OO) n10974)) unit)`, X =
  `pair (comp main_setup main_final) n10965` at path 21121); the binding (`n10970`/`n10974`, `sig_all_hash`) waits
  for M7b.
- **Earlier next-step notes:** `final` (after the loop). Done in setup: `Generated/MainSetup.v`
  (`main_setup`, main's part before the loop, path 2112111, cut out by `simpl2rocq.py --sub`; `main` also uses
  `sig_all_hash`, M7b: once the model has it, check the cut by reflexivity); `setup_start` (the loop starts on
  ((st, h), run), h = `n1488`'s value, a_c passes `TOP2`); `setup_sr_ok`, `setup_sr_spec` (the checker, with
  `BLin`, gives `sr_out`: bounds and field expressions in the input's words: public input 0, points 1–8 (−A, B,
  C), a_c 9–14, r 15, z 16); `Main/Start.v`: those expressions are the loop's start at z (`sr_st_ok`, `sr_run_ok`,
  `sr_rest_ok`, `sr_mo_ok`, by `ring`), so `setup_linv` (for any v with the input's −A, B, C, a_c: `m1_ok` and
  `linv` at ((`start_s0`, []), (0, 0)) with h, X the public input's word) and `setup_loop_ok` (setup then the
  loop: `linv` after the 88 steps, for `values_of` of the input's values); `loop_end` names that end, and
  `main_start_ok` reaches it from main's input `input_of W` (17 words, `words_ok W`: each below 2^256, an
  assumption on the input's type like `leaves_typed`), rho i = `fe (W i)` (`Prover.seal` writes the points and a_c
  by `to_mont`, and reads r, z by `from_mont`), a_c below 2^254 by `TOP2_correct` (`input_matches`).
  To do: (a) setup is done (curve checks, END values). Note for `final`: `loop_end`'s τ must be `map fe
  (tau_words (tau_digit (W 0)))`, the same τ as `main_end`'s variables 17–22. (b) after the loop (in `main`, after `n10848`): the 10 `QCHUNK`s (Q(z)),
  `n10965` (a_i < r), `n10970`/`n10974` (the zero check of S(z) − Q(z)M(z) with `combine_relations`, and the two
  hashes with `sha_256_block`: r from the transcript h of `loop_end`, z from (r, Q)).
  Earlier items, done: (1), (2) every step, and the leaves and constants (`main_loop_ok`); `leaves_typed w` stays
  an assumption about the witness (Simplicity's type check, or the model gains types).
  (3) `linv acc ht S` says S's h is `Some`-equal to ht, and `step_ok` advances ht by `tstep` (`LoopInv.v`:
  step n's leaf `leafv w n` absorbed by `sha64`, or `sha_leaf` if it commits); so `loop_inv` and `main_loop_ok`
  end with h = `fold_left (tstep w) ksteps ht0`. What those bytes are (the transcript ρ hashes) is for `final`.
  (4) `Main/Horner.v`: `horner_loop` (after the loop, se and so are `combine_rels`' even and odd sums over
  the steps' relations, in F_p) and `combine_relations` (`combine_rels` of `relations` at z is so r^2 + R3 +
  r z ((se r^2 + R1) r^2 + R2), R1 .. R3 the last three relations, as `final` computes it).
  Then, after the loop (in `main`, after `n10848`): the 10 `QCHUNK`s (Q(z)), `n10965` (a_i < r), `n10970`/`n10974`
  (`final`: the zero check and the two hashes, with `sha_256_block`), and the binding (needs `sig_all_hash`, M7b).
- **Planned after M7:** Groth16's own soundness, Level A (M9–M11), on MathComp (see **Libraries**). Not
  started; it does not change M1–M7b.
- **Background:** [README.md](README.md) (how to run, what is proven, the trusted base), simple-groth16's
  [docs/groth16.md](../docs/groth16.md) (how the verifier works), and `../docs/rocq-proof-plan.md` (an earlier
  plan by milestones).
- **Origin:** `proofs/` comes from simplicityhl-simple-groth16, branch `feat/rocq-proofs` (commit `9feb3ee`). The
  fixture is that repository's `contracts/tests/fixtures/multiplier` at `origin/main` (`fe7b75a`).

## Target

Two programs, in this order:

1. **`main`, first:** simple-groth16's raw Simplicity verifier, `main = comp w_in body`, with the proof and the
   hints in its 90 witness nodes and the Merkle binding of the public input to the transaction. It is written by
   `../tools/groth16_snarkjs.py program fixtures/multiplier/verification_key.json --values 1`, and its witness by
   `... witness <vk> proof.json public.json --leaves leaves.json` from the same fixture. (simple-groth16's
   committed `examples/multiplier/verifier.simpl.gz` is the same generator on another key, `d3bca9ad…`.)
2. **`export`, right after:** `export : (main, hints) -> 1`, the closed Groth16 verifier that
   simplicityhl-simple-groth16 imports as `extern fn groth16_verify`, written by `tools/export.py` from the same
   key. The body is the same: the key-independent functions have the same text in both, and `ClosedSym` changes
   only how the inputs arrive (the argument instead of witness nodes). So its proof reuses `main`'s.

| | |
|---|---|
| simple-groth16 revision | `3a91959fad4e6f8d0a879cf1f8672bf4880b4575` |
| fixture key (sha256 of `verification_key.json`) | `0bb99ba0fa39c895dad2e6b5de26be5e4ebf4a6a450784358954c4036e72192b` |
| `main` text (sha256), 2,758,123 bytes | `697246bc97c0c264169c96db0ad818a9459ffb8059cb1a9219f0cc13ba28e09f` |
| `main` definitions | 11,074, of which 8,910 are constants (`k…`) and 90 are witness nodes |
| export text (sha256), 2,760,958 bytes | `6ef8d4f5ae8904b39b7db1c8e9d6a06f094811864ab86d952b822a87c9147e16` |
| export definitions | 10,975, of which 8,908 are constants (`k…`) |
| key-independent functions (same text for every key, and in both programs) | `BITS8 DIGIT8 TOP2 EVAL QCHUNK T6 STEP_D STEP_D_ STEP_A` |

The final theorems, each split in two:

```
main_sound      : eval w main tt = Some tt ->
                    RelationsHold ∨ BadChallenge(ρ) ∨ BadChallenge(z)       (π and x from the witness w)
export_sound    : eval export (main, hints) = Some tt ->
                    RelationsHold ∨ BadChallenge(ρ) ∨ BadChallenge(z)
relations_sound : RelationsHold -> Groth16Verify vk x π      (modulo the labelled axioms below)
groth16_sound   : Groth16Verify vk x π -> Represents r π ->   (r: π's AGM representation over the key)
                    Circuit x (extract r)                   (M9–M11, modulo the labelled axioms below)
```

Out of scope: fflonk. Groth16's own soundness is in scope at **Level A** only (M9–M11): its algebraic core is
proven, and the AGM, q-DLog and honest setup are labelled axioms. **Level B**, the probability bound, is the
optional M12.

## Approach

Translation validation with a certificate; Python stays outside the trusted base.

1. `tools/simpl2rocq.py` imports the `.simpl`. A CMR computed in Rocq ties the term to the contract's address.
2. Lemmas proven once: the Simplicity plumbing (paths, balanced trees, `let`, `scope`, `call`, case trees), and one
   lemma per F_p block of `groth/core/fp.py` and `curve.py`, with the generator's own bound formulas.
3. `tools/cert.py` (`CertSym(ClosedSym)`) records each definition's decomposition into blocks, with bounds. A Rocq
   checker, proven sound once, validates the certificate against the imported term (`vm_compute`).
4. The specs come from the mathematics: `relations` is ported once over an abstract ring, as `pairing.relations` is.
5. Per-key constants (δ's lines, the (α,β) constant, the γ/IC tables, τ) are recomputed or checked in Rocq.
6. Groth16's soundness, Level A, follows Bailey and Miller (ePrint 2023/656): in the algebraic group model the
   verification equation is an identity of polynomials in the setup's trapdoor, and comparing coefficients gives
   a QAP witness. The step from "holds at the trapdoor" to "holds as polynomials" (q-DLog) is a labelled axiom.

Two tracks can run in parallel: **I** (implementation) is M1 → M5, and **S** (spec and math) is M6a → M6b and M7a,
then M9 → M10 → M11. They join at M7b; `groth16_sound` joins `relations_sound` at M11.

**Libraries** (decided 2026-12-02). From M6a on, the math builds on MathComp's algebra: `coq-mathcomp-ssreflect`,
`-algebra` and `-field`, and `coq-mathcomp-multinomials` for M10. Then M6a's fields are the ones M9–M10's
polynomial lemmas use, and no bridge between two F_p is needed later. Not its analysis layer (`mathcomp-analysis`:
classical axioms, an abstract reals type). M1–M5 stay on Stdlib's `Z`; one lemma in M6a relates `Cert/Zp.v`'s F_p
to MathComp's. The switch has only `rocq-core` 9.0.1 and Stdlib: install these, pinned for Rocq 9.0.1, before M6a.
SSProve (`rocq-ssprove`, game-based proofs) is not used for M1–M11: it has no curves, pairings or field towers,
and it needs the analysis layer. It is the candidate for M12 only.

| # | Milestone | Level | Track | Needs | Size (2–4 h sessions) |
|---|---|---|---|---|---|
| M0 | Baseline in simple-groth16 | – | – | – | 1 |
| M1 | Simplicity plumbing + `BITS8`, `DIGIT8`, `TOP2` | L0 | I | M0 | 1–2 |
| M2 | F_p block library + the `fp_*` pilots | L1 | I | M1 | 2–3 |
| M3 | Certificate spike, then the checker (decision gate) | L1 | I | M2 | 1–2 |
| M4 | The 9 key-independent functions | L2–L3 | I | M3, `relations` | 3–5 |
| M5 | The whole verifier: `main` first, then `export` | L3 | I | M4 | 3–5 |
| M6a | Field and curve algebra | L2 | S | M0 | 3–5 |
| M6b | Pairing-check algebra: relations ⇒ pairing equation | L3 | S | M6a | 4–8 |
| M7a | Groth16 spec + per-key constants checker | L4 | S | M6a | 2–3 |
| M7b | Wrapper, CMR, pruning, final theorem | L4 | – | M5, M6b, M7a | 2–3 |
| M8 | (moved into M5: `main` is now the first target) | – | – | – | – |
| M9 | QAP: the R1CS holds ⇔ Z_H divides A·B − C | L5 | S | M6a | 2–3 |
| M10 | Groth16's algebraic core: the AGM identity ⇒ a QAP witness | L5 | S | M9 | 2–4 |
| M11 | The fixture's circuit and key, `groth16_sound` | L5 | S | M7a, M10 | 2–3, plus the SHA-256 gadget |
| M12 | (optional) Level B: the probability bound, with SSProve | L5 | – | M7b, M11 | 10–20 |

## Milestones

### M0: Baseline in simple-groth16

- [x] Branch `rocq-proofs` from `origin/main` (`3a91959`). Copy `proofs/` from simplicityhl-simple-groth16
  (`feat/rocq-proofs`, `9feb3ee`), and the fixture from its `origin/main`.
- [x] `tools/export.py`: the closed export and its witness, copied from simplicityhl-simple-groth16's `tools/groth16.py`.
  It is byte-exact: on the old fixture key it gives the text whose sha256 the earlier plan records (`24e4c978…`).
- [x] `justfile` here: `export`, `prove`, `prove-run`, `clean`. The pilot reads `../examples/fp_mul.simpl` (it was
  the same file).
- [x] The 9 named functions have the same text in the export, in the standalone verifier
  (`examples/multiplier/verifier.simpl.gz`), and in the export of the old key.
- [x] Update the paths left from the old layout: `theories/Run/RunVerifier.v`, `tools/wit2rocq.py`, `README.md`,
  and `tools/gen_tests.py`, whose node test used the old fixture's sighash (`Tests/Sha256Tests.v` regenerated).
- [x] Rocq 9.0.1 (OCaml 4.14.2), from the Rocq Platform opam switch `CP.2025.08.0~9.0~2025.08`. It is not on PATH by
  default: run `eval $(opam env --switch='CP.2025.08.0~9.0~2025.08' --set-switch)` before `just`. Rocq 9.0 does not
  know `rocq makefile --no-rocq-package-warning`, so the justfile leaves it out.
- [x] `just prove` prints "Closed under the global context" for `reduce_exact`, `reduce_mod_p` and `fp_mul_correct`
  (about 14 s from clean, the translation included).
- [x] `just prove-run` accepts the fixture witness, and on the 11 cases whose binding holds agrees with arkworks
  (`fixture_accepted`, `cases_agree`; 9 min 56 s: `Verifier.v` compiles in about 2 min, the runs take the rest).

### M1: Simplicity plumbing (L0)

- [x] `theories/Simplicity/Layout.v`: paths (`get_path`, `at_path`, `eval_at_path`, `get_path_app`); a sub-word, and
  a wide constant as its tree of words (`get_path_word`); bits (`get_path_bit`, `eval_bit`); `checks`
  (`eval_checks`, over `pairs`) and `seq` (`eval_seq`). `let`, `scope`, `with_env` and `call` are plain
  `comp`/`pair`, which `cbn [eval]` takes apart: they need no lemma.
- [x] `balanced` trees in general (`dsl.balanced`, `balanced_paths`: `eval_bal`, `balanced_paths_get`) and
  `dsl.pairwise_sum` (`psum_forall2`), done in M2 for `crt_dot`.
- [x] `top2_check` (`top2_check_succeeds`) moved here from `Functions/Words.v`: `fp_mul` uses it too.
- [x] `select_const`: `eval_ctree` (a case tree of depth k on the nested sum reaches `leaf d`) and `eval_select`
  (on `DIGIT8` of the byte at a path). That a given table's term *is* `ctree 8 leaf 0` is checked where the table is
  used (M5).
- [x] `BITS8` and `DIGIT8` (`theories/Functions/Words.v`: `BITS8_eval`, `DIGIT8_eval`): a byte becomes its bits, and
  its value as a nested sum.
- [x] `TOP2` (`TOP2_correct`): it succeeds exactly when the 6 words are below 2^254.
- [x] `tools/simpl2rocq.py --only`: the proven functions are translated from the export on their own
  (`Generated/Functions.v`, 21 definitions), so `just prove` does not compile `Verifier.v`. The justfile's `functions`
  lists them; M5 links each to the export by `Verifier.X = Functions.X` (`reflexivity`).

### M2: F_p blocks (L1)

- [x] `theories/Arith/Blocks.v`: each block is a function on terms writing `Sym`'s text, and its lemma holds for
  any operand terms. `ew w t v X` (t computes the word X), `fe X` (its element, X R⁻¹ mod p), and `fp.py`'s
  bounds `red_hi`, `mult_at_least`. Every lemma gives the word, its bound, and its value in F_p.
- [x] Products: `reduce` (`ew_reduce`), `mul`, `sqr` (`mul_spec`, `sqr_spec`), and `crt_dot` + `reduce_dot`
  (`crt_dot_spec`, `reduce_dot_spec`) over the balanced tree of operands and the pairwise sums.
- [x] Linear: `mul_const` (so `normalize`, `to_mont`, `from_mont`), `lin_const`, `add` (so `double`), `neg`,
  `sub`. Not done: `dot`, `crt_add`, `crt_sum`, `crt_neg`: the Groth16 path never calls them (and `crt_neg` needs
  `scalar_negate`, which neither the export nor the model has).
- [x] Checks: `assert_eq_const`, `is_zero_flag`, `zero_check`, `eq_check` (`is_eq_flag` = `zero_check` of a
  `sub`), `lt_const_check` (limb by limb, `lex2`). Also `jet2_inv`: if a two-word jet ran, its operands were words.
- [x] Instead of the `fp_basic`/`fp_chain`/`fp_dot` pilots (tests with fixed words, not in the export):
  `Tests/BlocksExport.v` checks by conversion that definitions of the export *are* the blocks (`reduce_dot` of 4,
  `crt_dot` of 2, `reduce`, `neg`, `mul_const`, `lin_const`, `lt_const_check`), from `Generated/Samples.v`
  (the justfile's `samples`).
- [x] `fp_mul_correct` re-proven through the library: `main` is the blocks by conversion (`main_blocks`), and
  the proof is about 55 lines (was about 250).

### M3: Certificate spike, then the checker (decision gate)

- [x] Spike on `EVAL`, by hand over the M2 lemmas (`Functions/Eval.v`, `EVAL_spec`, closed, 1.6 s).
- [x] Look at `STEP_D_`: about 20 blocks of `fp.py` inside four `let`s (`comp (pair X iden) body`, from
  `Fp.let`/`scope`), operands at paths up to 9 deep, bounds from the `b` dict (`sample_bounds`).
- [x] Gate decided: a reflective checker over a block IR (see **Log**, 2026-12-02). The Ltac fallback is dropped.
- [x] `theories/Cert/IR.v`: the IR and `compile : blk -> term`.
  - Abstract values: `aval := AWord (hi : Z) (f : pexpr) | APair aval aval | AUnit`, where `pexpr` is a ring
    expression over the input's field elements (`PVar n | PConst c | PAdd | PMul | PNeg`).
  - Blocks `blk`: `BPath p`, `BPair a b`, `BLet a body` (compiles to `Comp (Pair a Iden) body`), `BConst c`
    (`kw c`), `BRd leaves` (`reduce_dot_t` of the balanced `Pair` of the operands), `BAdd`, `BNeg a c`,
    `BMulConst a c`, `BLin xs`, `BNorm`, and the checks (`zero_check_t`, `lt_const_t`, `top2_check`). Function
    calls (`BCall`) come with M4. Done so far: `BPath BPair BUnit BLet BConst BAdd BNeg BMulConst BRd`;
    `BRd`'s leaves are read at their paths in the operand tree (`reduce_dot_paths`), so the tree may hold more.
- [x] `acheck : blk -> aval -> option aval`: the bounds and the preconditions of each block (products below
  `CRT_MAX`, sums below `p_s`, the constants' conditions), computed by `vm_compute`.
- [x] Soundness (`acheck_sound`), by induction on `blk`, one case per block from its M2 lemma: if `acheck b A = Some R` and the
  input value matches `A` (each word within its bound, its field element the `pexpr` under the valuation), then
  `eval w (compile b) v` is a value that matches `R`. Stated for any input, so the kernel never evaluates the
  program on a concrete one (the trap `eval_tree2` in `Eval.v` avoids).
- [x] Instead of `tools/cert.py`: `Cert/Decompile.v`, `decompile : term -> option blk`, which reads the templates back
  from the term. It is not trusted (`compile ir = F` is checked by conversion), and needs no hooks in the generator.
- [x] Redo `EVAL` through the checker: `Functions/Eval.v`, same statement, the hand proof removed (0.8 s).
- [x] `STEP_D_` (`Functions/StepD.v`): `decompile` reads it, `compile ir = STEP_D_` by conversion, `acheck` on the
  loop's bounds (`Pairing/Bounds.v`, the generator's `pairing.bounds()`) in 0.1 s, and the five output bounds are
  within the input bounds (`stepd_within`): the step keeps the loop's invariant. `BLet` became `BComp`.
- [x] Gate met: the function lemmas are automatic (IR by `decompile`, check by `vm_compute`), `STEP_D_` checks in
  under a second, and a block kind is one `blk` case, one `acheck` case and one soundness case. **M3 done.**

### M4: The 9 key-independent functions

- [x] `theories/Pairing/Relations.v`: `pairing.relations` over an abstract ring (also used by M6b): `relations`,
  `last_relation`, `frob_w`, `frob_even`, `step_points`, `parities`, `combine`, over `ring_ops` (the operations
  only), and `num_ring z` (= `NumRing`). The steps come from the NAF of 6x + 2 computed in Rocq; κ, the Frobenius
  constants and t_n are copied (M6a checks them). Differential test `Tests/RelationsTest.v`: on the fixture's
  witness (`tools/rel2rocq.py`), the 128 relations at z and S equal the generator's.
- [x] The bridge (`Pairing/Bridge.v`): `stepd_step`, `stepdc_step`, `stepa_step`: on the loop's values at z (the
  valuations `stepd_val` …: the state, `run_any`, `run_commit`, λ, a, Q at z, g_N and g_D = `gfac`, the line
  constants), each step function's spec is `Relations.step` over `num_ring z`, its relations added to se and so.
  The windows: `relations` multiplies N by each window's factor in turn, the program by their product
  (`wfold_start`). **M4 done.**
- [x] `EVAL` (done in M3: `EVAL_spec`), `QCHUNK` (`QCHUNK_spec`: 8 coefficients by Horner, below 2^254), `T6`
  (`T6_spec`: σ(z) ± B2).
- [x] `STEP_D_`, `STEP_D` (`StepD.v`), `STEP_A` (`StepA.v`): each step's outputs in F_p, by `ring` modulo p
  (`Cert/Zp.v`): the slope's relation added to se (and the committed value's to so), N, D, x and y updated. Each
  keeps the loop-bound invariant `b` (`pairing.bounds()`, a fixed point of the steps).
- [x] The top-2-bit checks in the IR (`BTop2`, also under a call on a sub-tree, as the steps call `TOP2`):
  `guards_sound`, `cert_guarded`: if a function succeeds, its checked words are below 2^254.
- [x] A check that the 9 function texts are the proven ones: `just prove` stops unless the sha256 of their
  translation (`Generated/Functions.v` without its header) is `functions_sha256` in the justfile.

### M5: The whole verifier, `main` first, then `export` (L3, implementation)

The boxes below are proven on `main` first, then carried to `export`.

- [x] `main`'s 9 functions are the proven text (`just prove` checks the sha256 of their translation).
- [x] The loop's shape: `main_loop` (88 steps, generated) rebuilds the program's last step; step kinds and
  commits; the 4 shared bodies (`Main/{Steps,Loop,Bodies}.v`).
- [x] The loop induction (`loop_inv`), and the 81 shared steps keep the invariant (`shared_step_ok`, given each
  step's leaf and constants); `n1501` is −Y_B.
- [ ] `main`: `just prove` writes and translates it (as `export.py` does the export); the 90 witness nodes, each used
  once in the tree unfolding, so the by-name environment is sound (checked by computation, from M7b); the Merkle
  binding (`binding.root_check`).
- [x] `setup`: normalisation; on-curve checks of −A, B, C; the powers of z; t_n(z); a_c at z and at t_n; τ selected;
  the initial N and D. Done: setup imported (`Generated/MainSetup.v`), `setup_start` (the loop's start from it),
  `lin_const` in the IR (`BLin`), (st, run) by the checker (`setup_sr_spec`), and they are the loop's start
  (`Main/Start.v`: `setup_linv`, `setup_loop_ok`), from main's input words (`main_start_ok`), and the curve
  checks (`Main/SetupChecks.v`: `setup_on_curve`, `main_on_curve`), the END values with τ selected
  (`Main/SetupEnd.v`: `tsel_eval`, `main_end`).
- [x] The 88-step loop, by induction over `STEPS` with the invariant; the steps with windows (`win_factors`):
  every step keeps the invariant (`steps_ok`: the 81 shared, the 5 A± with windows, F1, F2); the premises from the
  witness's values and the line constants (`main_loop_ok`); the transcript h (`tstep`). What the loop still takes
  (`m1_ok`, X's range, the initial state) comes from `setup`.
- [x] `final`: `horner_end`, the zero check of S(z) − Q(z)·M(z), and ρ and z recomputed from the SHA-256 context.
  Done: the Horner sums (`Main/Horner.v`: `horner_loop`, `combine_relations`); final imported
  (`Generated/MainFinal.v`); the identity check by the checker (`Main/Final.v`: `BZero`, `guardsp`, `noread`,
  `id_identity`); on main's input (`Main/FinalMain.v`: `main_final_identity`: combine_rels of the relations at z =
  Q'(z^2) z (z^12 − 18 z^6 + 82), Q from the witness's 80 words; `main_final_hashes`: r = SHA(h), h the transcript
  after the loop, z = SHA(r, Q) as context operations).
- [x] The range checks a_i < r. Done: `Generated/MainRange.v` (main's `n10965`), `Main/Range.v`: `n10965_eq`
  (= `lt_const_t [false] FR`, by computation), `main_range` (a run that succeeds has W 0 < r, by `lt_const_spec`).
- [x] `main_impl`, then `export_impl`: acceptance ⇒ the points are on their curves, a_i < r, the committed words
  are below 2^254, Horner_ρ(relations over the numbers at z) = Q(z)·M(z) in F_p, ρ = SHA256(transcript), and
  z = SHA256(ρ, Q).
  Done for `main`, the binding as a parameter: `Main/Impl.v`: `main_with B` = comp w_in (comp (pair `main_check`
  B) unit), `main_check` (path 211) = comp @O (comp (pair (comp main_setup main_final) n10965) unit), written by
  hand from main's tree (checked by reflexivity against main's text with M7b, as the cuts); `main_impl`: curves,
  W 0 < r, combine_rels at z = Q'(z^2) z M(z), r = SHA(transcript), z = SHA(r, Q), given `words_ok W` (w_in =
  (input_of W, e)), `leaves_typed w`, wq = `q_value Qw`; and the committed words below 2^254: a_c (setup's
  `TOP2`), every committed leaf (`leaf_low`: `step_ok` and `loop_inv` now carry it, from the step lemmas'
  `step_leaf F_HI`), Q's 80 words (`id_tight_ok`, `inst_bound`). Done for `export` (no binding: the
  contract's wrapper checks it): `Main/Export.v`: `export_impl` (`impl_spec` with the witness `henv (L, Q)`, by
  `export_main` and `check_impl`). Left for `main`: main = `main_with` its binding (M7b).

### M6a: Field and curve algebra (L2)

Every fact and constant of `bn254.py`, `poly.py` and `pairing.py` that the generator takes for granted.

- [x] BN254: p, r and t from x; p and r prime (Pocklington certificates); `ATE_NAF` is the NAF of 6x+2, and
  `loop_steps()` gives 65 doublings and 23 additions. Done, on Stdlib's `Z`: `Math/BN254.v` (`p_of_x`, `r_of_x`,
  `r_trace`: r = p + 1 − t, t = 6x² + 1; `ate_naf_ok`: digits −1/0/1, non-adjacent, top digit 1, value 6x+2 (a
  NAF; its uniqueness is not needed); `steps_count`: 65 D, 8 A+, 13 A−, F1, F2); `Main/Range.v`: `FR_eq`
  (FR = r); `Math/Prime.v`: `fermat` (Stdlib has none: the permutation x ↦ a x mod q of 1..q−1), `pocklington`
  (F = ∏ q^e | N−1, F² > N, a^(N−1) ≡ 1, no prime divisor of N divides a^((N−1)/q) − 1 ⇒ N prime: each prime
  divisor d has F | d−1), `check_cert_ok` (list-shaped certificates, `Zpow_mod`, `Z.gcd`); `Math/Primes.v`
  (generated once by `tools/prime_cert.py`, not by `just prove`: 69 entries, N−1 fully factored down to 2;
  36 s): `p_prime`, `r_prime`.
- [x] Fields: F_p2 = F_p[u]/(u²+1) (p ≡ 3 mod 4), F_p6 = F_p2[v]/(v³−ξ) with ξ = 9+u not a cube, and
  F_p12 = F_p6[w]/(w²−v) with v not a square are fields. Done in MathComp: `Math/Fields.v`. F_p = `'F_pn`, pn
  = `Z.to_nat p` sealed in a module (`PNI`: nat is unary, so nothing may unfold or simplify it), prime by
  `pn_prime` (from `p_prime`); `neg1_not_square` (Fermat, p = 4j+3), `h2_mi`; `psi2` maps `Relations`' Z pairs
  (`f2mul`, `f2powp`) into F_p2 (`psi2_mul`, `psi2_pow`, injective on reduced pairs: `psi2_inj`);
  `xi2_not_cube`: c³ = ξ ⇒ ξ^((p²−1)/3) = c^(#F_p2 − 1) = 1 (or 0), against the pair `R3` that
  `f2powp XI E3` computes (vm_compute, 4 s); `h6_mi`; `v6_not_square`: c² = v ⇒ 1 = v^(3·E6) = ξ^E6 (v³ = ξ in
  F_p6, E6 = (p⁶−1)/6), against `R6` (11 s); `h12_mi`; all three by `cubic_irreducible` (size ≤ 4, no root);
  `card_F2`, `card_F6`, `card_F12`. Trap: a goal holding `Pos.to_nat E` (a unary 2^1500) hangs under `/=`, a
  `//` that tries conversion, or a `!rewrite` that tries one match too many: abstract it (`move: (Pos.to_nat E6)`)
  or make each rewrite explicit.
- [x] Flat form: F_p[w]/M with M = w¹²−18w⁶+82 is isomorphic to the tower (`poly.from_tower`, `to_tower`, `phi`).
  Done: `Math/Flat.v`. `M_root`: M(w) = 0 in F_p12, as w⁶ = v³ = ξ = 9 + u, so M(w) = (w⁶ − 9)² + 1 = u² + 1
  (`w12_sq`, `w12_6`, `U_sq`, `quad_id`). `to_flat` (r ↦ r(w), F_p embedded by `E` = the three `qpolyC`s; MathComp's
  `horner_morph`) is a ring morphism on {poly %/ M} (`to_flatD`, `to_flatM`, `to_flat1`, `to_flatX`; through `mod M`
  by `rdivp_eq` and `M_root`). `from_tower` = `poly.from_tower` (`phi_p` = `poly.phi`: a0 + a1 u ↦ (a0 − 9 a1) +
  a1 w⁶; u^a v^b w^c ↦ (w⁶ − 9)^a w^(2b+c)); `from_towerK`: to_flat ∘ from_tower = id, from each level's expansion
  x = Σ x_i qX^i (`qpoly_expand`, by `in_qpoly_comp_horner`); then both have p¹² elements, so `to_flat_bij`,
  `to_flatK` (`poly.to_tower` is to_flat in coordinates); `to_flat_phi`: phi agrees with the tower's F_p2.
  Traps: after an `rmorph*` rewrite the function is the canonical-structure coercion, so lemmas stated on plain
  `horner_morph` no longer match (restate them at `{rmorphism _ -> _}`: `hmC`, `hmX`); a term rewritten through
  `qpolyC h6` carries `{poly %/ h2}`'s ring instance, not F2's (restate at that type); `-[6%N]/(2*3)%N` also
  rewrites the 6 inside a unary 9 (use `have ... by rewrite -exprM`); `(_ - _ < 13)%N` reads `-` as nat.
- [x] The F_p2 helpers of `curve.py` (`add2`, `mul2`, `sqr2`, `norm2`) are F_p2 arithmetic. Done: `Math/Fp2.v`.
  `add2` .. `norm2` there are the helpers' field elements as functions of the operands', as `fp.py`'s block specs
  give them per component (`add_spec`; `reduce_dot_spec` with `neg_spec`/`double`: `mul2_leaves0`/`1`,
  `sqr2_leaves0`/`1`; `normalize_spec`: `Fp.normalize` = `mul_const` by `to_mont 1` = p_s mod p keeps the field
  element, `fe_one`). `mul2_f2mul`, `sqr2_f2mul`: they are `Relations`' `f2mul`; `psi2_add2`, `psi2_mul2`,
  `psi2_sqr2`, `psi2_norm2`: in MathComp's F_p2 they are +, *, squaring, the identity. The helpers' words and
  bounds on generated code stay with M5's IR checker (`acheck`), which already composes the same block specs.
- [x] Curves: E: y² = x³+3, and the twist E′: y² = x³+3/ξ (`TWIST_B`). The untwist (x,y) ↦ (x·w², y·w³) maps E′(F_p2)
  into E(F_p12) and keeps the group law. The on-curve checks mean "on E" and "on E′". Done: `Math/Curves.v` (after
  `Main/SetupChecks.v` in `_CoqProject`: it `Require`s it and `Cert.Zp` without `Import`, as their `eqp` clashes
  with MathComp's). `on_g1_E`, `on_g2_E'`: `on_g1`/`on_g2` ⇔ `on_curve 3 (phi x, phi y)` / `on_curve b2 (psi2 x,
  psi2 y)` (`phi_eqp`, `psi2_eqp`: equal images ⇔ `eqp`); `b2_xi`: b′·ξ = 3 (from `twist_b_xi`), `b2_div`.
  `aff_add`/`aff_dbl`: the affine formulas (slopes (y₂−y₁)/(x₂−x₁), 3x²/(2y)) over any field; `scale_add`,
  `scale_dbl`: they commute with (x, y) ↦ (x w², y w³), w ≠ 0; `fmap2_add`, `fmap2_dbl`: and with field morphisms.
  `untwist` = scale by w after `emb` (F_p2 → F_p12, an HB rmorphism); `w6_xi`: w⁶ = ξ; `untwist_on`: E′ into E;
  `untwist_add`, `untwist_dbl`. "Keeps the group law" is at the formula level: that the formulas form a group is
  the next box. Traps: `/=` unfolds `x ^+ 3` with a literal exponent into products (use `cbn [fst snd]`); `!mulrA`,
  `!exprMn`, `rmorphM` match `x ^+ n` as a product by unfolding (target them: `[3%:R * _]mulrA`, put `rmorphXn`
  and `fmorph_div` before `rmorphM`); `exact: iff_sym (psi2_eqp _ _)` cannot solve `?a.1` from a projection
  (`apply: iff_sym` first).
- [x] Group law: the affine doubling and addition formulas form an abelian group (fiat-crypto's
  `Curves/Weierstrass` if it builds with our Rocq, else our own proof with `nsatz`). Done (user's choice,
  2026-12-07: algebra-tactics; it is built into MathComp 2.6 as `ring_tactic`/`field_tactic`, no download):
  `Math/GroupLaw.v`, over any field with 2, 3, b ≠ 0, points `option (K * K)`: `add0p`, `addp0`, `addN`,
  `oc_add`, `addC`, `neg_add`, `cancel` ((P+Q)+(−Q) = P; helpers `chord_tan_slope`, `chord_tan`, `chord_y0`,
  `dbl_dbl`, `dbl_back`, `chord_back`). `field: Hp Hq` decides the identities modulo the curve equations (the
  generic associativity identity takes 0.1 s); its nonzero side conditions are a hypothesis times a known
  nonzero squared: tactic `nz`. Associativity `addA`: the inverse cases (P+Q = O; Q+R = O; (P+Q)+R = O;
  P+(Q+R) = O) by `cancel`, `addC`, `neg_add` and the derived `addNK` ((−P)+(P+Q) = Q), `add_eq0`, `addI` (left
  cancellation), `add_idl`/`add_idr`; otherwise `add_kind` says which formula each of the four sums uses, and the
  combinations are eight `field` identities `idA1`..`idA8` (all chords; P = Q+R; R = P+Q; Q = −Q, from
  (P+Q)+Q = (P+Q)+(−Q) by `addI`; R = Q; R = Q with P = 2Q; Q = P; Q = P with R = 2P), P+Q = Q or Q+R = Q are
  impossible (`add_idl`, `add_idr`), and Q = P = R is `addC`. Traps: nested denominators give side goals
  h·c = e where c is a product of powers of other hypotheses (exponents up to 6), which `nz` cannot guess: they
  were found by evaluating at random points of the curve mod 2^61 − 1 (scratch script, no CAS installed) and
  are given to tactic `nzp`; trying `nzp` before `nz` took the file from 115 s to 46 s; `field` on pair
  projections `p.1` is about 8× slower than on coordinates, so each identity destructs its points; `subst p`
  fails when q, r were introduced after p (rewrite instead); `by` around `apply: idA1 => //; side` fails
  where the same line without `by` closes every goal.
- [x] Lines: the line at P through the untwisted T is yP + c3·xP·w + c4·w³ up to an F_p factor, with c3 = −λ and
  c4 = λ·xT − yT. Done: `Math/Lines.v` (after `Math/Curves.v`); the factor is 1. `line_at T l P` = P.2 − T.2 −
  l(P.1 − T.1) over any field; `line_at_chord`; `slope_add_iff`, `slope_dbl_iff`: `Relations.step`'s slope equations
  (λ(xq − x) − (yq − y) = 0, λy − (3/2)x² = 0) ⇔ λ = `add_l`/`dbl_l` (x's differ, y ≠ 0); `scale_add_l`,
  `scale_dbl_l`, `fmap2_add_l`, `fmap2_dbl_l`: slopes scale by w and commute with morphisms; `line_scale` (the
  identity); `untwist_add_l`, `untwist_dbl_l`: the untwisted slope is emb(λ)·w; `line_untwist`, `line_chord`,
  `line_tangent`: at P = (E xP, E yP), the line is E yP + emb(−λ)·E xP·w + emb(λ xT − yT)·w³ (`Relations.odd_line`
  with `sub (k 0) lam` and `m`). Linking `Relations`' ring (k, X, U) to F_p12: M6b's parametricity. Traps: Stdlib's
  `ring` cannot be declared on a MathComp field (`+` elaborates through different instance paths, reification
  fails), so identities are rewritten by hand (an own group-law proof would want MathComp's `algebra-tactics`, a
  download); after `rmorphM` splits a / b, `fmorph_div` no longer matches (add `fmorphV`); `add_l T Q` alone
  cannot infer the field: annotate `(T Q : K * K)`.
- [x] Frobenius: ψ on E′ (`FROB1`–`FROB3`) is an endomorphism, and ψ² scales x by a cube root of unity and negates y.
  π^n on F_p12 is a ↦ a(t_n): w^p ≡ t_1, w^(p²) ≡ t_2, w^(p⁶) ≡ −w (mod M). Done: `Math/Frobenius.v` (after
  `Math/Constants.v`), with `FROB_W` (from the constants box). π = MathComp's `pFrobenius_aut` on F_p12
  (`pchar_F12` from E); `iter_Fr`: π^n(a) = a^(p^n); `Fr_E`: π fixes F_p; `psi2_conj`: on F_p2, x^p is
  `f2conj` (p ≡ 3 mod 4); `Fr_w`: π(w) = w·γ, γ = ξ^((p−1)/6) (p ≡ 1 mod 6, `GAMMA` by `f2powp`); `iter_Fr_w`:
  π^n(w) = w·`GW n`; `frob_w1`..`3`: π^n(w) = t_n (`tw n`, `Relations.frob_w`'s sum of `FROB_W n`, checked on
  Z pairs), `frob_w6`: π⁶(w) = −w; `iter_Fr_hm`, `frob_tw`: π^n(r(w)) = r(t_n). ψ (`psi` = `g2_frobenius` on
  field values, `psi_g2`): FROB1_2 = γ², FROB1_3 = γ³, so `untwist_psi`: untwist ∘ ψ = π ∘ untwist; `psi_on`,
  `psi_add`, `psi_dbl`; `psi_psi`: ψ²(x, y) = (ω x, −y), ω = N(FROB1_2) = `OMEGA`, N(FROB1_3) = −1; `psi3`: ψ³
  by FROB3_2, FROB3_3. Traps: `pn` is in the types ('F_pn): rewrite it only in an exponent (`expr_pn6`);
  `rmorph*` leave `FrM`'s coercion, which plain-`Fr` lemmas do not match (restate: `Fr_mul`, `Fr_exp`);
  `case` on a pair equality, `congr (_, _)`, `//` on `_ != 0`, and a closing `by` that unfolds `gam` each
  computed in F_p12/F_p2 (hang or 42 s): `congr1 fst`, `f_equal2 pair`, `expf_neq0`, fold with `-/gam`; the
  literal `-1` is `Zneg 1`, not `Z.opp 1` (`phiN 1`).
- [x] Constants: `THREE_HALVES`, `KAPPA` = 1/(3ξ), and the cube root in `DERIVED` (`FROB_W`: the Frobenius box).
  Done: `Math/Constants.v`: `half3_F` (`Cert/Zp.v`'s `half3` = 3/2 in F_p), `kappa_F` (ψ₂(KAPPA) = (3ξ)⁻¹, from
  `kappa_mul` by `vm_compute`), `R3_omega`/`omega_frob` (`Main/Final.v`'s `OMEGA` = ξ^((p²−1)/3) = `R3`),
  `omega_cube`, `omega_neq1`. Traps: rewriting `psi2_mul` also rewrites `psi2 (1,0)` (it unifies with the `f2mul`
  term by computation): rewrite forwards in a hypothesis whose other side is already `1`; `apply/eqP` on
  `phi OMEGA != 1` computes the boolean (hangs): `apply: (contraTneq _ isT)`.
- [x] Group orders, from Hasse's bound only: with generators checked by computation (factor certificates of r·h′,
  `COFACTOR_PRIMES`), #E(F_p) = r, and E′(F_p2) is cyclic of order r·h′. ψ's eigenvalues (`PSI_EIGEN`) hold as
  ψ(G) = [μ]G.
  Done: `Math/PointGroup.v` (the points as a MathComp `finGroupType`; orders, Lagrange, generation, prime torsion;
  `is_order`, the same without the group), `Math/Hasse.v` (the axiom `hasse`, trusted base item 2),
  `Math/CofactorPrimes.v` (`tools/prime_cert.py --cofactor`), `Math/GroupData.v` (`tools/group_data.py`: slopes),
  `Math/GroupCerts.v` (scalar multiples checked by slope certificates, no inversion: one multiplication per step),
  `Math/GroupOrders.v`: `card_E` (#E(F_p) = r), `card_E'` (#E′(F_p2) = r(2p − r)), `cyclic_E'` (generated by
  `G2g`, the sum of points `Ti` of the five prime orders), `psi_eigen` (ψ(Q) = [μ]Q on the l-torsion, for each
  (l, μ) of `PSI_EIGEN`). Traps: `G2_GEN` has order r, not r·h′, so the generator is a sum of points of prime order;
  a Fermat inverse costs 0.74 s in `vm_compute` (use slopes); never let `rewrite`/`//` unify against
  `Pos.to_nat` of a constant or `x ^+ pn` (unary nats: segfault or hang): prove such steps as lemmas on variables
  (`Z_of_nat_muln`, `coprimeM2`, `add_morph`); the group's instance needs 2, 3, b ≠ 0, so it cannot be inferred
  for a concrete curve (state results with `is_order`); zsh does not split an unquoted `$VAR` into arguments.
- [ ] Cross-check the Rocq definitions against `bn254.py` on random points.

### M6b: Pairing-check algebra (L3)

- [ ] By computation: r | Λ, 27 | h, 3 ∤ p⁶+1; the twist has no 2-torsion; no prime of r·h′ divides k − q at any
  addition (`additions_avoid_q`).
- [ ] Parametricity: the relations at z are the polynomial relations evaluated at z.
- [ ] Root counting gives the bad-challenge cases.
- [ ] The torus T2 and compression; the T6 compression of the table factors (b0·b2 − b1² = κ).
- [ ] The residue-witness theorem in torus form.
- [ ] Slope hints ⇒ every step is the group law (one slope, T ≠ Q). The loop's end check ⇒ B ∈ G2.
- [ ] `relations_sound`, modulo exactly the labelled axioms.

### M7a: Spec and per-key constants (L4)

- [ ] `theories/Spec/{BN254,Groth16}.v`: the curves, the affine Miller loop, the final exponentiation, and Groth16
  Verify in product form. Run in Rocq on `fixtures/multiplier/cases.json`, it agrees with arkworks.
- [ ] `theories/Keys/Constants.v`, a checker proven sound: δ's 88 lines, the Miller value of (α,β), K_i from
  e(IC_i, γ), the window and τ tables (incrementally, with the 2^k-th roots and the T6 compression). About 30 minutes
  per key at most.

### M7b: Wrapper, CMR, final theorem (L4)

- [ ] The model gains `sig_all_hash` (from the transaction), `assertl`, `assertr` and hidden nodes (`Term.v`,
  `simpl2rocq.py`), and a CMR module (from upstream `Coq/Simplicity/MerkleRoot.v`).
- [ ] A witness node used once in the tree unfolding makes the by-name environment sound (checked by computation).
- [ ] A pruned program that succeeds ⇒ the unpruned one succeeds.
- [ ] The CMR computed in Rocq is the one in the contract's `metadata.json`.
- [ ] The wrapper's binding (`sha256_node`, `public_signal`), and the final theorem: the contract spends ⇒
  Groth16Verify(vk, x, π) ∧ x = H(sighash, c), or a bad challenge.

### M8: moved into M5

`main` (simple-groth16's own program, with its witness nodes and Merkle binding) is now M5's first target, for
the fixture key.

### M9: QAP (L5)

Groth16's soundness, Level A. Over F_r, on MathComp's polynomials.

- [ ] R1CS over F_r (matrices A, B, C; a witness vector with w_0 = 1), and its QAP: u_i, v_i, w_i by Lagrange
  interpolation on the domain H of n-th roots of unity (n a power of 2), Z_H = X^n − 1.
- [ ] The QAP lemma: Aw ∘ Bw = Cw ⇔ Z_H divides (Σ w_i u_i)(Σ w_i v_i) − Σ w_i w_i(X).
- [ ] snarkjs's QAP is ours: its extra constraints for the public inputs and the constant (so that their u_i are
  independent), its domain size and root of unity. Checked on the fixture's R1CS.

### M10: Groth16's algebraic core (L5)

- [ ] The key as polynomials in the trapdoor (α, β, γ, δ, τ) (`{mpoly F_r[5]}`), as in Groth16 §3: α, β, δ, γ,
  the τ^i in both groups, the IC_i over γ, and the private-input and h(τ)Z_H(τ) elements over δ.
- [ ] The AGM representation: A and C as combinations of the key's G1 elements, B of its G2 elements, with
  coefficients in F_r.
- [ ] The core theorem: if A·B = α·β + (Σ x_i IC_i)·γ + C·δ holds as an identity of polynomials (after
  clearing γ, δ), then A's coefficients on the private-input elements, with (1, x), satisfy the QAP. Groth16's
  Theorem 1; Bailey–Miller compare the coefficients of each monomial.
- [ ] Mutation test: drop the division by δ from the key, and the proof must break.

### M11: The fixture's circuit and key, `groth16_sound` (L5)

- [ ] The fixture gains the R1CS of `../circuits/multiplier.circom` (circom pinned) and the zkey that gave
  `fixtures/multiplier/verification_key.json` (from simplicityhl-simple-groth16, or regenerate key and fixture
  together). `tools/r1cs2rocq.py` translates it; the file's sha256 is pinned, and Python stays outside the
  trusted base.
- [ ] The circuit's meaning, in the direction soundness needs: the R1CS holds ⇒ a·b = c in F_r, and the public
  signal is the low 253 bits of the SHA-256 Merkle root of (sighash, c) (`public_merkle.circom`).
  The a·b = c part is one constraint. The root is circomlib's `Sha256(512)`, about 59 k constraints per node:
  the largest part of M11. Either a lemma per circomlib template (`Sha256compression`, `Ch`, `Maj`, the sigmas,
  `BinSum`, `Num2Bits`), proven once over F_r and composed as M4's functions are, or, if that is out of reach,
  the labelled axiom "circomlib's `Sha256` gadget is SHA-256" (trusted base, item 9).
- [ ] Honest setup, a labelled axiom: the key is Setup(QAP(R1CS), t) for a trapdoor t the prover does not know.
  To shrink it: check the zkey's IC_i against the R1CS and the ceremony transcript (as `snarkjs zkey verify`
  does). That still assumes one honest contributor.
- [ ] `groth16_sound`, then with M7b: the contract spends ⇒ ∃ a b, a·b = c in F_r, and x = H(sighash, c), or a
  bad challenge, modulo exactly the labelled axioms.

### M12 (optional): Level B, the probability bound

Only if a probability statement is needed: Pr[the contract spends ∧ no witness can be extracted] ≤ Adv_qDLog +
Pr[BadChallenge(ρ, z)], with SHA-256 as a random oracle.

- [ ] SSProve (`rocq-ssprove`, Rocq 9.0–9.2): games, advantage, its `RandomOracle` package. It brings
  `mathcomp-analysis` and its axioms (propositional and functional extensionality, indefinite description, an
  abstract reals type), so these theorems get their own group in `Check.v`.
- [ ] To build there: the AGM as an adversary interface (SSProve has none); the Fuchsbauer–Kiltz–Loss reduction
  to q-DLog; the Fiat–Shamir bound on ρ and z from M6b's root counting.
- Limits: SSProve has no running time, so "the reduction is efficient" stays on paper. Lipmaa (PKC 2022): the
  AGM proof covers only purely algebraic adversaries, so define the model with care. As of 2026-12-02 no
  Rocq or EasyCrypt proof of Groth16 in the AGM was found; Bailey–Miller (ePrint 2023/656) is the closest.

## Trusted base and labelled axioms

`theories/Check.v` must print exactly these. The program theorems (`main_sound`, `export_sound`) stay closed;
`relations_sound` and `groth16_sound` list theirs.

1. The model: `Simplicity/Term.v`, and the jets in `Jets.v` and `Sha256.v`, tested against the harness.
2. Hasse's bound for E(F_p) and E′(F_p2) (M6a derives the group orders from it).
3. Bilinearity of the reduced ate pairing on G1 × G2 (for the γ/IC tables and the sign conventions; from M10 on,
   bilinearity and non-degeneracy also carry `groth16_sound`).
4. SHA-256's collision resistance, for the CMR (pruning).
5. The AGM: π's group elements come with a representation over the key's elements (M10).
6. q-DLog, in its algebraic form: an identity of M10's form that holds at the trapdoor holds as polynomials.
7. Honest setup: the key is Setup(QAP(R1CS), t), with t unknown to the prover (M11).
8. MathComp's classical axioms, only where a lemma imports `boolp` (avoid it; its algebra needs none).
9. If M11's gadget proof is not done: circomlib's `Sha256` gadget computes SHA-256.
10. Outside Rocq: the Fiat–Shamir probability (the theorem keeps the bad cases explicit; M12 would bring it in),
    Groth16's soundness as a probability statement (M12), and Rocq.

## Gaps in the model found so far

- Witness values are looked up by name (`env : string -> option value`), but a spender can give each occurrence of a
  node its own value. The export has no witness nodes, but the wrapper has some (M7b).
- There are no pruned or hidden nodes, and no `sig_all_hash` (M7b).
- `main` has 90 witness nodes (`w_in`, `wl0`..`wl87`, `wq`) and one `sig_all_hash`, so it is translated in parts
  (`--only`) until the model has that jet; `simpl2rocq.py` refuses an unknown jet only in the definitions it keeps.

## Log

- 2026-12-02: M0 started. The export, its witness and the cases translate (10,975 definitions).
- 2026-12-02: With Rocq 9.0.1 (opam), `just prove` is green: the three theorems are closed. `just prove-run` is
  green on the new fixture (export `6ef8d4f5…`). **M0 done.**
- 2026-12-02: M1: `Layout.v`, and `BITS8`, `DIGIT8`, `TOP2` and `select_const` proven, closed (`just prove` 11 s).
  Mutation test: changing one `take` to `drop` in `TOP2`'s generated text makes `Words.v` fail (`Not convertible`).
  Left open: general `balanced` trees (moved to M4). **M1 done** but for that box.
- 2026-12-02: M2: `Arith/Blocks.v`, all closed (`just prove` 13 s from clean). The Groth16 path uses only
  `normalize add sub reduce_dot mul_const neg lin_const double` and curve.py's checks, all covered. The templates
  were checked against the export by conversion (`Tests/BlocksExport.v`): the first guess of `n127`'s constant was
  wrong (it is −3/2, not 1), which the check caught. Balanced trees done here, which closes M1. **M2 done.**
  For M3: the blocks need the operand terms and constants; a certificate has to record them per block (the
  Montgomery constants can be recovered from the `fe_multiply` constant, c = k C1⁻¹ mod p_s).
- 2026-12-02: M3 spike. `EVAL` is by conversion a template of the M2 blocks (`EVAL_blocks`), and `EVAL_spec` is
  closed: on six words below 2^254 and t^2 within `KB`, a word within `EVAL_HI` (= the generator's `eval_hi`,
  about 1.83 p) whose field element is a(t). About 120 lines, mostly generic. One trap: proving the operand tree's
  value on the concrete input made the kernel evaluate the Horner steps at `Qed` (over 100 s); stated for any
  input (`eval_tree2`), it checks at once. `STEP_D_` (looked at, not proven) has about 20 blocks in four `let`s.
  **Gate decision: a reflective checker.** By hand, each of the 9 functions and M5's glue (thousands of blocks)
  would cost a proof like `EVAL`'s, and generated Ltac would meet the same kernel trap. A checker proven once
  for any input, run by `vm_compute`, avoids both; each block kind is one soundness case from its M2 lemma.
- 2026-12-02: M3: `Cert/IR.v`, `acheck_sound` closed (0.7 s). `EVAL` redone through it: the IR, its input, and
  about 15 lines; `vm_compute` of `acheck` 0.02 s. Mutation tests: a wrong constant in the IR fails `compile ir =
  EVAL`; a t^2 bound of 2^256 makes `acheck` return `None` (the CRT bound). Two traps met: Rocq picked the value,
  not the abstract value, as `matches`' decreasing argument (fixed with `{struct A}`); a plain `cbn` on the checker's
  output or `repeat split` on its input hangs (use `cbn [eval_out matches]`, split only conjunctions).
- 2026-12-02: M3: `Cert/Decompile.v` reads `EVAL` and `STEP_D_` back as blocks. `STEP_D_`: the IR checks in 0.1 s
  on `pairing.bounds()`, and its outputs (N, D, se, x, y) are within the bounds again. N, D and y equal the
  generator's `_out` bounds exactly; se and x are lower, since `_out` is the maximum over all step kinds. `just prove`
  takes 16 s. **M3 done.** The gate is met; the Ltac fallback is not needed.
- 2026-12-02: Target reordered: simple-groth16's raw program `main` first, for the fixture key, then `export`. Its 9
  key-independent functions have the same text as the export's (checked), so M1–M4 serve both. M8 is folded into
  M5.
- 2026-12-02: M4: `Cert/Zp.v`, `ring` modulo p (a setoid ring on `eqp`, constants compared mod p; declared inside a
  `Section`, since a global `Add Ring` hides Z's own `ring`). `STEP_D__spec` closed: the checker's field
  expressions are the doubling step's. `BTop2` added to the IR and to `decompile`; `guards_sound`.
- 2026-12-02: M4: the 8 other functions translated (`functions` in the justfile). `guards` looks through a projection,
  so the steps' `TOP2` call on the leaf's a counts; `cert_guarded`: on success the input matches the input with
  the checked words below 2^254 (`tighten`). `QCHUNK_spec`, `T6_spec`, `STEP_D_spec`, `STEP_A_spec` closed, each
  under 5 s; `qz`'s bound is `Pairing/Bounds.v`'s `bqz`, and QCHUNK's result is within it. Mutation tests: a wrong
  pairing in QCHUNK's sum, a swapped (a ± z) in `STEP_D`'s so, a sign in `STEP_A`'s slope relation, and a wrong
  factor in T6's σ each fail `ring`; a tighter qz bound fails the bound check. The function text's sha256 is
  pinned. `just prove` 13 s. M4 left: `Pairing/Relations.v`.
- 2026-12-02: M4: `Pairing/Relations.v`, `pairing.relations` over a ring, and `num_ring z`. The differential test
  (`Tests/RelationsTest.v`, data by `tools/rel2rocq.py` from the fixture) passed on the first run: the 128 relations
  at z and S are the generator's. It costs 22 s (each `mod p` is bitwise in the VM, about 2 ms; there is no native
  compiler or bignums library in the switch), so the kernel checks it once (`vm_cast_no_check`). Mutation test:
  swapping N and D after a committed step fails it. `just prove` from clean: 45 s (was 17 s); a clean build also
  needed `mkdir -p theories/Generated`, which the recipe now does.
- 2026-12-02: M4: `Pairing/Bridge.v`, the three step functions are steps of `relations` at z (`stepd_step`,
  `stepdc_step`, `stepa_step`), closed, 15 s. `num_ring`'s `mod p` goes under `eqp` by a `Proper` rewrite
  (`mod_eqp`), then `ring`; the window factors by `wfold_start`. Traps: this setoid ring has no `Z.pow` (write z^3
  as z·z·z); a conversion check between two forms of the window step unfolded into `phi KAPPA`'s `mod p` and timed
  out (the factors are now notations, so the forms differ only by `wmul`); `set` did not match a pair typed
  `carrier (num_ring z) * _` against one typed `Z * Z` (take the term from the goal with `match`). Mutation test:
  `A-` with `A+`'s base fails. `just prove` 44 s. **M4 done.**
- 2026-12-02: M5 on `main`, start. `main` (`--values 1`, sha256 `697246bc…`, 2.76 MB): `comp w_in` of the pairing
  check on (x, (points and a_c, (r, z))) and the Merkle binding (`sig_all_hash`, absent from the model). Its 9
  functions translate to the proven text (same sha256 as the export's). The loop is 10,030 of its ~10,970
  definitions; `Generated/MainLoop.v` imports the 9 functions instead of a second copy (`--outside`), since a
  conversion between two copies would unfold a shared DAG. `main_loop_term` by `reflexivity` (lazy conversion
  meets the same constants at once), `main_loop_kinds` against `Relations.STEPS` and `COMMIT`, and the 4 body
  lemmas: all closed. Mutation test: `body_ap` with c_p, c_m swapped fails. `just prove` from clean: 72 s.
- 2026-12-02: M5 on `main`: the loop induction. The invariant is stated through `Bridge`'s valuations: the state
  and run under `sval` (vars 0–20, independent of the step), the leaf and constants under the function's own
  valuation (`stepd_val` ...: their index past a's 6 values is only known once `nth k (va v)` is). `pstep` carries
  se, so exactly (not mod p), as the step lemmas give them. `n1501` (−Y_B) by `Blocks.mul_const_spec` on its
  path (`fe C1501 = p − 1`, `red_hi (KB·C1501) ≤ KB`). Traps: `cbn [matches]` also unfolds `step_state` (split
  the input match with `split`); a `let '(..)` pattern in a definition blocks `destruct`/`exists` on a `step`
  term whose implicit pair types differ (use projections); in a heredoc'd Python string, a trailing `/\` joins
  lines. Mutation tests: A− body as `Relations`' A+ step, and se·r for se·r² in `pstep`, both fail. All closed;
  `just prove` 26 s incremental.
- 2026-12-02: Plan: Groth16's own soundness, Level A, added as M9–M11 (QAP, the AGM core, the fixture's circuit
  and key), with the AGM, q-DLog and honest setup as labelled axioms; Level B (the probability bound) as optional
  M12. From M6a on, the math uses MathComp's algebra, not its analysis layer. SSProve looked at
  (`SSProve/ssprove` at `c733b5e`): no curves, pairings or field towers, and it needs `mathcomp-analysis`'s
  axioms, so it is kept for M12 only. Found: the fixture's circuit also computes the public signal with
  circomlib's SHA-256 (about 59 k constraints per node), so the circuit's meaning is most of M11.
- 2026-12-03: M5: the steps with windows. One window (`Main/Windows.v`: `select_const` + `T6`, κ at ζ), the factors
  of a step (`wfac_ok`), and the 5 A± steps keep the invariant (`step39_ok` .. `step76_ok`, commits `fd4b25b` ..
  `06adf6f`). F1, F2 (`WindowsF.v`, `WinStepF.v`): no base, env one level less deep; F1's point m1 is ψ(B) at z
  (`m1_ok`), F2's is (X_B·N(FROB1_2), Y_B) (`frob2_x`, `frob2_y`); `steps_ok`: every step (`853ccb6`). Traps: never
  let unification meet `encode 10 x` with x abstract (a 1024-leaf tree: 6 min); keep each lemma on its own goal
  (no `first [..]` across goals); generalize a line's value before `reflexivity`.
- 2026-12-03: M5: `Main/Values.v`, the witness's values (`values_of`) and the program's line constants (`LINES`)
  give every step's premises: `leaf_ok_all`, `wleaf_gen`, `main_loop_ok` (`5592e21`, 27 s). `leaves_typed w` (each
  leaf has its declared type) stays an assumption: the model is untyped.
- 2026-12-03: M5: `Main/Horner.v` (`3130615`): `horner_loop` (se, so are `combine_rels`' even and odd sums) and
  `combine_relations` (`combine_rels` of `relations` = so r² + R3 + r z ((se r² + R1) r² + R2)). Trap: `change` and
  `fold` against the loop's fold make the kernel unfold it (over 60 s); state the split for abstract lists
  (`combine_rels_hsum`) and use `change` on a projection only.
- 2026-12-03: M5: the transcript in the invariant (`efcf8d3`): `linv acc ht S`, and `tstep` absorbs step n's leaf
  (`sha64`, or `sha_leaf` if it commits); `main_loop_ok` ends with h = `fold_left (tstep w) ksteps ht0`.
  `just prove` 57 s, 61 entries closed. **M5's loop box done.**
- 2026-12-03: M5 setup, start (`8e8dd8e`). `main` cannot be imported whole: it uses `sha_256_block` (added to
  `Jets.v` as one `compress`; `Sha256Tests` checks it against hashlib on "abc") and `sig_all_hash` (M7b). So
  `simpl2rocq.py --sub` cuts out its part before the loop (path 2112111, 824 definitions, `Generated/MainSetup.v`);
  a later `reflexivity` against `main` will check the cut. `setup_start`: the loop starts on ((st, h), run) from
  `setup_core`'s ((st, run), end) and `n1488`'s h. `just prove` 58 s, 62 entries closed. Probe: `decompile` reads
  setup's layers 0–4 and 6–7 (normalize, powers of z, `EVAL`s, X_B, Y_B ...); it fails on layer 5 (ζ, t1:
  `lin_const`, missing from the IR) and on `final`'s packing and checks.
- 2026-12-03: M5 setup. `Cert/IR.v` gains `BLin` (`Fp.lin_const` of paths and constant words), sound by
  `lin_const_spec`; `decompile` reads it (the `fe_add` tree of `fe_multiply(operand, k)`, c = k C1⁻¹). All of M3–M5
  rebuilt unchanged (7 min from scratch). With it every layer of `setup_core` decompiles; only `final`'s checks and
  END values do not. `setup_sr` (the 8 lets, then (st, run)): `compile sr_ir = setup_sr` by reflexivity (4.6 s),
  `acheck` succeeds, and every bound fits the loop's (`setup_sr_spec`; Setup.v 16 s). `just prove` 58 s, 64 closed.
- 2026-12-03: M5 setup: `Main/Start.v`. `sr_out`'s field expressions are the loop's start at z, by `ring` in
  `Cert/Zp.v`'s setoid ring: (N, D) = (c_m, c_p), (x, y) = B, se = so = 0, the run values, (c_p, c_m, X_B, Y_B), and
  F1's m1 = ψ(B) at z (`sr_mo_ok`: the program's X1 uses −FROB1_2's real part, p − 21575…, which ≡ the spec's −A mod
  p). `setup_linv`: the loop starts in `linv` for any v with the input's −A, B, C, a_c (X, m1, h fixed first, so v
  can be `values_of … X`); `setup_loop_ok`: setup then the loop ends in `linv` after the 88 steps. Trap: `cbn` left
  `f2mul` folded under `at_z`, so `fst (rho 3, …)` stayed; `unfold f2mul` explicitly. `just prove` 62 s, 66 closed.
- 2026-12-03: M5 setup: main's input (`Main/Start.v`). `input_of W`: the 17 words as `sr_in` packs them; with
  `words_ok W` (each a 256-bit word) and a_c below 2^254 they match `sr_in` for rho i = `fe (W i)`
  (`input_matches`), which is how `Prover.seal` writes them (points, a_c by `to_mont`; r, z read by `from_mont`).
  `main_start_ok`: a run of setup then the loop on `input_of W` that succeeds ends in `loop_end`, a_c by `TOP2`
  (`setup_start`, `TOP2_correct`). `just prove` 69 s, 68 closed.
- 2026-12-03: M5 setup, on-curve checks, started (uncommitted, see **Resume here**, "In progress"): `BEq`,
  `BUnder`, `cfacts`, `cfacts_sound` in `Cert/IR.v`; `decompile_ck` in `Cert/Decompile.v`; draft
  `Main/SetupChecks.v`. Found: the program's `eq_check` is `Verify` of `is_zero_flag` of `sub` (not
  `zero_check_t`'s nesting); the checks run under `Drop`^7; `decompile`'s nested patterns already make a 175 MB
  .vo (4 min), so new templates go into `decompile_ck`. Stopped on request before `SetupChecks.v` compiled.
- 2026-12-04: M5 setup, on-curve checks, done. `Main/SetupChecks.v` compiled through: `ck_ir_ok` by reflexivity
  (the fixed eq-check pattern was right), `ck_facts` = 4 equations (−A; B's real and imaginary parts; C).
  `setup_on_curve`: each fact gives `on_g1`/`on_g2` by `ring` in the `Zp` setoid ring after `repeat setoid_rewrite
  mod_eqp` (`f2mul` has `mod p`s), through `eqp_via`; `main_on_curve` lifts it to `input_of W` (`input_matches`,
  `TOP2_correct`; rho must be given explicitly, higher-order unification fails). Check.v: `cfacts_sound`,
  `setup_on_curve`, `main_on_curve`. `just prove` 71 s, 71 closed. Next: setup's END values.
- 2026-12-04: M5 setup done: the END values (`Main/SetupEnd.v`). Probe: `decompile_ck` fails on `en_t` at τ's
  `select_const` (a `Case` tree on 6 bits of the public input, leaves = 2 wide constants: 4 + 2 words). No new IR
  block: `sh2` takes the select out (a general lemma, `eval_sh2`), so τ's words become checker inputs 17–22 and
  `en2` decompiles unchanged; `tsel_eval` reads the select (`btree`, `bits6`, `y_word`). `en_out`: 7 words, pn
  and −pd keep the product shape ((F1 F2) F3) F4 (−pd times p − 1), so `eqp_prod4` + one `ring` per factor; a
  single `ring` would expand a degree ~280 product. Traps: `rewrite_strat (bottomup mod_eqp)` segfaults on these
  terms (use `repeat setoid_rewrite`); after `-` bullets, `all:` does not reach the other goals (use `3-7:`
  first); `rewrite` with an `eqp` lemma not under `setoid_rewrite` rewrites its unfolded `mod` form. `just prove`
  4 min 15 s (SetupEnd.vo ~3 min), 77 closed. Next: `final` after the loop.
- 2026-12-04: M5 final started: `BZero`, `Cert/Guards.v` (guardsp, noread), `Generated/MainFinal.v`, `Main/Final.v`
  (`id_identity`: a run of the identity check that succeeds has S(z) = Q'(z^2) z M(z) in its input's variables),
  committed `de32250`; `loop_end` carries X's bound. Stopped (usage limit) before (B) matching the real input and (C)
  the link to `combine_relations`; see **Resume here**, "Final, in progress".
- 2026-12-04: M5 final done: `Main/FinalMain.v`: `main_final_identity` (on main's input, the identity check gives
  combine_rels of the relations at z = Q'(z^2) z M(z) in F_p) and `main_final_hashes` (r = SHA(h), z = SHA(r, Q)).
  `final` box ticked. `just prove`: 1 min 34 s (incremental), 86 closed. Next: the range check `n10965` and `main_impl`.
- 2026-12-04: M5 range check done: `Generated/MainRange.v`, `Main/Range.v` (`main_range`: W 0 < r). Range box
  ticked. `just prove`: 1 min 29 s, 88 closed. Next: `main_impl`.
- 2026-12-04: M5 `main_impl` for main with the binding as a parameter: `Main/Impl.v` (`main_with B`, `main_check`,
  `main_impl`). `just prove`: 1 min 36 s, 89 closed. The M5 `main_impl` box stays open (committed words below 2^254,
  `export_impl`). Next: see **Resume here**, "Next step" (a)–(c).
- 2026-12-04: Decision (user): take option (a) next: state the committed words below 2^254 in `main_impl` (Q's 80
  words, the loop's a's, a_c), before `export_impl` (b) and M7b (c).
- 2026-12-04: Option (a) done: `main_impl` also states the committed words below 2^254: a_c, every committed leaf
  (`leaf_low`; `step_ok`, `loop_inv`, `main_loop_ok`, `loop_end` extended), Q's 80 words (`id_tight_ok`,
  `inst_bound`, `main_final_identity`). `just prove`: 1 min 38 s, 91 closed. Next: (b) `export_impl` or (c) M7b.
- 2026-12-04: Option (b) chosen and done: `export_impl` (`Main/Export.v`). The export is main's check with its 89
  witness nodes read from the hints; `Cert/Lift.v`'s checker `lift` proves it by computation (`export_main`, any
  env), so `export_impl` follows from `check_impl` (`main_impl`'s body, factored out). M5's `main_impl`/
  `export_impl` box ticked (main's binding: M7b). `just prove`: 1 min 51 s, 96 closed. Next: (c) M7b.
- 2026-12-04: Switched from M7b to M6a (M7b needs M6b and M7a, which need M6a). M6a's first box done on Stdlib's
  `Z`: `Math/BN254.v` (p, r, t from x; ATE_NAF a NAF of 6x+2; 65 D, 8 A+, 13 A−, F1, F2), `Math/Prime.v` (Fermat,
  Pocklington, the certificate checker), `Math/Primes.v` (69 certificates from `tools/prime_cert.py`: p, r prime),
  `FR_eq`. `just prove`: 1 min 52 s, 107 closed. Next: M6a's fields box, after MathComp is installed.
- 2026-12-04: MathComp installed (user approved): `opam install coq-mathcomp-ssreflect coq-mathcomp-algebra
  coq-mathcomp-field` → 2.6.0 (for the switch's pinned Rocq 9.1.0) with Hierarchy Builder 1.10.4, rocq-elpi 3.5.1;
  7 min 35 s, nothing removed or upgraded. A file importing `all_field` and `Math.Primes` builds; `qfpoly` (the
  field F[x]/(h), h monic irreducible) is there. Next: M6a's fields box (plan in **Resume here**, M6a).
- 2026-12-04: M6a's fields box done: `Math/Fields.v` (MathComp 2.6.0): F_p2, F_p6, F_p12 as `qfpoly` fields over
  monic irreducible moduli (`h2_mi`, `h6_mi`, `h12_mi`), the two non-residue facts by powers computed on
  `Relations`' Z-pair model and carried over by `psi2`. Check.v: 10 entries (qualified, `Require` without `Import`,
  so its short names shadow nothing). `just prove`: 2 min 51 s, 117 closed. Next: M6a's flat-form box.
- 2026-12-04: M6a's flat-form box done: `Math/Flat.v`: M(w) = 0 in F_p12, evaluation at w is a ring morphism
  {poly %/ M} → F_p12 and a bijection (p¹² elements each) with inverse `poly.from_tower`, and `poly.phi` agrees
  with the tower's F_p2. Check.v: 9 entries. `just prove`: 2 min 21 s, 126 closed. Next: M6a's box of `curve.py`'s
  F_p2 helpers.
- 2026-12-07: M6a's F_p2-helpers box done: `Math/Fp2.v` (curve.py's `add2`, `mul2`, `sqr2`, `norm2` on field
  values = F_p2's +, *, squaring, identity, via `psi2`; `normalize_spec`). Check.v: 11 entries. `just prove`:
  2 min 06 s, 137 closed. Next: M6a's curves box.
- 2026-12-07: M6a's curves box done: `Math/Curves.v`: the on-curve checks mean on E / on E′ (b′ = 3/ξ); the
  untwist maps E′(F_p2) into E(F_p12) and commutes with the affine addition and doubling formulas. Check.v: 12
  entries. `just prove`: 2 min 07 s, 149 closed. (A transient outage of the command checker stopped the turn once
  mid-box; the draft was kept in the scratchpad and finished on retry.) Next: M6a's group-law box.
- 2026-12-07: M6a's constants box done: `Math/Constants.v` (3/2, κ = 1/(3ξ), ω = ξ^((p²−1)/3) a nontrivial cube
  root of 1 in F_p; `FROB_W` moved to the Frobenius box). Check.v: 8 entries. `just prove`: 2 min 07 s, 157 closed.
  Group-law box deferred (fiat-crypto download or own proof: the user's call). Stopped for approval (the user
  asked for it) before the next box: the lines box.
- 2026-12-07: M6a's lines box done (approved by the user): `Math/Lines.v`: the slope equations pick the chord and
  tangent slopes; the line at P through the untwisted T with the untwisted slope is yP − λ·xP·w + (λxT − yT)·w³,
  exactly `Relations.odd_line`'s shape. Found: Stdlib's `ring` cannot be used on MathComp fields. Check.v: 9
  entries. `just prove`: 2 min 08 s, 166 closed. Stopped for approval before the Frobenius box.
- 2026-12-07: M6a's Frobenius box done (approved by the user): `Math/Frobenius.v`: π on F_p12 (π^n(w) = t_n,
  `FROB_W`, n = 1..3; π⁶(w) = −w; π^n(r(w)) = r(t_n)); ψ = `g2_frobenius` keeps E′ and the affine formulas
  (untwist ∘ ψ = π ∘ untwist), ψ² = (ωx, −y), ψ³ by FROB3. Check.v: 18 entries. `just prove`: 2 min 23 s, 184
  closed. Stopped for approval: the remaining M6a boxes (group law, group orders) need the group-law decision.
- 2026-12-07: M6a's group-law box started (the user chose algebra-tactics; found it already in MathComp 2.6.0 as
  `ring_tactic`/`field_tactic`, so no download; the opam package would have downgraded MathComp to 2.5).
  `Math/GroupLaw.v`: identity, inverse, closure, commutativity, `neg_add`, cancellation. Check.v: 7 entries.
  `just prove`: 2 min 17 s, 191 closed. Next: associativity.
- 2026-12-07: M6a's group-law box done: `Math/GroupLaw.v` adds associativity (`addA`) through eight `field`
  identities for the chord/tangent kinds of the four sums, the inverse cases by cancellation. Nested nonzero side
  conditions need cofactors (powers up to 6 of other hypotheses), found numerically at random curve points and
  passed to the new tactic `nzp`. The file builds in 46 s. Check.v: 11 more entries. `just prove`: 3 min 05 s, 202 closed.
  Stopped for approval before the next box (group orders).
- 2026-12-07: M6a's group-orders box done. Over a finite field the points form a `finGroupType`
  (`Math/PointGroup.v`). Slope certificates (`tools/group_data.py`) check [r](1, 2) = O in F_p, and for the five
  primes l of r(2p − r) (r and `COFACTOR_PRIMES`, proven prime in `Math/CofactorPrimes.v`): [l]T_l = O and
  ψ(T_l) = [μ_l]T_l in F_p2 (`Math/GroupCerts.v`, each check cast with `vm_cast_no_check`, so the kernel runs it once). With Hasse's bound
  (`Math/Hasse.v`, a labelled axiom): `card_E`, `card_E'`, `cyclic_E'`, `psi_eigen` (`Math/GroupOrders.v`). Check.v:
  13 more entries, the four theorems on `Hasse.hasse` only. `just prove`: 3 min 29 s, 211 closed. Stopped at the
  user's request; next is the cross-check box (needs approval).
- 2026-12-10: Split into three parts: `common/` (root `Common`), `groth16-bn254/` (root `BN254`, this roadmap),
  `bls12-381/` (root `BLS12381`, not started). The curve-independent halves of `Math/Curves.v` and `Math/Lines.v`
  (the chord-tangent formulas, `scale`, `fmap2`, `on_curve`, `line_at` and its lemmas) are `common/Math/Affine.v`,
  which `Curves.v` exports; `GroupCerts.v`'s `ops`, `Model` section and `hasse_one` are `common/Math/GroupModel.v`,
  which it exports. No statement or proof changed. `functions_sha256` changed with the import line of the generated
  `Functions.v` (`From Common` for `From Groth16`), the 9 functions' text did not.
