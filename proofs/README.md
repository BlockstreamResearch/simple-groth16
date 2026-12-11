# Formal proofs (Rocq)

Machine-checked proofs about this repository's Simplicity programs. A test checks the inputs someone
tried; a theorem here holds for every input, and the proof assistant [Rocq][rocq] checks each step.
The plan, in milestones, and what is done is in [groth16-bn254/roadmap.md](groth16-bn254/roadmap.md).

The proofs are in three parts, each a Rocq logical root:

| Part | Root | What | Status |
| --- | --- | --- | --- |
| [common/](common/) | `Common` | what holds for any curve and protocol: the Simplicity model and its tools, primality certificates, the group law of y² = x³ + b, the chord-tangent formulas and their lines, the slope-checked model of the group law | proven, shared |
| [groth16-bn254/](groth16-bn254/) | `BN254` | the Groth16 verifier on BN254: the F_p blocks, the 9 functions, `main` and the export, BN254's fields, curves and groups | M0–M5 done, M6a in progress, M6b–M11 open |
| [bls12-381/](bls12-381/) | `BLS12381` | the verifiers on BLS12-381 (`groth/bls12_381/`) | not started: [bls12-381/README.md](bls12-381/README.md) |

`common` imports nothing from the other two. The rest of this file is about the BN254 part unless it
says otherwise; paths under "Where" are relative to the part's `theories/`.

The program is the Groth16 verifier as a closed Simplicity function, `export : (main, hints) -> 1`:
the export that simplicityhl-simple-groth16's contract imports as `extern fn groth16_verify`.
`groth16-bn254/tools/export.py` writes it from `groth16-bn254/fixtures/multiplier` (that repository's fixture, copied).
The goal is the theorem *if the contract spends, then the Groth16 proof is valid for its public
input, and that input is bound to the spending transaction*. Its proof is built in four levels (below).
So far there are three pieces:

- the base that every level stands on (a Rocq model of Simplicity);
- the first level for one multiplication, proven;
- the deployed 2.8 MB verifier, loaded into Rocq and run there.

## Running

```sh
brew install rocq     # Rocq 9 with its standard library (or opam: rocq-prover)
# with the Rocq Platform (opam), load its switch first, e.g.:
# eval $(opam env --switch='CP.2025.08.0~9.0~2025.08' --set-switch)
cd proofs
just prove            # every proof of every part: a few seconds, then only what changed
just common::prove    # only common/: no export, nothing generated
just bn254::prove     # common and the BN254 verifier, with Check.v's report
just bn254::prove-run # also runs the deployed verifier inside Rocq: about 10 minutes
just bls::main        # the BLS12-381 program, into build/proofs/bls12-381
just                  # every recipe, part by part
```

Each part has its own `justfile` (`common/`, `groth16-bn254/`, `bls12-381/`), which `proofs/justfile` loads
as a module (`common`, `bn254`, `bls`); in a part's folder, `just prove` runs that part's recipe. A part's recipes
run in its folder, and every part builds with the one `_CoqProject` in `proofs/`.

`just bn254::prove` translates the programs into Rocq (`groth16-bn254/theories/Generated/`, not committed), builds every
proof, and prints what each main theorem depends on (`groth16-bn254/theories/Check.v`):

```text
Closed under the global context
```

That line means the theorem follows from the definitions alone: there are no axioms and no
unfinished proofs (`Admitted`). A theorem that used an unproven assumption would list it there.

`just bn254::prove` first runs `export`, which writes the export and the fixture's witness into
`build/proofs/` with this repository's generator (Python 3.10 or newer). `groth16-bn254/tools/export.py` is
simplicityhl-simple-groth16's `tools/groth16.py`, with its `ClosedSym` and `ClosedGroth16` copied
unchanged, so it writes the same program byte for byte.

To work on a proof, check one file (from `proofs/`) after `just prove` has built the rest:

```sh
rocq compile -Q common/theories Common -Q groth16-bn254/theories BN254 groth16-bn254/theories/Examples/FpMulCorrect.v
```

Stepping through a proof interactively needs an editor extension (VsRocq or coq-lsp). Their
language servers are installed with opam; Homebrew has none.

## What is proven

The levels are the ones of the plan: each level is proved from the *statements* of the level below,
never from its code.

| Level | Statement | Where | Status |
| --- | --- | --- | --- |
| 0 | The model: what each Simplicity combinator, jet and SHA-256 context does | `Simplicity/` | definitions, tested (below) |
| 0 | The generator's patterns: paths, sub-words and bits, checks, case trees on a digit | `Simplicity/Layout.v` | **proven** |
| 0 | The export's `BITS8`, `DIGIT8` (a byte as bits, as a nested sum), `select_const` on it, and `TOP2` (six words below 2^254) | `Functions/Words.v`: `BITS8_eval`, `DIGIT8_eval`, `eval_select`, `TOP2_correct` | **proven** |
| 1 | The CRT-Montgomery reduction is exact for every product below `CRT_MAX`, and gives S·R⁻¹ in F_p | `Arith/Montgomery.v`: `reduce_exact`, `reduce_mod_p`, `reduce_bound` | **proven** |
| 1 | Pilot: simple-groth16's `fp_mul.simpl` accepts exactly the right witnesses (below) | `Examples/FpMulCorrect.v`: `fp_mul_correct` | **proven** |
| 1 | Every F_p block the Groth16 export uses (`mul`, `reduce_dot`, `mul_const`, `lin_const`, `add`, `neg`, `sub`, and curve.py's zero, equality and range checks): its word, its bound, its value in F_p | `Arith/Blocks.v`; `Tests/BlocksExport.v` checks they are the export's text | **proven** |
| 1 | The checker of the block IR is sound, for every input; a function is its IR, read back by `decompile` and checked by conversion | `Cert/IR.v`: `acheck_sound`; `Cert/Decompile.v` | **proven** |
| 1 | The export's `EVAL`: on six words below 2^254 and t^2 within `KB`, a word within `EVAL_HI` whose field element is a(t) | `Functions/Eval.v`: `EVAL_spec` | **proven** |
| 1 | A run that succeeds has passed its top-2-bit checks, so the checked words are below 2^254 | `Cert/IR.v`: `guards_sound`, `cert_guarded` | **proven** |
| 1 | The doubling steps `STEP_D_` and `STEP_D`: the next loop state within the loop's bounds (`pairing.bounds()`, the invariant), each word in F_p the step of `pairing.relations`; `STEP_D` also checks a below 2^254 and folds a(z) into so | `Functions/StepD.v`: `STEP_D__spec`, `STEP_D_spec` | **proven** |
| 1 | The addition step `STEP_A`: likewise, with Q, the window factors and the slope's relation λ(xQ − x) = yQ − y | `Functions/StepA.v`: `STEP_A_spec` | **proven** |
| 1 | `QCHUNK`: Q's 8 words below 2^254, and the next Horner sum qz·z^16 + q_0 + q_1 z^2 + … + q_7 z^14 within qz's bound | `Functions/QChunk.v`: `QCHUNK_spec` | **proven** |
| 1 | `T6`: (σ + B2, σ − B2) at z, σ(z) = z(K + B1² + z²B2(B1 + z²B2)) | `Functions/T6.v`: `T6_spec` | **proven** |
| 3 | `pairing.relations` over a ring (the spec of the loop), and `num_ring z` (F_p at z): on the fixture's witness, the 128 relations at z and their combination S are the generator's | `Pairing/Relations.v`; `Tests/RelationsTest.v`: `relations_fixture`, `combine_fixture` | definitions, tested |
| 1 → 3 | On the loop's values at z, each step function's spec is one step of `relations`' loop, its new relations added to the Horner sums se and so | `Pairing/Bridge.v`: `stepd_step`, `stepdc_step`, `stepa_step` | **proven** |
| 0 | `main`'s loop is its 88 steps in order (the list rebuilds the program's last step), step k of kind `STEPS[k]`, committing as `COMMIT[k]` | `Main/Loop.v`: `main_loop_term`, `main_loop_kinds`; `Main/Steps.v`: `loop_eval` | **proven** |
| 0 | A shared step body of `main`'s loop that succeeds is its step function on its part of the state, the transcript absorbing the leaf, the rest kept | `Main/Bodies.v`: `body_d_`, `body_dc`, `body_am`, `body_ap` | **proven** |
| 1 → 3 | Each shared step of `main`'s loop takes a state matching `Relations`' state at z (with se, so) to one matching the next, the committed words below 2^254; `n1501` is −Y_B | `Main/StepOk.v`: `step_d_ok`, `step_dc_ok`, `step_ap_ok`, `step_am_ok`, `n1501_neg` | **proven** |
| 1 → 3 | If every step keeps the loop invariant, a run of `main`'s loop that succeeds ends in `Relations`' fold over `STEPS` at z; the 81 shared steps keep it, given their leaf and constants | `Main/LoopInv.v`: `loop_inv`, `shared_step_ok` | **proven** (window steps, leaves: next) |
| 2 | F_p2 to F_p12 and the curve formulas | | to do |
| 3 | The pairing check: its checks pass ⇒ e(A,B) = e(α,β)·e(L,γ)·e(C,δ) | | to do: the main math |
| 4 | The contract spends ⇒ Groth16.Verify(vk, x, π) and x = H(sighash, c) | | to do |

Two files run programs instead of proving things about them. They check that the model is right,
because a proof about a wrong model would be about the wrong program:

- `Tests/Sha256Tests.v`: the SHA-256 jets against Python's hashlib (`sha_256_block` too, which main's
  last check uses), including the contract's Merkle node on the fixture.
- `Run/RunVerifier.v` (`just bn254::prove-run`): the deployed verifier, `groth16_verifier.simpl`, run
  in the model:
  - it accepts the fixture witness, as the Bit Machine does;
  - on the 11 differential cases of `fixtures/multiplier/cases.json` (the cases of
    simplicityhl-simple-groth16's `contracts/tests/groth16.rs`) whose binding holds, it accepts
    exactly the proofs arkworks accepts.

### The pilot, `fp_mul.simpl`

`fp_mul.simpl` is one multiplication in BN254's field, the smallest piece of the verifier: 23
generated lines. Its witness is two words, a and b. The theorem says which witnesses it accepts, for
every possible witness:

```coq
Theorem fp_mul_correct (w : env) :
  eval w main VUnit = Some VUnit <->
  exists a b, w "w_in" = Some (input a b) /\
    0 <= a < 2 ^ 254 /\ 0 <= b < 2 ^ 254 /\
    (fe a * fe b) mod p = fe expected.
```

In words: the program accepts exactly the witnesses that are two words below 2^254 whose field
elements multiply to the expected element. It accepts no other witness (soundness), and it accepts
every such one (completeness).

`fe x` is the field element of the Montgomery word x, x·R⁻¹ mod p. The program is, by conversion, three blocks
of the library (`main_blocks`), and the proof uses only their statements:

1. The bit checks (`top2_check`, `n16`–`n21`) give a, b < 2^254.
2. So a·b < `CRT_MAX`, the precondition of `mul_spec` (`n1`–`n9`), which gives the reduced word, below 2p,
   and its field element.
3. Being below 2p is what `assert_eq_const_spec` (`n11`–`n15`) needs.

simple-groth16's own notes on this example warn that without the bit checks, a pair of words could
give the expected word for a wrong product. The theorem shows that the checks prevent it.

## What the proofs rest on

A theorem is only as good as what it assumes. The full list:

1. **The model of Simplicity** (`Simplicity/Term.v`). The denotational semantics of
   BlockstreamResearch/simplicity's `Coq/Simplicity/Core.v`, written untyped: a value of the wrong
   shape makes a program fail. On the well-typed programs and inputs that Simplicity accepts, the two
   agree. The Bit Machine's resource limits and the spend's budget are outside the model; they can
   only make a program fail where the model succeeds.
2. **The jets** (`Simplicity/Jets.v`, `Simplicity/Sha256.v`). What each jet computes, as Simplicity's
   specification and its C implementation (simplicity-sys 0.8) define it. These are checked by the
   runs above, not proven; the C code is Blockstream's.
3. **The translation** (`common/tools/simpl2rocq.py`, `common/tools/wit2rocq.py`). It maps each `.simpl` line
   one-to-one onto a Rocq definition, and refuses any construct the model lacks. It is small enough
   to read in full. Later, computing the program's CMR inside Rocq will tie the Rocq term to the
   contract's address (the CMR is in simplicityhl-simple-groth16's `contracts/src/artifacts/metadata.json`).
4. **Rocq** itself, and the levels' cryptographic assumptions, once level 3 states them:
   Groth16's soundness, and SHA-256 behaving as a random oracle for the Fiat–Shamir challenges.

## Layout

```text
proofs/
├── justfile                       prove, clean; loads the parts' justfiles as modules common, bn254, bls
├── _CoqProject                    the three roots: Common, BN254 (BLS12381 with its first file)
├── common/                        root Common: imports nothing from the other parts
│   ├── theories/
│   │   ├── Simplicity/            level 0: the model
│   │   │   ├── Value.v            values, and words of 2^k bits
│   │   │   ├── Sha256.v           SHA-256, and the jets' hashing context
│   │   │   ├── Jets.v             what each jet computes
│   │   │   ├── Term.v             combinators and eval
│   │   │   └── Layout.v           the generator's patterns: paths, sub-words, checks, case trees, balanced trees, sums
│   │   ├── Cert/Lift.v            a term read through a pair (main's terms in the export)
│   │   ├── Math/                  Prime.v (Pocklington certificates), Affine.v (chord-tangent formulas and lines over any
│   │   │                          field), GroupLaw.v, PointGroup.v (y^2 = x^3 + b as a group), Hasse.v (the labelled axiom),
│   │   │                          GroupModel.v (the slope-checked model of the group law)
│   │   └── Tests/Sha256Tests.v    the model against hashlib
│   ├── tools/                     simpl2rocq.py, wit2rocq.py, gen_tests.py
│   └── justfile                   prove, sha256-tests, clean
├── groth16-bn254/                 root BN254: the Groth16 verifier on BN254
│   ├── roadmap.md                 the milestones, ticked as they are done
│   ├── fixtures/multiplier/       the contract's key, proof and differential cases
│   ├── theories/
│   │   ├── Arith/                 level 1: Constants.v, Montgomery.v, Blocks.v (the F_p blocks)
│   │   ├── Cert/                  IR.v (the block IR, its checker, soundness), Decompile.v, Guards.v, Zp.v (ring modulo p)
│   │   ├── Pairing/               Bounds.v (the generator's bounds), Relations.v (pairing.relations over a ring), Bridge.v
│   │   ├── Functions/             the export's 9 functions: Words.v (BITS8, DIGIT8, TOP2), Eval.v, StepD.v (STEP_D_, STEP_D),
│   │   │                          StepA.v, QChunk.v, T6.v
│   │   ├── Main/                  simple-groth16's own program: setup, the loop and its windows, final, range, Impl.v, Export.v
│   │   ├── Math/                  BN254's integers, primes, fields, flat form, curves, lines, Frobenius, group orders
│   │   ├── Examples/FpMulCorrect.v  the pilot
│   │   ├── Tests/                 BlocksExport.v (the blocks are the export's text), RelationsTest.v
│   │   ├── Run/RunVerifier.v      the deployed verifier, run (just bn254::prove-run)
│   │   ├── Check.v                the results, and what they rest on
│   │   └── Generated/             written by just prove, not committed
│   ├── tools/                     export.py, rel2rocq.py, loop2rocq.py, group_data.py, prime_cert.py
│   └── justfile                   export, main, prove, prove-run, clean
└── bls12-381/                     root BLS12381: not started (README.md)
    └── justfile                   main, translate, prove, clean
```

The pilot's program is `../examples/fp_mul.simpl`. The next steps are the milestones in
[groth16-bn254/roadmap.md](groth16-bn254/roadmap.md).

[rocq]: https://rocq-prover.org
