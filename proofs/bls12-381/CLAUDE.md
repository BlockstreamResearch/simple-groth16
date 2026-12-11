# CLAUDE.md: the BLS12-381 Rocq proofs

Read this file at the start of every session that works in `proofs/bls12-381/`. It covers what the work is for,
which roadmap is yours, what you may touch, how to reuse BN254, what to write down before you stop, and how the
two tracks merge. Paths are relative to `proofs/bls12-381/` unless they start with `../`.

## Purpose

We want a machine-checked theorem about simple-groth16's BLS12-381 Groth16 verifier. The program is `main`, written
by `just bls::main` for the key in `examples/multiplier_bls12381` (one public input, bound to the spending
transaction). The theorem:

> If `main` accepts a witness, then the Groth16 pairing equation e(A, B) = e(α, β)·e(L, γ)·e(C, δ) holds for the
> proof (A, B, C) and the public input x, B is in G2, and x is bound to the transaction. The only other case is
> that a Fiat–Shamir challenge (r or z) was bad.

This holds modulo the labelled axioms in [roadmap.md](roadmap.md). The Python generator stays outside the trusted
base. Rocq checks the program's own text, translated by `../common/tools/simpl2rocq.py`.

The work copies the BN254 proofs (`../groth16-bn254/`, M0–M6a done) and changes what BLS12-381 does differently.
[README.md](README.md) lists those differences.

It is split into two tracks that run at the same time in two Claude sessions, and a coordinator that merges them:

| Track | Proves | End theorem | Roadmap |
| --- | --- | --- | --- |
| **A, implementation** | the program: jets, two-word F_p blocks, the checker, the 68-step loop, setup, final, binding | `main_impl`: acceptance ⇒ facts at z (the combined relations equal Q(z)·M(z), r and z are SHA-256 of the transcript, curve checks, ranges) | [roadmap-impl.md](roadmap-impl.md) |
| **B, math** | fields, curves, Frobenius, group orders, torus and residue witness, relations ⇒ pairing, spec, key constants | `relations_sound` and `root_count`: the facts at z ⇒ the pairing equation and B ∈ G2, or a bad challenge | [roadmap-math.md](roadmap-math.md) |
| **coordinator** | G0 (the shared base, before the split), the merge, the join | `main_sound` (A's theorem composed with B's) | [roadmap.md](roadmap.md) |

## Which session are you?

Run `git branch --show-current`:

| Branch | Default worktree (from the repo's parent folder) | You are | Your roadmap |
| --- | --- | --- | --- |
| `feat/rocq-bls-impl` | `simple-groth16-bls-impl/` | track A | `roadmap-impl.md` |
| `feat/rocq-bls-math` | `simple-groth16-bls-math/` | track B | `roadmap-math.md` |
| `feat/rocq-proofs-bls` | `simple-groth16/` | coordinator | `roadmap.md` |

**One branch since 2026-12-10 (D-G-14).** The user: "You can commit everything on one branch". All work, the
coordinator's and the tracks', is committed on `feat/rocq-proofs-bls` in `simple-groth16/`; the branches
`feat/rocq-bls-impl` and `feat/rocq-bls-math` and their worktrees are no longer used (track A's commits were
merged at `e1c909a`). The branch no longer tells you your track: the user's first message, or **Resume here** in
`roadmap.md`, does. The ownership table below still decides which files each track edits.

If the app started you in a worktree of its own, its branch name differs: the user's first message says which
track you are. Write that branch name under **Resume here** in your roadmap. If you cannot tell which track you
are, or G0 is not ticked in `roadmap.md`, stop and ask the user. Do not start a track before G0.

## Start of every session

1. Load the Rocq switch: `eval $(opam env --switch='CP.2025.08.0~9.0~2025.08' --set-switch)`. Despite its name it
   holds Rocq 9.1.1, Stdlib 9.0.0 and MathComp 2.6.0 (D-G-10). `make` must be GNU Make 4.3 or later (Homebrew's,
   with `/opt/homebrew/opt/make/libexec/gnubin` first on PATH): macOS's 3.81 fails on Rocq's makefiles.
2. Run `git status` and `git log --oneline -5`. You must be on your branch, with a clean tree.
3. Read your roadmap's **Resume here**, **Decisions** and the last 10 **Log** lines. Read the **Sync points** section of
   `roadmap.md`.
4. Read the other track's requests to you: its roadmap's **Requests** section (on the one branch, the file
   itself; with separate branches, `git show <branch>:proofs/bls12-381/roadmap-impl.md`).
5. Run `cd proofs && just bls::prove`. It must pass before you change anything. Quote the tail of its output to the user.
6. Take the first unticked box after the stop point.

## Ownership: who may edit what

This table is what makes the merge easy: no file has two writers.

| Path | Owner | Everyone else |
| --- | --- | --- |
| `theories/Base/` (`Params.v`, `Zp.v`, `OnCurve.v`) | the coordinator at G0, then **frozen** | read only. A change is a request in your roadmap; the coordinator decides it. |
| `theories/{Arith,Cert,Functions,Pairing,Main,Examples,Tests,Run}/`, `theories/CheckImpl.v` | A | B reads `Pairing/Relations.v` after S1 and never edits A's files |
| `theories/{Math,Algebra,Spec,Keys}/`, `theories/CheckMath.v` | B | A does not import them |
| `theories/Generated/` (git-ignored) | A writes `Generated/Main*.v`, `Witness*.v`, `Rel*.v`, `Samples*.v`; B writes only `Generated/Keys*.v` | |
| `theories/Join/`, `theories/Check.v` | the coordinator, after the merge | |
| `tools/` | per file: A: `rel2rocq.py`, `loop2rocq.py`; B: `prime_cert.py`, `group_data.py`, `keys2rocq.py` | copy a tool if you need it; do not share one |
| `justfile` | the coordinator wrote `prove` and the two sections at G0 | A edits only `gen-impl`, `prove-run` and the recipes under `# ---- track A`; B edits only `gen-math` and the recipes under `# ---- track B` |
| `../_CoqProject` | each track adds lines **only** inside its own block, just above its end marker | |
| `roadmap-impl.md` / `roadmap-math.md` | A / B | |
| `roadmap.md`, `CLAUDE.md`, `README.md`, `../README.md`, `../justfile` | the coordinator | a track writes requests in its own roadmap |
| `../common/theories/Simplicity/Jets.v`, `../common/tools/simpl2rocq.py`, `../common/tools/gen_tests.py`, new files in `../common/theories/Tests/` | A, only to add the missing jets (A1) | |
| everything else in `../common/` and all of `../groth16-bn254/` | nobody | read and copy only |

Hard rules:

- Never `Require` anything from the `BN254` root. Import `Common` freely.
- Every commit builds: `just bls::prove` is green, nothing is `Admitted`, and the only `Axiom`s are the labelled ones
  in `roadmap.md`. A box that is not finished stays unticked; commit only what builds.
- Installing anything (opam packages, pip) is a download: ask the user first, and record the outcome as a decision.
- Do not merge the other track's branch, except B once at S1 (see `roadmap.md`). On the one branch (D-G-14)
  there is nothing to merge: B reads `Pairing/Relations.v` in place, at or after the S1 commit.

## Reuse BN254 by copying

Copy, then adapt. Most of the BLS12-381 work is the BN254 work with other constants, two-word field elements and a
simpler loop. The **Reuse map** in your roadmap lists, for each BLS file, the BN254 file to start from.

1. Before you write a `.v` file or a tool, find its counterpart in the Reuse map, or by searching
   `../groth16-bn254/theories/`. If there is one, copy it with `cp` to the same relative path here, keeping its name.
2. Then adapt it. Change `From BN254` to `From BLS12381`, and the imports of `Arith.Constants`/`Cert.Zp`/
   `Pairing.Relations`/`Main.SetupChecks` that only fetched p, the F_p2 helpers or the curve checks to
   `Base.Params`/`Base.Zp`/`Base.OnCurve`. Change the constants
   and the statements, and keep the lemma names and the proof structure wherever the math is the same. Then
   `diff ../groth16-bn254/theories/X.v theories/X.v` shows exactly what BLS12-381 changes.
3. Begin the file's header comment with `Copied from groth16-bn254/theories/X.v (commit <short hash>).`, followed
   by one line saying what changed.
4. Before you start a box, read the BN254 roadmap's box for the same step (`../groth16-bn254/roadmap.md`). Its notes
   ("Traps", times, the gate decisions) apply here.
5. If a copied lemma does not depend on the curve, keep your copy and log a decision "candidate for `common/`". The
   coordinator promotes it at G5. Do not edit `common/` for it.
6. Update the file's status in your Reuse map: `copied` → `adapted` (it compiles) → `proven` (its main lemmas are closed).

## Decision log (mandatory)

Every roadmap has a **Decisions** section. Its purpose is that no later session has to rediscover why the work
looks the way it does, or try again an approach that already failed. Add an entry, in the same commit as the work
it explains, whenever you:

- choose between approaches (a representation, a tactic strategy, a library, where a lemma lives);
- abandon an approach. Record what failed, with the error or the time it took;
- leave the BN254 pattern, or drop or cut down a box;
- get a decision or approval from the user. Quote their words and the date;
- answer, or make, a request to the other track or the coordinator.

The format is one entry per decision. Entries are append-only: to change one, add a new entry and mark the old one
"superseded by D-x-nn".

```text
- D-A-07 (2026-12-14) Two-word values in the IR carry two bounds (b0, b1).
  Options: (a) one bound on X0 + rho X1; (b) a bound per word, as fp.py. Chose (b): the generator's bounds are per
  word, so `acheck` can copy them. Consequence: `AWord2`; each block case reads b0, b1. By: me (user agreed).
```

The IDs are `D-A-nn` for track A, `D-B-nn` for track B and `D-G-nn` for the coordinator. The **Log** is separate.
It records what happened (dated results, build times, traps found). Decisions records why.

## Before you stop

Do this after every ticked box. Do it again before you end a session, when your context is getting long, and at
once on a usage-limit notice.

1. **Tick** the box, and add one line: the files and the names of the main lemmas.
2. **Log**: a dated line with the result, the build time of the slow files, and any trap you found.
3. **Decisions**: an entry for every choice you made, including approaches you abandoned.
4. **Reuse map**: update the status of the files you touched.
5. **Resume here**: write the exact stop point: the file and lemma, what fails or is next, and the command to run.
   A new session must be able to continue from this section alone.
6. **Interface** (A only): when A3 is done, write `Published for track B: Pairing/Relations.v at <commit>`.
7. **Requests**: anything you need from the other track or the coordinator, or "none".
8. Run `just bls::prove`, quote its tail, and commit: `bls-impl: A5 two-word products` (B: `bls-math: …`, the
   coordinator: `bls: …`). You may commit without asking. Do not push unless the user asks.
9. On a usage limit, after 1–8: write the user a short handoff message in chat. It names the worktree, branch, last
   commit, how to load the environment, the next box, and these rules.

## Milestones

Yes, keep them. Without them, parallel sessions lose their place. Each milestone is one area with a theorem that can
be checked at its end. Each box is one commit and fits in one session (2–4 hours).

- IDs are stable (A1–A11, B1–B9, G0–G5, J1–J3) and other files refer to them. Never renumber. To split a box, make
  sub-boxes (A5a, A5b).
- You may add a milestone only to your own roadmap, together with a decision entry that says why.
- Sizes are estimates. Record the real number of sessions in the Log when a milestone is done.
- A **gate** box (A6) ends in a decision: record it before going on.

## How the tracks merge

See [roadmap.md](roadmap.md), sections **Sync points** and **G1–G4**. In short:

- The tracks share nothing but `Base/`, which is frozen at G0. A's `Pairing/Relations.v` goes to B once, at S1:
  B merges A's branch at the commit A published.
- At the end, the coordinator merges B, then A, into a merge branch, builds everything from clean, then writes
  `Join/` and `Check.v`.
- Because of the ownership table, the only expected conflicts are in `../_CoqProject` and `justfile`: keep both
  sides. To see conflicts early, without changing anything, run
  `git merge-tree --write-tree feat/rocq-bls-impl feat/rocq-bls-math`.

## Traps carried over from BN254

The full list is in `../groth16-bn254/roadmap.md`, in the boxes and the Log. These cost the most time:

- **Unary nats hang or segfault.** Never let `Pos.to_nat` of a large constant, or `x ^+ pn`, be unfolded by `/=`,
  `//`, `rewrite` or conversion. Seal p in a module (BN254's `PNI`), and prove such steps as lemmas on variables.
- **State lemmas for any input.** A proof about a concrete input makes the kernel evaluate the program at `Qed`
  (more than 100 s). See `eval_tree2` in BN254's `Functions/Eval.v`.
- **`Zp`'s setoid ring shadows Z's `ring`** inside its section. Prove pure-Z steps outside the section.
- **`decompile` must not grow** (a 175 MB `.vo`). Add templates through `decompile_ck`.
- **Stdlib's `ring`/`nsatz` fail on MathComp fields.** Use MathComp 2.6's built-in `ring`/`field` (algebra-tactics).
- **`f_equal` or conversion between loop folds spelled differently hangs.** State the lemma over abstract values,
  then instantiate it.
- Quote the relevant output of every build or test you run in your reply to the user.
