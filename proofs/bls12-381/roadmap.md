# Roadmap: the BLS12-381 proofs, general (split, sync, merge, join)

This file belongs to the coordinator session (branch `feat/rocq-proofs-bls`). It covers what comes before the split
(G0), the one sync point between the tracks (S1), the merge (G1–G5), and the join that proves the final theorem
(J1–J3). The tracks never edit this file. They write requests in their own roadmaps, and the coordinator copies
them here. Read [CLAUDE.md](CLAUDE.md) first.

## Resume here

- **Stopped at:** G0 done (2026-12-10). **One branch** since then (D-G-14): everything is committed on
  `feat/rocq-proofs-bls`, track A's work merged at `e1c909a`. **Next:** track A continues here (A4's pilot); track B
  starts when the user asks, on this branch. G1–G3 reduce to building from clean.
- **Track A** ([roadmap-impl.md](roadmap-impl.md)): started 2026-12-10 by this session (D-G-13). A1 (but its last
  box) and A3 done; **S1 published: `Pairing/Relations.v` at `c47f2f3`** on `feat/rocq-bls-impl`.
- **Track B** ([roadmap-math.md](roadmap-math.md)): not started.
- **G0 commit:** the commit `bls: G0 base` on `feat/rocq-proofs-bls` (its hash: `git log --format=%h -1 --grep='bls: G0 base'`). Both track branches start from it.

## Target (pins)

| | |
| --- | --- |
| simple-groth16 revision | `a0290b70c5fede4dff89d5fcf2ab19091b72d777` (branch `feat/rocq-proofs-bls`) |
| program | `main`, written by `just bls::main`: `tools/groth16_snarkjs.py program examples/multiplier_bls12381/verification_key.json --values 1` |
| key (sha256 of `examples/multiplier_bls12381/verification_key.json`) | `db0532179aa6d6b850f7307f222f055bb9475c2ea0d75d693fdfa8c33bd064a8` |
| `main` text (sha256), 8,252,008 bytes | `3ed229c8cce63cc3bd21bcd70eb1c22186074d8ee31ab438ff3f0d04dfc2893d` |
| `main` definitions | 26,039, of which 19,702 are constants (`k…`) and 80 are witness nodes (`w_in`, `wl0`..`wl67`, `wq`, `wpsel`, `wpad0`..`wpad8`) |
| cost | 142,890,865 mWU before padding; the generator takes about 5 s |

If the generator or the key changes, the coordinator updates this table and logs it. The tracks check `main`'s
sha256 in `gen-impl`, as BN254 checks `functions_sha256`.

The final theorems:

```text
main_impl       (A, A11): eval w main tt = Some tt -> ImplFacts w           (facts at z, binding, ranges, curves)
root_count      (B, B8) : ImplFacts' -> RelationsHold \/ BadChallenge r \/ BadChallenge z
relations_sound (B, B8) : RelationsHold -> e(A,B) = e(alpha,beta) e(L,gamma) e(C,delta) /\ B in G2
main_sound      (J1-J3) : eval w main tt = Some tt ->
                            Groth16Verify vk x pi /\ Bound x tx \/ BadChallenge r \/ BadChallenge z
```

`ImplFacts'` is the part of `ImplFacts` stated with `Base/` and `Pairing/Relations.v` only, so J1 is mostly
composition. Out of scope: an export (BLS has none; D-G-08), fflonk (`fflonk.py`, `msm.py`: later), and Groth16's
own soundness (BN254's M9–M11: it does not depend on the curve, so it can be shared later).

## The split

The order is G0 (the base, frozen), then A and B in parallel (they share one sync, S1), then G1–G4 (the merge),
then J1–J3 (the join), which gives `main_sound`.

| Step | Track A, implementation (`feat/rocq-bls-impl`) | Track B, math (`feat/rocq-bls-math`) |
| --- | --- | --- |
| 1 | A1 the missing jets; `main` translates | B1 integers and primes |
| 2 | A2 `main` runs in the model | B2 the tower is a field |
| 3 | A3 `Pairing/Relations.v` → **publishes S1** | B3 the flat form |
| 4 | A4 two-word Montgomery | B4 curves and lines (M-type) |
| 5 | A5 the two-word blocks | B5 Frobenius, ψ |
| 6 | A6 the checker (gate) | B6 group orders, G2 membership |
| 7 | A7 the loop's shape | B7 the torus, the residue witness |
| 8 | A8 steps, loop invariant, windows | B8 **merges S1**, then `root_count`, `relations_sound` |
| 9 | A9 setup | B9 spec, Groth16 Verify, the key's constants |
| 10 | A10 final | |
| 11 | A11 `main_impl` | |

The rows do not mean the steps happen at the same time; each track goes at its own pace.

Why it splits here:

- It follows BN254's two tracks, I (implementation) and S (spec and math), which were planned to run in parallel.
- The dependency goes one way and comes late. B needs A's `Pairing/Relations.v` only at B8. A3 makes it early
  (it is a port of Python). A needs nothing from B: its statements are about integers mod p, through `Base/`.
- No file has two writers (CLAUDE.md, **Ownership**). Merging only adds files, plus lines in two marked blocks.
- The two tracks are of similar size: about 20–34 sessions for A and 20–31 for B.

## Interface between the tracks

**`Base/`, written at G0 and frozen.** Neither track edits it. A change is a request; the coordinator makes it on
the base branch, and both tracks then merge the base branch (it changes only `Base/`).

| File | Contents | Copied from (BN254) |
| --- | --- | --- |
| `Base/Params.v` | `x` (= −0xd201000000010000), `X_ABS`, `p`, `r` (each checked against its formula in x by `vm_compute`); `fp2`, `f2mul`, `f2conj`, `f2neg` (Z pairs mod p); `XI` = (1, 1), `TWIST_B` = (4, 4); `g2pt`, `g2_neg`, `FROB1_2`, `FROB1_3`, `g2_frobenius` (ψ); `FROB_W` (`poly.FROB_W`: t = w^p, two terms); `kind` = `KD \| KA`, `ATE_BITS`, `STEPS`, with `steps_count` (63 D, 5 A) | the head of `Pairing/Relations.v`; `Arith/Constants.v` (only p); `Math/BN254.v` (the integers) |
| `Base/Zp.v` | `eqp` and the ring modulo p | `Cert/Zp.v` (import `Base.Params` instead of `Arith.Constants`) |
| `Base/OnCurve.v` | `on_g1 x y := eqp (y·y) (x·x·x + 4)`, `on_g2` with `TWIST_B`, and the fact that `TWIST_B` = 4ξ | `Main/SetupChecks.v`, lines 17–30 |

The constants come from `groth/bls12_381/ref.py` and `poly.py`. Print them with a scratch script, or with
`tools/params.py` if G0 decides to keep one (log the choice).

**`Pairing/Relations.v`, A's, published to B at S1.** It is the spec of the loop over `ring_ops`; `num_ring z`
evaluates it at z. A's `main_impl` concludes with its `combine`; B's `root_count` and `Param.v` start from it.

**Constants both sides define.** Some, like δ's lines in A's `LINES` or ω, are needed by both tracks and cannot
wait for `Base/`. Each track defines its own and logs it, and J2 proves the two equal by computation.

## Sync points

| ID | When | Who publishes | Who takes it | How |
| --- | --- | --- | --- | --- |
| S1 | A3 done | A: `Published for track B: Pairing/Relations.v at <hash>` under its **Resume here** | B, before B8 | B runs `git merge <hash>` (A's branch, at that commit) and logs the hash. After that, A only adds to `Relations.v`. A change to an existing definition is a request to B with a decision entry. |
| (base) | the coordinator changes `Base/` or merges BN254 work into `feat/rocq-proofs-bls` | the coordinator logs it here | both tracks, at the start of their next session | `git merge feat/rocq-proofs-bls`: no conflicts, since it touches only `Base/` and `groth16-bn254/` |

There are no other cross merges. To see what a merge would do without changing anything (git 2.38 or later):

```bash
git merge-tree --write-tree --name-only feat/rocq-bls-impl feat/rocq-bls-math
```

## Labelled axioms (what `Check.v` may list)

1. The model of Simplicity: `Term.v`, the jets in `Jets.v` and `Sha256.v` (definitions, tested; `Tests/`, A2's run).
2. Hasse's bound (`Common.Math.Hasse`), for E(F_p) and E′(F_p2).
3. Bilinearity of the pairing on G1 × G2, for the key's GT constants and the sign conventions, if B8 cannot avoid it.
4. SHA-256's collision resistance, only if the CMR and pruning are added (J4).
5. Outside Rocq: the Fiat–Shamir probability (the theorem keeps the bad challenges explicit), and Rocq itself.

A new axiom is a decision for the coordinator and the user, never for a track alone.

## Milestones

### G0: The base, before the split (coordinator, one session)

- [x] `theories/Base/Params.v`, `Base/Zp.v` and `Base/OnCurve.v` as in **Interface** (copied from BN254, as CLAUDE.md
  says). `vm_compute` checks: p and r against x and against `ref.P`, `ref.R`; `steps_count`; `FROB1_2` and
  `FROB1_3` against their definitions as powers of ξ (on Z pairs).
- [x] `../_CoqProject`: add `-Q bls12-381/theories BLS12381`, the three `Base/` files, and the two blocks:
  ```text
  # ---- BLS12381 track A (impl): add your files on the lines just above the end marker
  # ---- end of track A
  #
  #
  # ---- BLS12381 track B (math): add your files on the lines just above the end marker
  # ---- end of track B
  ```
- [x] `../.gitignore` (`proofs/.gitignore`): `bls12-381/theories/Generated/`.
- [x] `justfile`: `prove` depends on `gen-impl` and `gen-math` (stubs that do nothing), then builds every
  `bls12-381/` file of `_CoqProject`. Add `prove-run` (a stub) and the section markers `# ---- track A` and
  `# ---- track B`. `just prove` in `proofs/` is green for all three parts; quote it.
  Done: `Params.v` (`r_of_x`, `p_of_x`, `p_div3`, `frob1_2_def`, `frob1_3_def`, `psi_x_inv`, `psi_y_inv`,
  `twist_b_xi`, `ate_bits_ok`, `steps_count`: 63 D, 5 A, 68), `Zp.v` (`Zp_ring`, `half3_spec`), `OnCurve.v`
  (`on_g1`, `on_g2`). `bls::prove` builds from `_CoqProject.bls` (D-G-11). From clean: `just bls::prove` 17 s
  (`bls12-381: built 3 files`); `just bn254::prove` 12 min 38 s, 211 "Closed under the global context".
- [x] Commit (`bls: G0 base`), and write the hash under **Resume here**. Then make the worktrees:
  ```bash
  git worktree add ../simple-groth16-bls-impl -b feat/rocq-bls-impl feat/rocq-proofs-bls
  ```
  ```bash
  git worktree add ../simple-groth16-bls-math -b feat/rocq-bls-math feat/rocq-proofs-bls
  ```
- [ ] Start the two sessions, one in each worktree, with these first messages:
  - A: `You are track A (implementation) of the BLS12-381 Rocq proofs, on branch feat/rocq-bls-impl. Read
    proofs/bls12-381/CLAUDE.md, then proofs/bls12-381/roadmap-impl.md, and continue from its "Resume here".`
  - B: `You are track B (math) of the BLS12-381 Rocq proofs, on branch feat/rocq-bls-math. Read
    proofs/bls12-381/CLAUDE.md, then proofs/bls12-381/roadmap-math.md, and continue from its "Resume here".`

### G1: Ready to merge (each track, then the coordinator)

- [ ] Each track has reached the end of its roadmap (`CheckImpl.v` or `CheckMath.v` reports as expected), or the user
  asks for an intermediate merge. Each track's **Resume here** is current; its **Decisions** and **Requests** are
  complete; its last commit builds from clean.
- [ ] Copy the tracks' open requests and cross-track decisions here, then settle each one with the user.
- [ ] Run `git merge-tree` (above) and record the conflicts it reports. If the ownership rules held, the only
  conflicts are in `_CoqProject` and the justfile.

### G2: Merge (coordinator)

- [ ] On a merge branch, so the base stays clean until the build passes:
  ```bash
  git switch -c feat/rocq-bls-merge feat/rocq-proofs-bls
  ```
  ```bash
  git merge --no-ff feat/rocq-bls-math
  ```
  ```bash
  git merge --no-ff feat/rocq-bls-impl
  ```
  B goes first: it touches nothing outside `bls12-381/`. A brings the jets in `common/`.
- [ ] Settle conflicts by these rules, and log each one. In `_CoqProject` and the justfile, keep both sides. In
  `common/` (if BN254's session also added `sig_all_hash`), keep one definition and check that both parts still
  build. A conflict in any other file means an ownership rule was broken: find the cause, and log it as a decision.

### G3: Build from clean (coordinator)

- [ ] `cd proofs && just clean && just prove`: all three parts. Quote the reports of `CheckImpl.v` and `CheckMath.v`,
  and record the time.
- [ ] `just bls::prove-run` (A2's run), if A2 kept it.
- [ ] Fast-forward the base: `git switch feat/rocq-proofs-bls && git merge --ff-only feat/rocq-bls-merge`. Push only
  if the user asks.

### G4: Docs (coordinator)

- [ ] `README.md` (in `bls12-381/`): "What is proven", a table built from the tracks' ticked boxes (as BN254's README
  has), the layout, and how to run. Remove "(not started)".
- [ ] `../README.md`: the BLS12-381 row of the parts table, and the layout.
- [ ] Mark both track roadmaps as merged under their **Resume here**, with the merge commit.

### G5: Promote shared lemmas to `common/` (coordinator, optional)

- [ ] For each decision tagged "candidate for `common/`": move the lemma to `common/`, change both parts to import
  it, and check that BN254 and BLS12-381 still build. One commit per lemma group.

### J1: `main_sound` (coordinator, after G3)

- [ ] `Join/Impl2Math.v`: `ImplFacts` (A11) implies the hypotheses of `root_count` (B8). Here go the bridges that
  need both sides, such as A's block-level F_p2 helpers versus MathComp's F_p2 (BN254's `Math/Fp2.v` pattern),
  and A's constants versus B's.
- [ ] `Join/Sound.v`: `main_sound`, the composition of `main_impl`, `root_count` and `relations_sound`.

### J2: The key's constants (coordinator)

- [ ] `main`'s constants (A's `LINES`, the window tables, τ, the (α, β) value) are the ones B9 checked against the
  key, by computation.

### J3: The final theorem and the report (coordinator)

- [ ] `Check.v`: requires `CheckImpl.v`, `CheckMath.v` and `Join/`; prints `Print Assumptions main_sound`. That lists
  exactly the labelled axioms above. `just prove` prints it.
- [ ] Optional (J4): the CMR computed in Rocq, and pruning, together with BN254's M7b.

## Requests (copied from the tracks)

- none

## Decisions (across the tracks)

- D-G-01 (2026-12-10) **Two tracks: A, implementation (the program to facts at z), and B, math (fields to the
  pairing equation), and a coordinator for the base, the merge and the join.** Options: split by levels (this),
  split by halves of the program (setup/loop versus final), or one session. Chose levels: it is BN254's I/S split,
  the dependency is one-way and late (S1), and the files are disjoint. By: the user asked for two parallel sessions
  that merge easily.
- D-G-02 (2026-12-10) **Reuse BN254 by copying files into `bls12-381/theories/`, never by importing `BN254`.** The
  user's words: "we need to reuse as much as we can, just via copying needed proofs". Why: the parts stay
  independent; a copied file keeps its name, its lemma names and its proof structure, so a `diff` against BN254
  shows the BLS changes; curve-independent lemmas move to `common/` at G5.
- D-G-03 (2026-12-10) **Every session keeps a decision log** (`D-A-nn`, `D-B-nn`, `D-G-nn`, append-only), separate from
  the Log. The user's words: "we need to include logging of our decisions in order to catch what've done".
- D-G-04 (2026-12-10) **A frozen `Base/` at G0.** BN254's `Math/*.v` files import `Arith.Constants`, `Cert.Zp`,
  `Pairing.Relations`, `Main.SetupChecks` and `Main.Final` (implementation files) only for p, the F_p2 helpers, the
  ψ constants, `FROB_W` and `on_g1`/`on_g2`. With these in `Base/`, B can copy the BN254 math files and change
  only their imports, without waiting for A.
- D-G-05 (2026-12-10) **`Pairing/Relations.v` belongs to A and goes to B once (S1).** A uses it in about ten files
  (bridge, steps, loop, Horner, final), B in two or three (B8). A can write it early, since it is a port of Python.
- D-G-06 (2026-12-10) (superseded by D-G-14) **One git worktree and branch per track; the merge happens on a merge branch, B first.**
  Worktrees share the repository, so a track can read the other's roadmap with `git show` and B can merge A's
  commit at S1, with no push.
- D-G-07 (2026-12-10) **Shared files get marked regions instead of shared lines.** In `_CoqProject` there is a block
  per track, apart. The justfile has `gen-impl` and `gen-math` recipes that `prove` calls, and a section per
  track. The reports are `CheckImpl.v` and `CheckMath.v`, and `Check.v` comes at the join. The READMEs change
  only at G4.
- D-G-08 (2026-12-10) **The target is `main` only.** `groth16-bn254/tools/export.py` writes the BN254 contract's
  export; BLS12-381 has none. fflonk comes later.
- D-G-09 (2026-12-10) **Lemmas that need both tracks go in `Join/`, after the merge** (for example BN254's
  `Math/Fp2.v` pattern, and constants both tracks define), so neither track waits on the other.
- D-G-10 (2026-12-10) **The toolchain: the switch `CP.2025.08.0~9.0~2025.08` holds Rocq 9.1.1 (OCaml 4.14.2),
  Stdlib 9.0.0, MathComp 2.6.0 (HB 1.10.4, rocq-elpi 3.7.0); GNU Make 4.4.** The user rebuilt the switch on this
  machine (the old one was gone). opam chose Stdlib 9.2.0, which moved `FinFun.Injective_map_NoDup` to
  `Lists/Finite.v`, so `common/theories/Math/Prime.v:100` failed; the user chose to downgrade it ("Downgrade to 9.0.0
  (Recommended)", 2026-12-10), one package, 1 min. Rocq 9.1's makefiles use grouped targets (`&:`): macOS's GNU Make
  3.81 stops with "No rule to make target `.Makefile.rocq.d'"; the user installed Homebrew's make, with its
  `gnubin` first on PATH. CLAUDE.md, step 1, says so. The switch keeps its old name, so no command changes.
- D-G-11 (2026-12-10) **`just bls::prove` builds from `_CoqProject.bls`, which is `_CoqProject` without
  groth16-bn254's `.v` files; `../justfile`'s `prove` runs `bn254::prove` before `common::prove`.** On a clean tree
  (a new worktree, or after `just clean`) a makefile over the whole `_CoqProject` stops at BN254's git-ignored
  `Generated/FpMul.v`, which only `bn254::prove` writes ("No rule to make target ... FpMul.v, needed by
  .Makefile.rocq.d"). So `common::prove` failed when run first, and `bls::prove` would have needed BN254's
  generator in every track's worktree. Found on 2026-12-10 after `just clean`.
- D-G-12 (2026-12-10) **`Base/Params.v`'s shape.** Beyond the Interface table: `PSI_X`, `PSI_Y` (BLS's ψ multiplies by
  the inverses of `FROB1_2`, `FROB1_3`, `ref.g2_frobenius`; `psi_x_inv`, `psi_y_inv`), `f2pow` by binary digits
  (for `frob1_2_def`, `frob1_3_def`: about 8 s each with `Qed`; the file takes 17 s), `bits_lsb`/`bits_val` and
  `ate_bits_ok` (|x| has 64 bits, top bit 1), `p_bits`, `r_bits`, `p_mod6`, `p_mod4`. `FROB_W` is one list (only
  t = π(w) is used), and its value is left to B5. p is a plain `Definition` of a Z literal: the `PNI` seal is for
  MathComp's nat conversions, so B makes it in its own files. `kind` is `KD | KA`. `Base/Zp.v` is BN254's `Cert/Zp.v`
  with p from `Base.Params` (it keeps `half3`); it is curve-independent but for p (a candidate for `common/` at
  G5, as a functor over p). No Python tool (`tools/params.py`): the constants were printed once from `ref.py`,
  `poly.py`, `pairing.py`, and each is checked in Rocq.
- D-G-13 (2026-12-10) **This session does G0 and then continues as track A.** The user: "you can cancel it and start
  to workin on bls12-381, I want you to do roadmap-impl part"; asked whether to do G0 first, they chose "G0, then A1
  (Recommended)". Track A runs in the worktree `../simple-groth16-bls-impl` on `feat/rocq-bls-impl`; track B is not
  started.

- D-G-14 (2026-12-10) **One branch: all work is committed on `feat/rocq-proofs-bls`.** The user, after asking why
  their editor's `roadmap-impl.md` (in `simple-groth16/`, on this branch) did not show track A's progress (it was
  on `feat/rocq-bls-impl`, in the other worktree): "You can commit everything on one branch". Track A's commits
  were merged here (`e1c909a`); the track branches and worktrees are not used from now on. What stays: the
  ownership table (each file one writer), the decision logs, the sync point S1 as a commit (B reads
  `Relations.v` in place). What changes: CLAUDE.md, **Which session are you?** and step 4; G1–G2 have nothing to
  merge, so the join starts from a build from clean. Supersedes D-G-06 (one worktree and branch per track).
## Log

- 2026-12-10: Plan written: CLAUDE.md, this file, roadmap-impl.md and roadmap-math.md. `just bls::main` regenerated
  `main` (5 s); pins recorded under **Target**.
- 2026-12-10: Toolchain rebuilt (D-G-10). `just bls::main` again: key and `main` sha256 match the pins (4 s).
- 2026-12-10: G0 done. `Base/Params.v` 17 s (two `f2pow` checks, 8 s each), `Zp.v`, `OnCurve.v` under 1 s. BN254 on
  Rocq 9.1.1 from clean: 12 min 38 s, 211 closed (the old switch's times are in `../groth16-bn254/roadmap.md`).
  Trap: `**Ownership**)` in a comment ends it (`*)`).
- 2026-12-10: S1 published by track A at `c47f2f3` (`Pairing/Relations.v`, its differential test passes). Track B
  merges that commit before B8.
- 2026-12-10: Track A's branch merged into `feat/rocq-proofs-bls` (`e1c909a`, no conflicts); one branch from now on
  (D-G-14). The worktrees `../simple-groth16-bls-impl` and `../simple-groth16-bls-math` are left in place, unused.
