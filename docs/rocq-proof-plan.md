# Rocq proof plan for the pure Simplicity Groth16 verifier

Prove that the closed Simplicity export implements BN254 Groth16 verification for arbitrary public inputs and prover-supplied hints. Start with the multiplier fixture, then reuse the same Rocq checker for other keys and input counts.

**First decision point.** Before estimating the full project, prove one G1 check from the generated program and establish why the Miller schedule rules out unconstrained G2 slopes. These results test the connection to executable code and the most delicate curve argument.

## Target and baseline

Pin both repositories. The companion generator assembles the export and replaces internal witness nodes with projections from the explicit input `(MAIN, HINTS)`. The theorem concerns this closed export. FFLONK, transaction binding, the SimplicityHL wrapper, circuit correctness, and Groth16 cryptographic security are outside scope.

| Repository | Revision | Role |
|---|---|---|
| `simple-groth16` | `3a91959fad4e6f8d0a879cf1f8672bf4880b4575` | Arithmetic, pairing schedule, compressed quotient and tables |
| `simplicityhl-simple-groth16` | `9feb3eeefad42b0c54c14bcbd5971723bd7a2d7d` | Closed export generator, multiplier fixture and pilot proofs |

The companion branch `feat/rocq-proofs` contains three CRT–Montgomery lemmas and a universal theorem for a separate multiplication example. Its whole-verifier tests exercise 11 concrete cases. The review reproduced generation of the 2,760,958-byte export and translation of 10,975 definitions. Rocq was unavailable, so kernel rechecking, fixture evaluation and confirmation of the commitment Merkle root (CMR) remain open.

The regenerated Simplicity **text** has SHA-256 digest `24e4c97812f6ab19cc0188daca64698c5cae6b0f40244bb9c97661c5b02183c3`. Record the CMR separately.

## Final theorem

For every certified key and export, and every well-typed input, successful execution implies that the decoded public inputs and proof satisfy Groth16 verification or that a specified Fiat–Shamir challenge hit a root of a nonzero error polynomial.

Split the result into two theorems.

1. `export_sound` establishes the input ranges and transcript, then derives all checked relations or one of two exceptions. The batching challenge can cancel a false relation. The evaluation challenge can conceal a false polynomial identity.
2. `relations_sound` derives subgroup membership and the standard pairing equation from the relations and validated key facts.

$$
L = IC_0 + \sum_i x_i IC_i, \qquad
e(A,B) = e(\alpha,\beta)\,e(L,\gamma)\,e(C,\delta).
$$

Prove the implication in the acceptance direction. The optimized verifier excludes some mathematically valid cases. Prove deterministic root bounds in Rocq and keep any probability estimate separate, with explicit random-oracle and digest-distribution assumptions.

## Milestones

### M0 Reproduce the baseline and define the specification

Use clean worktrees at both pins. Pin Rocq and its dependencies. Regenerate the export and reject stale artifacts or revision mismatches. Define key validity, input decoding, the sign convention for A, and an independent BN254 verification predicate. Compare the predicate with arkworks.

**Done when** the kernel rechecks `reduce_exact`, `reduce_bound`, `reduce_mod_p` and `fp_mul_correct`, all 11 verifier cases agree, and the build records the key digest, export type and independently computed CMR.

### M1 Prove a G1 check from the generated export

Connect the pilot evaluator to typed Simplicity semantics for the emitted combinators and specified jets. Preserve sharing in the program graph. Prove how successful composition, branches and projections expose the checked coordinates. Derive word ranges, Montgomery decoding and intermediate bounds from the actual checks.

**Done when** Rocq proves for every typed input that success of the relevant export checks implies $y^2=x^3+3$ in $F_p$ for the decoded G1 point. Reuse the result for A and C.

### M2 Prove the curve laws and subgroup test

Start the schedule argument alongside M1. Establish field primality, twist arithmetic over $F_{p^2}$, group orders, Frobenius action and the eigenvalues used by the schedule. Prove doubling and addition from the slope relations, including zero denominators, coincident points and infinity. Derive G1 membership from the curve order.

**Done when** the schedule excludes unconstrained additions on eligible twist points and the terminal Frobenius relation implies $B\in G_2$. No intermediate step may assume that B already belongs to G2. If a required premise cannot be derived, isolate it and review the emitted checks before continuing.

### M3 Prove the pairing reduction and key tables

Connect the polynomial representation to $F_{p^{12}}$. Prove the Miller-loop invariant, torus compression, residue-witness implication and required pairing bilinearity. Validate fixed lines and every table entry against the key, including digit offsets and subsequent squarings.

**Done when** `relations_sound` holds without unproved curve or pairing hypotheses. In particular, the table product must represent $e(L,\gamma)$ even though the program never constructs L.

### M4 Prove batching and transcript correctness

Prove the even and odd relation combination and the identity $S(z)=zQ'(z^2)M(z)$, where $M$ defines the extension field. Specify transcript byte order, SHA-256 inputs and digest-to-field conversion. Prove that each error polynomial is fixed before its corresponding challenge is derived.

**Done when** `export_sound` identifies both exceptions and derives degree bounds from the schedule and quotient length. Recover bounds of 179 and 171 respectively for the pinned one-input fixture.

### M5 Certify complete exports

Build a Rocq checker over the key, typed program graph and an untrusted certificate. Prove that checker success establishes the final theorem for that graph. Independently connect the graph to the compiled export, checking types, jet identities, input projections and CMR. CMR equality alone cannot validate input decoding.

**Done when** the same checker certifies the multiplier, a second key and a multi-input export without new key-specific proofs. Both Python generators and their range annotations remain outside the trusted base.

## Validation and trust boundaries

- Add `make prove` for reusable lemmas and `make prove-verifier` for full certification. Recheck compiled proofs and audit theorem statements and `Print Assumptions` in CI. Reject admitted obligations and unexpected axioms.
- Test checker rejection of altered program tables, projections, transcript order and commitments. Separately test verifier behavior on invalid points, corrupted hints and quotient coefficients, and scalar boundaries.
- State the remaining assumptions about jet semantics and artifact identification. Native jet implementations, consensus execution and resource limits remain outside the denotational theorem.

## References

- [Pinned verifier design](https://github.com/BlockstreamResearch/simple-groth16/blob/3a91959fad4e6f8d0a879cf1f8672bf4880b4575/docs/groth16.md)
- [Typed Simplicity core](https://github.com/BlockstreamResearch/simplicity/blob/master/Coq/Simplicity/Core.v)
- [Novakovic and Eagen, On Proving Pairings](https://eprint.iacr.org/2024/640)
