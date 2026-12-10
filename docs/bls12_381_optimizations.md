# BLS12-381: where the cost goes and how to cut it

The BLS12-381 Groth16 verifier (`groth/bls12_381/`) costs 142.9 M mWU for one public input before padding, 3.0 times the BN254 verifier (47.7 M). Its first version cost 209.4 M. This document records what brought it down, what could still be done, and what was considered and rejected.

## Result so far

| | first version | now |
|---|---:|---:|
| cost before padding | 209,391,157 mWU | 142,876,391 mWU |
| padding | 250 blocks (128 kB) | 61 blocks (31.2 kB) |
| cost with padding | 217,312,757 mWU | 144,807,847 mWU |
| the input's weight | about 217.6 kWU | about 144.9 kWU |
| one multiplication | 118,024 mWU | 96,561 mWU |
| one sum of two elements | 18,305 mWU | 5,030 mWU |
| one difference | 25,414 mWU | 11,193 mWU |

Each change, in the order it was made:

| change | cost after it |
|---|---:|
| the first version | 209.4 M |
| fold the low word, and add small words directly (items 1 and 2) | 172.7 M |
| one reduction less per step: λ x − y joins the products that use it (item 9) | 166.0 M |
| column 2 copied once in the reduction (item 5), no fold where it is not needed (item 10) | 158.0 M |
| a subtracted term becomes a product with a negated operand (item 11) | 157.1 M |
| one value per step instead of the torus fraction N / D (item 14) | 144.7 M |
| a one-word combiner (item 8) | 142.9 M |

All of it is checked by `tests/test_bls_fp.py` (every operation against the numeric model, cost equal to the prediction) and `tests/test_bls_groth16.py` (the whole verifier in the harness, with its rejections and the padded run).

## Where the cost went

The numbers of this section are those of the first version; they are what the choices below were made from.

The verifier does far fewer field operations than the BN254 one, but each costs several times as much, because an element of the 381-bit field takes two 256-bit words (`groth/bls12_381/fp.py`).

One run of the verifier, counted in the numeric model:

| operation | count | cost each | total |
|---|---:|---:|---:|
| reductions (one per sum of products) | 1,104 | about 80–90 k mWU | about 95 M |
| terms (one product of two elements) | 1,929 | about 40 k mWU | about 77 M |
| sums without a product (`lin`) | 539 | about 18 k mWU | about 10 M |
| the rest: hashes, state passing, range checks, witness | | | about 27 M |

Two facts about the cost model decide which optimizations are worth anything:

- **A jet operation costs about 2.6 k mWU, whatever it is.** The jet itself is 500–800 mWU; the rest is building its 512-bit argument and the frame that holds it. So an addition costs as much as a multiplication, and the count of jet operations is what matters. Karatsuba-style tricks, which trade a product for several additions, lose.
- **The loop is 93% of the cost**, and its 68 steps are alike: about 16 reductions and 28 terms each.

## Field arithmetic

These change `fp.py` and apply to every operation.

### 1. Fold the top bits of the low word (drop the fourth column): done

**Saved, with item 2: 36.7 M mWU (17.5%).** The largest single item.

A product of two low words X0 Y0 can be as large as ρ², just above the range ρ n that the two jet families hold exactly. The first version cut the second operand's low word into two 128-bit halves and kept column 0 as two sums (c0 and h). That cost one extra word product per term (two jet multiplications and two additions) and 11 of the reduction's 34 operations.

Now every low word stays below about 2^253. After a reduction, take the top four bits t of Z0 and replace t 2^252 by a precomputed pair (A_t, B_t) with A_t + B_t ρ ≡ t 2^252 (mod q): the low word becomes (Z0 mod 2^252) + A_t and the high word Z1 + B_t. The pairs are short vectors of a two-dimensional lattice of determinant q; the generator finds all 15 with A_t < 2^250 and B_t < 2^131 (`Field._fold_table`). The fold is a 16-way selection and two additions, 12.8 k mWU per reduction.

Then X0 Y0 < 2^506 for any two folded values, sums of dozens of terms fit, and the h column goes away: 8 jet multiplications per term instead of 10, and 23 operations per reduction instead of 34.

How it is built:

- A zero check takes the reduction's output without the fold (`dot(..., fold=False)`); the generator refuses a folded value there.
- High words grow to about 2^132, so the column c2 needs both lanes (see item 6).
- Witness elements and constants have full 256-bit low words. The generator cuts the low word of as few terms as the bounds need, the largest products first. A full word times a folded one fits without a cut; only the on-curve checks of the setup, which multiply witness words, still use it.
- The pairing check states its bounds word by word (`pairing.folded`), no longer as multiples of q.

### 2. Cheap sums once low words are small: done

A sum of two elements cost 18.3 k mWU, because the low words can wrap modulo ρ and the carry has to be recovered through the second lane (about 8 operations). With low words below 2^252, the sum of a few of them cannot wrap: a sum is one addition per word, 2 operations. A difference adds a constant K = j q whose two words each exceed the bounds of the subtracted value's; the generator takes the first j whose low word is below twice that bound (`Fp._offset`).

The generator tracks a bound for each word and falls back to the full sum when a low word could reach ρ.

### 3. Small integer coefficients on a term: dropped

The step computes 2 λ y and 3 x² with a sum as an operand, which item 2 made cheap (5 k mWU). What is left are the products with the constants −1 and −2 that subtract a state value. They cannot become values added after the reduction: the reduction does not act on those, so the bound of the state would grow at every step and never close over the loop.

### 4. Squares: open

**Saving: under 1%.** `fe_square` and `scalar_square` are cheaper than the multiplications and take a 256-bit argument, and X0 X1 is needed once, not twice. Only three squares per step, so the gain is small. Worth doing only because it is simple.

### 5. Fewer copies in the reduction: done

**Saved: 3.3 k mWU per reduction, about 3.5 M mWU.**

The reduction ran in five nested environments, and each stage copied the columns it had not used yet. The first two columns are now reduced in an environment of their own, and column 2 and the value added at the end are copied once, next to the result. The number of jet operations is unchanged (23); what is left of the plumbing is the argument of each jet.

### 6. One lane for column c2 (does not combine with item 1)

With high words below 2^127, X1 Y1 is below n, and the second lane's word equals the first: one jet multiplication less per term (about 5%). Item 1 raises the high words to 2^132, which rules this out. Item 1 saved three times as much.

### 7. Half reductions: open, not recommended

A reduction that divides by ρ once instead of twice is 10 operations shorter, and its output (about 2^506) can still be one operand of a product with a reduced value. N² then N² · L in the step fits this shape. It would cut about 3% but needs the generator to track which power of ρ each value carries, across sums as well. The risk of a wrong factor is high for the gain.

## The pairing check

### 8. A one-word random combiner: done

**Saved: 1.8 M mWU.**

Each step multiplies a running sum by the combiner of the relations. It is now r2, the low 128 bits of the challenge's word taken as an element (X1 = 0), so the term is 2 word products instead of 4. The two sums are joined by the full challenge r: S = S_c + r S_s. Every relation keeps a monomial of its own in (r, r2); for a fixed r2 the 128 high bits of r are still uniform, so a false relation survives with probability about (number of relations) / 2^128 per hash query.

### 9. One reduction less per step: done

**Saved: 6.7 M mWU (4%).**

The step computed m = λ x − y, then λ · (−x_P z²) + m and −λ x' + m: three reductions. The two uses are now λ (x − x_P z²) − y and λ (x − x') − y, each one reduction with a cheap sum as an operand.

### 10. No fold where it is not needed: done

**Saved: about 4.5 M mWU.**

A full low word times a folded one fits. So a value whose every later product is with a folded value keeps the output of its reduction: N² and D² (multiplied by the line values), the two running sums of the relations (multiplied by r²), and N and D at a committing step. That is 4 to 6 folds less per step.

### 11. Negated operands instead of subtracted terms: done

**Saved: 0.9 M mWU.**

A subtracted term negates three columns in both lanes and adds a constant to each, 18.5 k mWU. Negating one operand first is a cheap difference, 6.8 k: −3 x² is x times −(x + x + x), and −D (a + z) is D times −(a + z).

### 12. The public input's windows: open

The public input costs about 11.8 M mWU (8%) after item 14: 382 k mWU for each of its 31 windows, a table constant evaluated at z (258 k) and one product. Measured: a 184-bit signal (`--signal-bits 184`, 22 windows) costs 3.4 M less. Wider windows would mean fewer of them, but the tables grow as 2^w. Measured: 10-bit windows save 2.2 M and make the program text 23 MB instead of 8; the test harness did not finish parsing it in 45 minutes, so they are not taken. A window's factor cannot take fewer than its six coefficients: E(a - w) is all that matters, and a - w is the cheapest element with that E.

### 14. One value per step: done

**Saved: 12.5 M mWU (8%) on Groth16, 11.2 M on fflonk's pairing check.**

The check is on u = E(D) in the torus. The BN254 check carries u as a fraction N / D with N(w) = D(-w), so that a committed value is the six coefficients of a in u = (a + w) / (a - w); the steps compute both N and D, and every line at z and at -z. On BN254 the spend is bound by its bytes, and the six words saved per commitment paid for it. Here it is bound by its cost.

The steps now carry D alone: D' = D² l_B l_C, times a_c + w at an addition and a - w for a window factor, whose E are c'^-1 and the factor. A committed value is D itself, twelve coefficients, and its relation is D' - f. Only the end needs conj(D): the last step is committed, and evaluates its value's even and odd parts at z apart, so that conj(D)(z) is their difference. The end asks that P = D (π(a_c) + t)(a_τ + w) be in F_p6, conj(P) - P = 0: that is E(P) = 1, the old last relation. P cannot be 0 (each line has the constant term y_P w³, and a ± w is not 0 for a in F_p6), and E(P) = 1 then gives the residue relation as before.

A step without a commitment computes 9 reductions instead of 12 (1.58 M → 1.25 M mWU). A committed step saves less, since its value is now a dot product of 11 terms. The relations lose their parity, so Q has all its coefficients (152 instead of 80): the end costs 3.7 M more. The witness grows by 17 kB, which the padding it replaces pays for. The degree cap was scanned again: the cost is flat between 160 and 330.

### 15. The fflonk MSM: done in part

The fflonk verifier is now at about 324 kWU, 19% under the standard limit (it was at 385 kWU after item 14). See "−e G₁ as a factor of GT", "One function for a step of the MSM" and "The sign of a table entry inside the step" under fflonk.

### 13. What is already specific to BLS12-381

Listed so that nobody looks for them again:

- The loop is 63 doublings and 5 additions (the parameter x has 64 bits and weight 6), against 88 steps on BN254, and it has no Frobenius additions at the end.
- The G2 membership of B costs almost nothing: the loop already computes [|x|] B, and the check is that it equals −ψ(B).
- A and C need no subgroup check: the pairing of a point of E(F_p) depends only on its part of order r.
- The residue witness satisfies f = c'^(p + |x|) with no root of unity to correct for.
- The degree cap of the commitments (171) was scanned: the cost is flat between 160 and 330.
- The facts above, and the kernel of ψ - [x] on E'(F_p2) prime by prime of h2 (13² and 23² included), are checked by `tests/test_bls_pairing.py`.

## fflonk

The fflonk verifier (`groth/bls12_381/fflonk.py`, SHA-256 transcript) costs 316.7 M mWU on the toy circuit with three public inputs, 3.0 times the BN254 one (104.0 M). With the about 230 blocks of padding its budget needs it costs about 324.0 M mWU and the input weighs about 324 kWU, 19% under the 400 kWU standard limit. (It took 420 blocks and weighed about 396 kWU before item 14, and 360 blocks, 385 kWU, after it.) Its first version cost 404.8 M and did not fit (about 420 kWU).

| part | first version | now | on BN254 |
|---|---:|---:|---:|
| MSM (four proof points with GLV; first version also the generator with fixed tables) | 254.3 M | 208.0 M | 73.4 M |
| pairing check | 142.3 M | 100.4 M | 23.8 M |
| opening in F_r | 7.3 M | 7.3 M | 6.0 M |
| ranges, transcript, binding | 0.9 M | 0.9 M | 0.9 M |
| **before padding** | **404.8 M** | **316.7 M** | **104.0 M** |

All of it is checked by `tests/test_bls_fflonk.py`: a snarkjs proof accepted at the predicted cost, the padded run within its budget, and 18 changed witnesses rejected.

### The pairing check with both points of G2 fixed: done

**Saved: 42.6 M mWU.** fflonk pairs its two points of G1 with [1]₂ and the key's [x]₂. The first version used the Groth16 check as it was, with B = [1]₂ given in the witness and compared with the constant. Now `PairingCheck` takes `fixed_b`: B's line at each step is a constant like δ's, made the same way from x_P z² and x_P z² ζ. What goes away:

- the slope's relation, the slope at ζ and the next point's x and y: four reductions of each step. A step that commits nothing costs 0.98 M mWU instead of 1.58 M, one that commits 1.53 M instead of 2.08 M;
- every even relation, hence the even sum, its two closing values and the two relations of the G2 check;
- B and the slopes in the witness (9 kB), and the leaf of a step that commits nothing.

The schedule of committed steps is the Groth16 one. The degrees are lower with B fixed, but a step still fits two uncommitted doublings after a commit and not three, so it does not change below a degree cap of about 200.

### One hint for two table entries: done

**Saved: 2.3 M mWU.** An addition of the MSM takes one hint, the inverse d of x_Q − x_T: the program checks d (x_Q − x_T) = 1 and computes the slope, four reductions. (A doubling takes the slope and is three.) The two table entries E + Q and E − Q have the same d, so one function makes both from one hint. Without it two witness nodes held the same value, which the encoding of a program does not allow.

### −e G₁ as a factor of GT: done

**Saved: 6.8 M mWU.** A1 − C0 = T + v G₁ with v = −e. The fixed-base product v G₁ cost 21 M in G1 (32 additions from constant tables). Now e(−(A1 − C0), [1]₂) = e(−T', [1]₂) e(var_offset, [1]₂) e(−G₁, [1]₂)^v for the MSM's output T' = T + var_offset: the middle pairing joins C0's in the check's constant, and v is the check's public input, whose 31 windows select factors of GT from constant tables exactly as the Groth16 verifier's public inputs do. The MSM loses 18.7 M (the fixed base and the addition that joined it), the pairing check gains 11.9 M.

### One function for a step of the MSM, 2T + Q₁ + Q₂: done

**Saved: 20.0 M mWU.** A step was a doubling (3 reductions with its slope) and two additions (4 each). Now it is one function (`G1.step`) with four hints, d₁, λ₂, d and λ:

- U = T + Q₁ from d₁ as before, but only x_U: d₁ (x_Q1 − x_T) = 1, λ₁ = d₁ (y_Q1 − y_T), x_U;
- V = U + T = 2T + Q₁ from the slope λ₂ given in the witness: (λ₂ + λ₁)(x_U − x_T) + 2 y_T = 0. That fixes λ₂ unless x_U = x_T, which would ask y_T = 0, and no point of E(F_p) has it (its order is odd), so it needs no inverse;
- W = V + Q₂ from d and λ: d (x_Q2 − x_V) = 1 and λ (x_Q2 − x_V) = y_Q2 − y_V, where y_V = λ₂ (x_T − x_V) − y_T is never reduced: the check takes its two products as terms. Only y_W is reduced.

9 reductions instead of 11, one call instead of three: 1.43 M mWU against 1.54 M (−14.7 M). The steps also no longer pass the tables from one to the next: each step's T is an argument of the next call, in the one environment of the tables and the column words, which saved 41 k mWU of copying per step (−5.3 M). The d hints stay where Q may equal T: a prover who knows the discrete logarithms of its points relative to the start point can make that happen in the first steps, and the slope alone would then be free.

### The sign of a table entry inside the step, and one running product: done

**Saved: 4.9 M mWU** (321.5 M → 316.7 M, measured in the harness). Two changes to `G1.step`:

- **The sign.** A step selected each group's entry and then gave it its sign with `SIGN`, a case that negates y. Now the step function is a case on the two sign bits, with a copy of its code for each of the four combinations: −E only changes which side of a difference y_E is on, which costs nothing. The first step's additions do the same (`G1.sadd`). A pruned program keeps only the copies its witness uses, so the copies cost no weight, and since all four cost the same the cost does not depend on the witness.
- **The running product.** The second addition of a step took a hint d with d (x_Q − x_V) = 1, a reduction and a zero test, only to exclude x_Q = x_V. Now the step multiplies x_Q − x_V into a running product A, carried with T, and the MSM checks once at the end that A has an inverse z given in the witness (`G1.acc_check`). One product without the zero test per step, one hint less.

### What is left

The MSM is about 66% of the cost: 127 steps of about 1.48 M mWU (1.41 M in the function, the rest selecting the two table entries), the 14 pairs of table entries (13.4 M) and the first step.

- **A longer schedule: none.** With the commits every fourth step Q grows by about as much as the commits save.
- **Wider windows for v: about 1 M (9 bits) or 2.2 M (10 bits), not taken.** Measured at 10 bits: the program text grows from 8 to 24 MB, and the test harness did not finish parsing it in 45 minutes (minutes at 8 bits). The same holds for the Groth16 verifier (item 12).
- Fewer additions per step need larger tables, which cost more than they save (one group of 8 columns: 127 pairs of entries against 128 additions saved).
- **Eagen's divisor method (ECIP, eprint 2022/596): rejected.** Checked with one function per row of base −3 digits, as the sound protocols do, it costs about 4.7 M mWU per row and needs 81 rows for 128-bit columns: more than the MSM today. It wins in R1CS because a product with a public challenge value is free there; here every product costs the same. The cheaper form, a single sum of the rows' logarithmic derivatives supplied by the prover, does not bind the result and must not be used.

The opening costs little more than on BN254 although r has 255 bits: a reduction modulo r takes one product of two values where BN254's takes a dozen, so longer sums are reduced in parts (`fr.py`).

## Considered and rejected

- **Karatsuba for column c1.** Saves one product and adds three additions, which cost the same.
- **Limbs in a binary radix** (for example four limbs of 96 bits, with exact products and no second lane). 16 products and four Montgomery steps: about 66 jet operations per multiplication against 45 today.
- **A radix of n instead of ρ.** One product X0 Y0 would fit, but a sum of two would not.
- **A small evaluation point z.** A 128-bit z makes z and z² one-word operands, but the witness polynomials are in Montgomery form and the cheap terms need a reduction of their own; the total comes out higher.
- **Lifting everything to the native field.** Write each relation as an identity of integer polynomials in the limbs, with the quotient by q and the carries in the witness, and check it at a random point modulo ρ. A native product is one jet, but the quotients and carries come to roughly 60,000 limbs, each hashed, range-checked and multiplied once: about 240 M mWU, more than the whole verifier today.
- **Cheaper padding.** Padding costs 62 mWU per byte and earns 1,000; it is 7% of the total and falls with the cost it pays for.

## What is left

Item 4 is open and small, under 1%; item 12 was measured and not taken. The step functions are now 83 to 87% field arithmetic; the rest is passing the state and hashing the leaves. A further large gain would need fewer jet operations per multiplication (41 today: 8 products, 2 sums, 23 in the reduction, the fold), and no way to that is known.
