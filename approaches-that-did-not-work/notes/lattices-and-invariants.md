# Integral lattice classes, and invariants designed to defeat all pseudo-models

> One of the approaches that did not work; see the [README](../README.md) of this folder. The pseudo-models PM1–PM10 it refers to are defined [there](../README.md#pseudo-models). Programs: [`../code/lattice-classes/`](../code/lattice-classes/) (§1–§3) and [`../code/invariants/`](../code/invariants/) (§4–§6). English summary of two working logs (2026-12-26). Labels: [lit] read in a primary source, [rec] earlier records, [comp] computed, [hand] hand argument (not independently re-checked), [mem] from memory only.

**Status.** Not peer reviewed, not formalised. Derivations and programs were made by AI (Claude, Anthropic). No obstruction was found. The pseudo-model PM5 (Type II integral solutions) was added to the list as a result of §1.

## 1. The existence problem as a lattice class problem

**This viewpoint is in the literature (1952–1978).** [lit] Johnsen, Pacific J. Math. 17 (1966) 97–120, pp. 97–98: Ryser showed that a normal integral solution of A Aᵀ = nI + J, or any integral solution for odd n, becomes an incidence matrix after multiplying columns by −1 ("type I"); for even n there are other solutions ("type II"): Ryser for n = 2 and n ≡ 0 (mod 4) with a Hadamard matrix of order n, Hall–Ryser for n = 10; Johnsen himself constructs n = 26, 50 and 10, 18 from skew-Hadamard designs, and states that there is no integral solution for n ≡ 6 (mod 8). [lit] Goldhaber, Canad. J. Math. 12 (1960), p. 126: if I represents B rationally then normal p-adic integral solutions exist for all p; the introduction states the genus/class view explicitly and that no further design is excluded. Verheiden, JCT A 25 (1978) 267–276 (abstract only; body not obtained): the last 7 rows of a partial incidence matrix can always be completed. Ryser 1952 and Hall–Ryser 1954 were **not read** (only through Johnsen).

Formulation [hand]. N = n² + n + 1, L_n = lattice with Gram matrix nI + J and basis r_i, D = L_n^#/L_n, w = (1/(n+1)) Σ r_i.

* |D| = n^{N−1}(n + 1)²; the (n+1)-part is cyclic Z/(n+1)² and its only self-dual subgroup is ⟨w⟩, so w lies in every unimodular overlattice M; w·w = N, w·r_i = n + 1.
* Integral solutions ⇔ unimodular overlattices M ≅ Z^N ⇔ Lagrangians G of D with M_G ≅ Z^N.
* **Normal ⇔ w is a characteristic vector of M.** On D this is the quadratic form q_w(g) = g·g − g·w (mod 2); type I ⇔ G is also q_w-isotropic. For odd n, w is automatically characteristic (Ryser's theorem in lattice form).
* n ≡ 2 (mod 4): b-Lagrangians ∏_{i=1}^{m}(2^i + 1), q_w-Lagrangians ∏_{i=0}^{m−1}(2^i + 1), m = (N−1)/2 (Arf invariant 0 ⇔ n ≡ 2 mod 8). In code language type I = doubly even, type II = singly even.
* p ∥ n, p odd: a Lagrangian exists ⇔ (−1)^m is a square mod p — this is Bruck–Ryser.
* Code language: Z^N ⇔ the code K ⊂ (Z/n)^N contains N 0/1 words of weight n + 1 = the lines of the dual plane. The formulation returns to the original problem. **Plane ⇔ a q_w-Lagrangian G with 2N vectors of norm 1 in M_G**, and "M_G ≅ Z^N" is one linear condition on the S_N-orbit type distribution of G.

## 2. Tools for distinguishing classes, and why they stop [hand, comp]

| tool | what it becomes | verdict |
|---|---|---|
| theta series of degree 1 (also Jacobi theta with w) | linear functionals of the type distribution; the same as MacWilliams/Gleason for complete weight enumerators over Z/n | θ_M = θ₃^N is always a formal solution; type-wise there are about 10¹² unknowns for n = 10 |
| shadows, Elkies' characterisation of Z^N | equivalent to θ_M = θ₃^N | same |
| Siegel mass formula, Siegel–Weil | mean over the genus determined by local densities | the mean representation number is 10^−508 for n = 10 and 10^−7.3 for n = 7, where 10^69.9 type-I embeddings into Z^57 exist: averages say nothing (PM3) |
| Kneser neighbours | switching of codes | a search, not an invariant |
| Hecke operators, Siegel theta of degree ≥ 2 | joint distribution of two words | rank 111, mass 10^1829: no handle (same as genus-2 enumerators, < 2 %) |
| theta with spherical coefficients | needs coordinates of Z^N | circular |
| partial completion (k columns + arbitrary unimodular M′) | pairwise 1-intersecting (n+1)-sets always pass the local conditions; N − k ≤ 7 completes (Verheiden) | automatic |

Order 6 vs 10 [comp]: for n = 6 the genus is empty (no Lagrangian at 3, and q_w has Arf invariant 1). For n = 10 there are 10^1486 type-I and 10^1502 overlattices in all; Z^111 occurs among the latter (Hall–Ryser) but not as "Z^111 with w characteristic". So order 10 is the simultaneous condition "class = Z^N" and "2-adic quadratic condition q_w"; each separately has solutions, and no invariant measuring both is known except the 0/1 search.

Numbers (table.out; log₁₀): mass of the genus 1829.4 for n = 10; share of Z^N in the mass −2043.1; for n = 5, 7, Z^N contains L_n 10^11 and 10^94 times more often than its share of the mass predicts, so representations concentrate on special classes. n = 2: of 1395 four-dimensional subspaces containing 1, 135 are b-Lagrangian and 30 of type I (= 7!/168, the Hamming code); n = 3: 6000 random Lagrangians distribute over the three classes Z^13, E₈ ⊕ Z⁵, D₁₂⁺ ⊕ Z like the mass.

## 3. Pseudo-model PM5 (Type II integral solutions)

Exists for n = 2, 4, 8, 10, 12, 18, 20, 26, 50 [lit, via Johnsen]. A simple form for n = 12, 20 [hand]: from a Hadamard matrix H of order n with first column 1, rows (1 | 0, …, h, …, 0) (h a row of H in one of n + 1 blocks) and the row (0 | e₁, …, e₁): norm n + 1, inner products 1. Everything that uses only the row lattice, integrality and positivity of rows passes it; to remove it one needs the 2-adic quadratic form q_w (doubly even, the 0/1 property of columns).

## 4. Requirements for an invariant that removes all pseudo-models [hand]

| pseudo-model | has | lacks | to remove it one needs |
|---|---|---|---|
| PM1 rational | the rational form, everything functorial, all local lattices (genus) | integrality, positions | integrality used through classes or positions |
| PM2 twin (p ∤ n) | everything of a real plane of order q | arithmetic of the prime divisors of n, size of n | information at p ∣ n, or an inequality |
| PM2′ twin on the side p ∣ n: PG(2, p^a) for p^a ∥ n | local structure of the p-adic code | coupling with another prime | quantities across two or more primes |
| PM3 local random | counts of small configurations | global consistency | global quantities |
| PM4 m = 1 | — | — | uses m > 1 essentially, or is empty for prime orders |
| PM5 Type II | row lattice, integrality, row positivity | normality of columns, doubly even | column sums / normality / Type II |
| PM7 quantum (*[edited]* pairs of entangled quantum Latin squares; exist for order 6, Rather et al. 2022, but orthogonal quantum Latin squares without entanglement do not: Ball–Simoens, arXiv:2603.02334, introduction read) | — | commutativity of entries | arguments using commutativity |

**Principle I (interpolation).** A theorem of the form "if a plane of order n exists then f(n) ≡ 0 (mod M)" or "g(n) ≥ 0" (f, g polynomial or rational in n) must hold at all prime powers. Prime powers modulo p^k take all units, 0, and p, p², …; to separate p^a ∥ n, n ≠ p^a, one needs modulo p^{a+1} or more. Modulo 8 the residue class of 6 contains no prime power; modulo 16 those of 6, 10, 12, 14; modulo 9 that of 6 (6, 15, 24, …). So "an argument for n ≡ 2 (mod 4)" that is a polynomial congruence includes n = 2.
**Principle II (Hilbert symbols).** A condition (c(n), n)_p = 1 valid at all primes n = q needs c(q) to be a square mod q; c = −1 allows only the Bruck–Ryser shape. c = 2 in the form "(2, n)_p = 1 for n ≡ 2 mod 8" would be compatible with prime powers and remove 10, 26, 58; but every condition coming from a quadratic form passes PM1 and PM5 (n = 10 has a Type II solution), so **such a law cannot come from the row lattice**.
**Principle III (weak positivity).** Quantities that use positions only through orientations (up to even permutations) are either automatic by a local theorem or free.

## 5. The two candidates that were computed [hand + comp]

*Frame.* g = [[A, 1], [1ᵀ, n+1]] is an integral similitude of multiplier n of the Lorentz lattice Z^{N,1}; a plane ⇔ g e_∞ = gᵀ e_∞ = j (Type II needs only gᵀ e_∞ = j). After the linear invariants (Smith form, Bruck–Ryser) comes a spinor class S(g) ∈ Q*/Q*⁴ (n ≡ 0, 3 mod 4), with local parts: (a) p^even ∥ n: parity of multiplicities of invariant factors; (b) p^odd ∥ n: the family of the self-dual code C_p (two families = two orientations of the point set); (c) the 2-adic part for odd n.

*β (candidate 8, odd n) — automatic.* **For a plane of odd order and every ordering of points and lines: sign det A = (−1)^{rank₂((A + I) restricted to even-weight vectors)}.** Checked on PG(2, q) for q = 3, 5, 7, 9, 11, 13, 25, 27, 49, Hughes(9), 30 Hall(9) and 6 Hall(25) labellings, random reorderings and duals: 0 failures (`beta.py`, `beta2.py`). Proof: A preserves 1^⊥ ∩ Z^N = A_{N−1} (row and column sums n + 1, normality used); A_{N−1} ⊗ Z₂ is even unimodular for odd N; an isometry of an even unimodular Z₂-lattice has det = (−1)^{Dickson}. It is a local 2-adic theorem; the rational pseudo-model's 2-adic integral solutions satisfy it. Whether it is published was not checked.
*Note: the non-Desarguesian incidence matrices used by `beta.py` are not included in this repository; the script expects them in `planes/`.*

*ε_{p,p′} (candidate 10) — an invariant, but free.* When two primes p, p′ divide n exactly once, the ratio of the orientations that C_p and C_p′ put on the point set is a well-defined bit (it flips with odd permutations on both sides simultaneously). Empty for prime powers, uses only p ∣ n, global, undefined for Type II solutions — formally it meets the specification. **But on symmetric 2-(23, 11, 5) designs (n = 6) it takes both values** (`eps6.py`: ε = 0 for the Paley design and one doubled construction, 4 labellings each; ε = 1 for three other constructions, 12 labellings). So positivity does not fix it; without a second evaluation it constrains nothing. For n = 15 (2-(59, 29, 14), 7 designs) one value, but only 2–3 independent Hadamard classes.

## 6. The 30 candidates

The 30 candidates and their verdicts are rows S1–S30 of the [README](../README.md) of this folder. Summary: they fall into "functors of A (PM1, PM2 pass)", "uses only orientations (automatic or free)", and "restatement". To remove all five pseudo-models one would need to use the 0/1 property of columns **as a count** globally, and the only tool of that form is the weight distribution — the same place the record had already reached.

Literature read for this part: Francetić–Herke–Wanless, *Parity of sets of mutually orthogonal Latin squares*, arXiv:1703.04764 (full text).

## 7. Where to restart

* A relation between ε (orientation from codes) and the parity of Francetić–Herke–Wanless (orientation on lines) for n ≡ 2 (mod 4) through the pencil decomposition; the only real test case is the Fano plane (< 0.5 %).
* Whether planes with entries in Z[ω] (complex roots of unity) exist for n = 6 or 10 (would add a pseudo-model; 10 % to exist, 0 % towards non-existence).
* Counting Type II solutions of order 10 against the 2^{−54} share of q_w-isotropic Lagrangians (an expected-number estimate, not a proof).
