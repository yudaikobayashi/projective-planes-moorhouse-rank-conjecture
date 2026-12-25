# 5. Lemma X for all orders 4p, and for pm with p large

Setting as in [`lemma_x.md`](lemma_x.md): n = pm, p an odd prime, **p ∤ m**, m ≥ 2, and a 4-net of order n that is not of coherent type. So, by Proposition 3.2, the structure (*) holds: there is a relation w* = (ψ_1, …, ψ_4) with multiplicities g_i : F_p → Z_{≥0}, Σ_c g_i(c) = m, g_i not concentrated at one point. In this note we show that (*) is impossible in two situations:

- **for m = 4 and every odd prime p** (Theorem 5.4). Together with Lemma 2.3 this gives Theorem A for all orders 4p;
- **for every m ≥ 2 and p > 7^{m−1}** (or p > 6^{m−1} when m ≤ 6) (Theorem 5.3). This gives Theorem B.

Write ĝ(z) = Σ_c g(c) z^c and ζ = e^{2πi/p}.

## 5.1 A probabilistic reading of (*)

Take the uniform distribution on the n² points and regard ψ_i(P) := ψ_i(L_i P) as random variables. For i ≠ j, P ↦ (L_i P, L_j P) is a bijection onto X_i × X_j, so:

- ψ_i and ψ_j are independent for i ≠ j (pairwise; we never need joint independence of three);
- P(ψ_i = c) = p g_i(c)/n = g_i(c)/m;
- ψ_1 + ψ_2 + ψ_3 + ψ_4 = 0 at every point.

For t ∈ F_p^* put γ_i = E ζ^{tψ_i} = ĝ_i(ζ^t)/m.

**Lemma 5.1.** For every t ≠ 0:
(a) γ_1γ_2 = conj(γ_3γ_4), γ_1γ_3 = conj(γ_2γ_4), γ_1γ_4 = conj(γ_2γ_3);
(b) γ_i ≠ 0 for all i;
(c) hence |γ_1| = |γ_2| = |γ_3| = |γ_4|.
Consequently the g_i are **homometric**: they have the same autocorrelation A(d) = Σ_c g(c) g(c + d).

*Proof.* (a) Compute E ζ^{t(ψ_1+ψ_2)} = γ_1γ_2 (independence) and also = E ζ^{−t(ψ_3+ψ_4)} = conj(γ_3γ_4); likewise for the other splittings. (b) ĝ_i(x) = Σ_{c=0}^{p−1} g_i(c) x^c has integer coefficients and degree < p. If it vanishes at the primitive p-th root of unity ζ^t, it is a multiple of the cyclotomic polynomial 1 + x + … + x^{p−1}, so g_i is constant on F_p and p | m, which is excluded. (c) follows from (a) and (b) as in Lemma 3.1. For the last claim: |ĝ(ζ^t)|² = Σ_d A(d) ζ^{td}. For two of the g_i, the difference D of their autocorrelations has Σ_d D(d) ζ^{td} = 0 for t ≠ 0 by (c), and Σ_d D(d) = m² − m² = 0. So all Fourier coefficients of D vanish, and D = 0. ∎

## 5.2 Lemma B and Theorem G'

**Lemma 5.2 (Lemma B).** If (*) holds, then |ĝ_i(ζ^t)|² ≤ m²/3 for every i and every t ≠ 0.

*Proof.* Let ρ = |γ_i| (independent of i by Lemma 5.1) and Y = ζ^{t(ψ_1+ψ_2)} = ζ^{−t(ψ_3+ψ_4)}, so E|Y|² = 1. In L²(points) the constants and the four spaces V_i = {f(ψ_i) : E f = 0} are pairwise orthogonal (pairwise independence). The projection of Y on the constants is EY = γ_1γ_2, of squared norm ρ⁴. The projection on V_1 is E[Y | ψ_1] − EY = ζ^{tψ_1}γ_2 − γ_1γ_2, of squared norm ρ² − ρ⁴. The same holds for V_2, and for V_3 and V_4 using the second expression of Y (E[Y | ψ_3] = ζ^{−tψ_3} conj(γ_4)). By Bessel's inequality 1 ≥ ρ⁴ + 4(ρ² − ρ⁴), i.e. (3ρ² − 1)(ρ² − 1) ≥ 0. Since ψ_i is not constant, ρ < 1, so ρ² ≤ 1/3, i.e. |ĝ_i(ζ^t)|² ≤ m²/3. ∎

**Theorem 5.3 (Theorem G').** Let m ≥ 2 and let p be a prime with p > 7^{m−1}, or p > 6^{m−1} if m ≤ 6. Then (*) is impossible for n = pm. Hence a 4-net of order pm whose four 3-subnets are special over F_p and which has dim N = 6 is of coherent type (Lemma X for (p, m)).

*Proof.* (p > m, so p ∤ m and p is odd.) Let {y_0, …, y_r} be the support of g = g_1, 1 ≤ r ≤ m − 1. Let K = 7 (or 6). Among the K^r + 1 vectors ({t(y_j − y_0)/p})_{j=1..r} ∈ [0, 1)^r, t = 0, …, K^r, two lie in the same box of side 1/K. Their difference t ∈ [1, K^r] satisfies ‖t(y_j − y_0)/p‖ < 1/K for all j (distance to the nearest integer), and t ≢ 0 (mod p) since p > K^r. Then

|ĝ(ζ^t)| ≥ Re(ζ^{−ty_0} ĝ(ζ^t)) = Σ_j g(y_j) cos(2π t(y_j − y_0)/p) > g(y_0) + (m − g(y_0)) cos(2π/K) ≥ 1 + (m − 1) cos(2π/K).

For K = 7, 1 + (m − 1)·0.62349… − m/√3 = 0.37651… + 0.04614… m > 0 for all m. For K = 6, 1 + (m − 1)/2 > m/√3 iff m < 6.46…, i.e. m ≤ 6. In both cases |ĝ(ζ^t)|² > m²/3, contradicting Lemma 5.2. ∎

For m = 4 the threshold is p > 6³ = 216, i.e. p ≥ 223.

## 5.3 m = 4: the remaining primes (computer)

**Theorem 5.4.** For every odd prime p, Lemma X holds for n = 4p: a 4-net of order 4p whose four 3-subnets are special over F_p and which has dim N = 6 is of coherent type.

*Proof.* We go through the primes p:

| p | argument |
|---|---|
| 3 | search, Prop. 3.6 ([`lemma_x.md`](lemma_x.md)) |
| 5 | search, Prop. 3.5 |
| 7 | LP, Prop. 3.3; the scan below gives 0 as well |
| 11, 13, 17, 19 | scan below: no candidate is left |
| 23 ≤ p ≤ 211 | Lemma 5.2 alone: no multiset g of size 4 on F_p (not concentrated) has max_{t≠0} \|ĝ(ζ^t)\|² ≤ 16/3 |
| p ≥ 223 | Theorem 5.3 |

∎

**The scan for 11 ≤ p ≤ 19** (independent program [`scan4p.py`](../code/independent/scan4p.py), written without reading the author's [`mscan.py`](../code/author/mscan.py)). It uses only necessary conditions, each implied by the LP of §3.3:

- Lemma 5.2;
- homometry (Lemma 5.1);
- the three convolution identities (§3.3);
- then the LP "q ≥ 0 with the six marginals g_i(c_i) g_j(c_j)".

Normalisation: scaling all ψ_i by a ∈ F_p^*, and translating ψ_1 by b and ψ_4 by −b, preserve the conditions. So g_1 is taken to be a representative of its AGL(1, p)-orbit. g_2, g_3, g_4 run over the whole homometric class of g_1, with no normalisation.

Every LP that fails has a rational Farkas certificate, checked in exact arithmetic. Results:

| p | multisets | AGL orbits | orbits passing Lemma B | quadruples tested (without Lemma B) | solvable |
|---|---|---|---|---|---|
| 11 | 990 | 11 | 1 | 363 (3025) | 0 |
| 13 | 1807 | 15 | 1 | 1521 (6929) | 0 |
| 17 | 4828 | 21 | 0 | 0 (14739) | 0 |
| 19 | 7296 | 25 | 1 | 1083 (22743) | 0 |

Controls with no normalisation at all: p = 3 gives 27 solvable quadruples, p = 5 gives 125 (all J − x^u), p = 7 gives 0. These agree with Proposition 3.3.

**Lemma B alone for 23 ≤ p ≤ 223** ([`bonly.py`](../code/independent/bonly.py)). By AGL(1, p) invariance of max_{t≠0} |ĝ(ζ^t)|, it suffices to check the multisets {0, 1, a, b}. The smallest value of max_t |ĝ(ζ^t)|² over them is 6.713 at p = 23. It is above 16/3 ≈ 5.333 for every prime 23 ≤ p ≤ 223, so floating-point error does not matter. For p = 17 the minimum is 6.17; for p = 11, 13, 19 some multisets pass, and the LP excludes them.

The author's scan [`mscan.py`](../code/author/mscan.py) (logs `mscan_4.txt`, `mscan_4_nofilter.txt`, primes 5 ≤ p ≤ 223) finds the same orbit counts (11, 15, 21, 25), the same counts after Lemma B (1, 1, 0, 1, and 0 for p ≥ 23), and no solvable case for p ≥ 7.

## 5.4 Consequences

**Theorem A (all orders 4p).** Let p be an odd prime. If Hypothesis M(4p, p) holds, then there is no projective plane of order 4p (12, 20, 28, 44, 52, 68, 76, 92, …). See [`assembly.md`](assembly.md).

**Theorem B (large p).** Let m ≥ 2 and let p be a prime with p > 7^{m−1}, or p > 6^{m−1} if m ≤ 6. If Hypothesis M(pm, p) holds, then there is no projective plane of order pm.

*Proof of both.* Here p ∥ n (for Theorem B because p > m), m ≥ 2 and p is odd. Run the chain of [`assembly.md`](assembly.md) §4.1 with Theorem 5.4 (resp. 5.3) as Lemma X. In the last step, n − 1 = pm − 1 > min(p, m) − 1. ∎

When is Theorem B outside Moorhouse's own consequence? Since p > m and p is odd, pm is squarefree iff m is squarefree, and pm ≡ 2 (mod 4) iff m ≡ 2 (mod 4). So Theorem B gives something not covered by that consequence exactly when **m is not squarefree and m ≢ 2 (mod 4)**: m = 4, 8, 9, 12, 16, 20, 24, 25, 27, …. For m = 4 it is contained in Theorem A. For m = 8 it gives p > 7⁷, and for m = 9 it gives p > 7⁸.

For a fixed m the small primes p ≤ 7^{m−1} would need a scan as in §5.3. We have done this only for m = 4. For m ≥ p (orders 24, 40, 45, 48, …) the shapes of g multiply and a search with symmetry reduction would be needed; the author's attempt for n = 24 did not finish.

## 5.5 A second proof for m = 4 and p ≥ 17: two values and a square

This proof excludes (*) for n = 4p, p ≥ 17, without Lemma B, Theorem G' and the scan. It is elementary: no characters are used except in Lemma 5.1. It is the proof formalised in Lean ([`MC/Range.lean`](../lean-orders-4p/MC/Range.lean)).

For x ∈ F_p let [x] be its least absolute residue, so |[x]| ≤ (p − 1)/2. Write g_i as a multiset e_i = {e_{i1}, …, e_{i4}} of F_p. By Lemma 5.1 the e_i are homometric: the 16 differences e_{ij} − e_{ik} form the same multiset for i = 1, …, 4. For r ∈ F_p put

Q(r) = Σ_{j<k} [r(e_{ij} − e_{ik})]²,

which therefore does not depend on i. A *lift* of a multiset e = {e_1, …, e_4} for r is a function δ : F_p → Z with δ(x) ≡ rx + c (mod p) for a constant c, and δ(e_k) − δ(e_j) = [r(e_k − e_j)] for all j, k.

**Proposition 5.5.** Suppose (*) holds for m = 4, and let r ∈ F_p be such that each e_i has a lift for r. Then p² − Q(r) is a perfect square. If moreover |[r(e_{1j} − e_{1k})]| < p/4 for all j, k, then Q(r) = 0.

*Proof.* Let δ_i, c_i be the lifts and S(P) = Σ_i δ_i(ψ_i(P)). Since Σψ_i = 0, S(P) ≡ Σc_i (mod p) for every point P. The values of ψ_i are elements of e_i, so for two points P, P' the difference S(P) − S(P') is a sum of four integers of the form [r(e_{ik} − e_{ij})], each of absolute value < p/2. Hence |S(P) − S(P')| < 2p, and with v = min S we get S(P) ∈ {v, v + p} for every P. So, in the notation of §5.1,

E (S − v)(S − v − p) = 0.

The variables δ_i(ψ_i) are pairwise independent, and δ_i(ψ_i) takes the values δ_i(e_{ij}), j = 1, …, 4, with probability 1/4 each (counted with multiplicity). Its variance is (1/16) Σ_{j<k} (δ_i(e_{ij}) − δ_i(e_{ik}))² = Q(r)/16. So Var S = Q(r)/4, and E S = M/4 for an integer M. With X = M − 4v,

0 = Var S + (E S − v)(E S − v − p) = Q(r)/4 + X(X − 4p)/16, i.e. p² − Q(r) = (X/2 − p)².

The left side is an integer, so X/2 − p is an integer. If all the distances are < p/4 (this holds then for every e_i, since the e_i have the same differences), then |S(P) − S(P')| < p, so S is constant and Q(r) = 4 Var S = 0. ∎

**Lemma 5.6.** If no three numbers |[r(e_j − e_k)]| (repetitions and 0 allowed) have sum p, then every multiset homometric to e has a lift for r. In particular this holds if all |[r(e_j − e_k)]| < p/3.

*Proof.* Let e' be homometric to e and δ(x) = [r(x − e'_1)]. For given j, k put A = [r(e'_k − e'_1)], B = [r(e'_j − e'_1)], C = [r(e'_k − e'_j)]. Then A − B − C is divisible by p and has absolute value < 3p/2, so it is 0 or ±p. If it is p, then A ≥ 0, B ≤ 0 and C ≤ 0, because each of |A|, |B|, |C| is < p/2; so |A| + |B| + |C| = p, contrary to the assumption, since |A|, |B|, |C| also occur for e. The value −p is excluded in the same way. So δ(e'_k) − δ(e'_j) = C. ∎

**Lemma 5.7.** Let p ≥ 137 and e_1, …, e_4 ∈ F_p. There is r ≠ 0 with |[r(e_j − e_k)]| < p/4 for all j, k.

*Proof.* Let W = ⌊(p − 1)/8⌋ ≥ 17. The set Y of all y ∈ {0, …, W}⁴ with min_j y_j = 0 has (W + 1)⁴ − W⁴ = 4W³ + 6W² + 4W + 1 elements. This is > 64(W + 1)² ≥ p² for W ≥ 17 (for W = 17: 21455 > 20736, and the difference increases with W). So the map (t, y) ↦ (y_j − y_1 + t(e_j − e_1))_{j=2,3,4} from F_p × Y to F_p³ is not injective. Let (t, y) ≠ (t', y') have the same image and r = t − t'. Then r(e_k − e_j) ≡ (y'_k − y_k) − (y'_j − y_j) for all j, k, and the right side has absolute value ≤ 2W < p/4, so it is [r(e_k − e_j)]. If r = 0, then y' − y is a constant vector; since min y = min y' = 0, y = y', a contradiction. ∎

**Theorem 5.8.** For every prime p ≥ 17, (*) is impossible for n = 4p.

*Proof.* Let e = e_1. It has two different elements, since g_1 is not concentrated.

*p ≥ 137.* Take r from Lemma 5.7. By Lemma 5.6 every e_i has a lift for r, so Q(r) = 0 by Proposition 5.5. But r ≠ 0 and e has two different elements, so Q(r) > 0.

*17 ≤ p ≤ 131.* By an affine map x ↦ α(x − β), α ≠ 0 (which only changes r by a factor), we may assume e = {0, 1, a, b}. A finite search gives, for each such p and all a, b, an r for which p² − Q(r) is not a perfect square and every multiset homometric to e has a lift for r. This contradicts Proposition 5.5. For p ≥ 29 there is always such an r that satisfies the condition of Lemma 5.6. For p = 17, 19, 23 this fails for some a, b, and there the lifts of all multisets homometric to e are checked directly. ∎

The finite search is checked in the Lean kernel ([`MC/RangeDec.lean`](../lean-orders-4p/MC/RangeDec.lean)) and by an independent program in integer arithmetic ([`range4p.py`](../code/independent/range4p.py), log [`range4p.log`](../code/independent/range4p.log)).

**Confidence.** Lemma X for m = 4 and all odd p: 95%. Theorem A is machine-checked (Lean 4, [`lean-orders-4p/`](../lean-orders-4p/README.md)) for every odd prime p. The Lean proof uses §5.5 for p ≥ 17 and does not use Lemma 5.2, Theorem 5.3 or the scans of §5.3: these are a hand proof and computations, not machine-checked, and no longer needed for Theorem A. Theorem B: 88%, because Lemma 5.2 and Theorem 5.3 are short hand proofs that were re-derived, and the remaining uncertainty lies in the hand steps of the chain (§1–§3.2). Not peer reviewed.
