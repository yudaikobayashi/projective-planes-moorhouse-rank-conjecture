## 8. Sign rows, and five or more rows

Lemma CT4.1(b) shows for p ≤ 7 that five rows χ(e_i) are independent mod p. The following argument does not use the arithmetic of p and gives this for every p ≥ 5, and for six and seven rows with a slightly larger p.

For N ≥ 1 let h(N) be the largest determinant of an N × N matrix with entries 0 and 1. h(1), …, h(6) = 1, 1, 2, 3, 5, 9 (classical; recomputed exhaustively, see below).

**Lemma CT8.1.** Let r_1, …, r_k (k ≥ 2) be vectors with entries ±1, of any common length, that are pairwise orthogonal over ℤ. If p is an odd prime with p > h(k − 1), then r_1, …, r_k are linearly independent over F_p. In particular this holds for

| k | ≤ 4 | 5 | 6 | 7 |
|---|---|---|---|---|
| p | every odd p | p ≥ 5 | p ≥ 7 | p ≥ 11 |

*Proof.* Orthogonal non-zero vectors are independent over ℚ, so there are k columns for which the k × k submatrix M has det M ≠ 0. Multiplying rows and columns of M by signs we may assume that its first row and first column consist of 1; this changes det M at most by a sign. Subtract the first row from the others. The rows 2, …, k are now 0 in the first column and have entries 0 or −2 elsewhere. So |det M| = 2^{k−1} D, where D ≠ 0 is the absolute value of the determinant of a (k − 1) × (k − 1) matrix with entries 0, 1. As 1 ≤ D ≤ h(k − 1) < p and p is odd, p ∤ det M. So the k columns are independent mod p, and so are the rows. ∎

By Hadamard's inequality h(k − 1) ≤ k^{k/2}/2^{k−1}; this gives the table for k ≤ 6 without any computation (the bounds are 2, 3.5, 6.75 for k = 4, 5, 6), and the condition p ≥ 37 for k = 8.

The lemma has a limit: for all n = pm rows of an n × n array with this property the matrix H satisfies HHᵀ = nI ≡ 0 (mod p), so its rank mod p is at most n/2.

**Corollary CT8.2.** Let p be an odd prime, E = Z_2^s, K a set of r rows of a difference matrix over a group G with the normal subgroup Z_p and G = Z_p ⋊ E, and suppose that r ≤ 4, or r = 5 and p ≥ 5, or r = 6 and p ≥ 7, or r = 7 and p ≥ 11.

(a) For every non-trivial homomorphism ψ : G → {±1} the rows ψ(s_i), i ∈ K, are independent over F.
(b) If G = Z_p × E, then Λ_χ(K) = 0 for χ ≠ 1, so N_K = Λ_1(K): every relation of K is E-invariant. In particular Lemma CT4.1(b) holds for every odd prime p.
(c) If G = Z_p × E and Aff(K) = 0, then dim N_K = r − 1 and dim N_{K∪∞} = 2r − 1, and every subnet of K ∪ ∞ satisfies its stage for each of its classes.
(d) If G is the dihedral group of order 4p, the hypothesis of Theorem 3 of [moorhouse-rank-conjecture-counterexamples-odd-primes](https://github.com/yudaikobayashi/moorhouse-rank-conjecture-counterexamples-odd-primes) is satisfied. So dim N_K = Σ_d dim U_d and dim N_{K∪∞} = r + 2 Σ_{d odd} dim U_d in the notation there, and stage r + 1 holds for K ∪ ∞ and the class ∞.

*Proof.* (a) For i ≠ l the product ψ(s_i)ψ(s_l) = ψ(s_i s_l^{−1}) takes both values equally often, because x ↦ s_i(x)s_l(x)^{−1} is a bijection of G. So the rows are pairwise orthogonal over ℤ, and Lemma CT8.1 applies. (b) Lemma CT3.1(a); for r = 5 and p = 3 use Lemma CT4.1(b) itself. (c) V_1(Λ_1(K)) = Aff(K) = 0, so V_d = 0 for d ≥ 1 and dim Λ_1(K) = dim V_0 = r − 1. Lemma CT3.1(c) gives dim N_{K∪∞} = (r − 1) + r − 0: the parts for χ ≠ 1 are 0, and dim(Λ_1(K) ∩ P_{p−2}^K) = r − 1. If K' ⊂ K, then Aff(K') = 0 (extend by 0), so the formulas hold for K' too. The increments for a net K' ∪ ∞ with r' ≥ 2 rows are 2 for a row and r' for ∞, for K' alone 1; all are at most the number of classes minus 1. For r' = 1 everything is constant. (d) is (a). ∎

Part (c) covers the generic case; the open case for five or more rows over Z_p × Z_2² is Aff(K) ≠ 0. The next statement bounds Aff(K) for five rows.

**Proposition CT8.3.** Let p ≥ 5 and let K be five rows of a difference matrix over Z_p × Z_2². Then N_K = Λ_1(K), dim V_0 = 4, and dim Aff(K) ≤ 2.

*Proof.* The first two statements are Corollary CT8.2(b) and Lemma CT3.1(b). Aff(K) lies in the 4-dimensional space C = {Σ c_i = 0}. The map c ↦ Σ c_i a_i from C to the functions modulo constants has the kernel Aff(K), and a_i − a_l is not constant for i ≠ l; so dim Aff(K) ≤ 3. Suppose dim Aff(K) = 3. Then the image is one-dimensional, so a_i = a_1 + λ_i a + b_i for a function a and constants λ_i, b_i ∈ F (with λ_1 = b_1 = 0). By Lemma CT3.3 the λ_i are pairwise distinct and a is balanced. Let J be the set of the four columns with a = 0. For i ≠ l the first component of s_i − s_l is (λ_i − λ_l)a + b_i − b_l; it has the value b_i − b_l exactly on J. Since s_i − s_l is a bijection, e_i − e_l maps J bijectively onto Z_2². Adding constants to the e_i we may assume that e_1, …, e_5 are all 0 at one column x_0 ∈ J. At another column x_1 ∈ J the values e_i(x_1) are then pairwise distinct, since e_i − e_l takes the value 0 only once on J. These are five distinct elements of Z_2², a contradiction. ∎

**Examples with six rows.** Difference matrices with six rows over Z_2² × Z_p are known for p = 7, 11, 13: (28,6,1), (44,6,1) and (52,6,1) in the Handbook of Combinatorial Designs (III.3.54, 3.64, 3.70, constructions of Abel; we took the base blocks from the database of SageMath). In all three, Aff(K) = 0 for every set K of rows, so by Corollary CT8.2(c) every subnet of these 7-nets satisfies its stage. We know of no difference matrix over Z_5 × Z_2² with five rows, and of none over Z_p × Z_2² (p ≥ 5) with five rows and Aff(K) ≠ 0.

**What remains open for five rows.** The stages for five or more rows over Z_p × Z_2² when Aff(K) ≠ 0 and p ≥ 5; here we have no bound for the spaces V_d(Λ_1(K)), d ≥ 2.

**Computations.** `code/independent/central-translations/check_sign_rows.py` (output in `check_sign_rows.out`, about ten seconds) computes h(1), …, h(6) from all sets of rows, builds the three matrices with six rows, and checks the difference property, the net axioms on the incidence matrix, the independence of the sign rows mod p, dim Aff(K) for all K, and the p-ranks of all 127 sets of classes of each net. The dimensions are r − 1 and 2r − 1 throughout, and no stage is violated.
