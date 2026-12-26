# Difference matrices over groups with a normal p-complement: the centre class costs at most one, and four rows

This note continues [`nets-with-central-translations-order-4p.md`](nets-with-central-translations-order-4p.md) (statements CT1 to CT5.1) and [`sign-rows-and-five-rows.md`](sign-rows-and-five-rows.md) (CT8.1 to CT8.3). It treats the nets of difference matrices over a group G of order n = pm, p ∤ m, that has a normal subgroup Q of order m (a normal p-complement, so G/Q ≅ Z_p). Every abelian group with p ∥ n is of this kind, and so is every direct product Z_p × Q, every nilpotent group with p ∥ n, and A_4 for p = 3. The groups Z_p ⋊ Z_2^s with a non-trivial action, over which stage 5 of the conjecture fails for p ≥ 5 and s ≥ 2 ([moorhouse-rank-conjecture-counterexamples-odd-primes](https://github.com/yudaikobayashi/moorhouse-rank-conjecture-counterexamples-odd-primes), cited as [CE]), are not.

Status. **Not peer reviewed, not formalised.** Every proof was derived a second time line by line in a separate pass, which also enlarged the class of groups in Theorem CN1; the computations (§6) were written independently of the first ones. Derivations and programs were made by AI (Claude, Anthropic) under the author's direction. The numbering is the note's own (prefix CN).

## 0. Results

*Stage k* for a k-net and one of its classes: removing the class lowers the dimension of the relation space N by at most k − 1. This is Moorhouse's inequality rank_p N_k − rank_p N_{k−1} ≥ n − k + 1. K is a set of r rows of the difference matrix, ∞ the centre class.

- **Theorem CN1.** Let G have a normal p-complement and p ∥ |G|. For every row i of K, removing i from K ∪ ∞ lowers dim N by at most one more than removing i from K. So if a set K of rows satisfies stage r for the row i, then K ∪ ∞ satisfies stage r + 1 for i; for the class ∞ the stage always holds (Theorem CT1). *All stages of the net with the centre class follow from the stages of the nets without it.*
- **Theorem CN3 (a).** G as in CN1, three rows: every subnet of the 4-net K ∪ ∞ satisfies its stage.
- **Theorem CN3 (b), (c).** G = Z_p × Q, p odd, four rows: every subnet of the 5-net K ∪ ∞ satisfies its stage if Q is an elementary abelian 2-group; if Q has exponent 3; if Q has exponent 4 and p ≥ 37 or p ≡ 3 (mod 4), p ≥ 7; if Q is abelian of exponent e and p > 16^{φ(e)}; and for every group Q of order m if p > 2^{4m−3}.

For the orders 2^s p (s ≥ 2, p ≥ 5) this gives a contrast: some 5-nets consisting of the centre class and four rows over Z_p ⋊ Z_2^s violate stage 5 [CE], and no such 5-net over Z_p × Z_2^s does. (Nets of five *rows* over Z_p × Z_2^s, without ∞, are not covered; see Corollary CT8.2(c) for the case Aff(K) = 0.)

The full statement "every net of a difference matrix over an abelian group G with p ∥ |G| satisfies all stages" is open. For G = Z_p it is Moorhouse's conjecture for all nets of prime order with a group of p central translations with one direction, which is known only for few classes (§5).

These nets are in general not translation nets: the hypothesis provides n central translations with one direction, not a group of n² translations. So [M91b, Corollary 4] (translation nets with abelian translation group) does not contain the results. A plane that contains such a net with n rows has a group of n elations with a common centre and axis.

## 1. Setting

G is a group of order n = pm, p a prime, p ∤ m, Q a normal subgroup of order m, τ ∈ G an element of order p; so G = Q⟨τ⟩. F = F_p. Rows are maps u_i : X → G (|X| = n) such that x ↦ u_l(x)^{−1}u_i(x) is a bijection X → G for i ≠ l. The points are the pairs (x, y) ∈ X × G; the line of (x, y) in class i has the label y u_i(x), its line in class ∞ is x. (With s_i = u_i^{−1} these are the conventions of the note on central translations.)

A relation of K is a family f = (f_i)_{i∈K} of functions G → F with Σ_i f_i(y u_i(x)) = 0 for all x, y. The group G acts on families by (L_h f)_i(g) = f_i(hg), and N_K is invariant (replace y by hy). A relation of K ∪ ∞ is a family f for which Σ_i f_i(y u_i(x)) does not depend on y, together with the function f_∞, which f determines. So dim N_{K∪∞} = dim Ñ_K with

Ñ_K = { f : (L_h − 1)f ∈ N_K for all h ∈ G } ⊇ N_K.

Fix a row i ∈ K, let T = K ∖ {i} and π(f) = f_i. The kernels of π on N_K and Ñ_K are N_T and Ñ_T (for T = ∅ both are 0, the relation spaces of the empty net and of the net {∞}). So the *increments* are

inc_T(i) := dim N_K − dim N_T = dim π(N_K), inc_{T∪∞}(i) := dim N_{K∪∞} − dim N_{T∪∞} = dim π(Ñ_K).

Stage r for (K, i) is inc_T(i) ≤ r − 1, and stage r + 1 for (K ∪ ∞, i) is inc_{T∪∞}(i) ≤ r.

A function f on G with L_q f = f for all q ∈ Q is a function on G/Q = {Qτ^z} ≅ Z_p, i.e. a function φ(z), z ∈ F. We write it as a polynomial of degree ≤ p − 1. As Q is normal, L_τ acts on these functions, by φ(z) ↦ φ(z + 1); put Δφ(z) = φ(z + 1) − φ(z). Let P_d be the space of polynomials of degree ≤ d, P_{−1} = 0. Δ lowers the degree of a non-constant polynomial of degree ≤ p − 1 by exactly 1 and kills the constants; so it maps P_{p−1} onto P_{p−2}, and its only invariant subspaces in P_{p−1} are P_{−1}, P_0, …, P_{p−1}.

## 2. The centre class costs at most one

**Theorem CN1.** Let G be as in §1, K a set of r ≥ 1 rows, i ∈ K, T = K ∖ {i}. Then

inc_{T∪∞}(i) ≤ inc_T(i) + 1,

with equality if no Q-invariant relation of K has a component of degree p − 1.

*Proof.* Let e f = |Q|^{−1} Σ_{q∈Q} L_q f; this is defined because p ∤ |Q|. e is a projection onto the Q-invariant families, it maps N_K and Ñ_K into themselves, and it commutes with π. If f ∈ Ñ_K, then f − e f = −|Q|^{−1} Σ_q (L_q − 1)f ∈ N_K. Hence, with N_K^≠ = {f ∈ N_K : e f = 0},

N_K = N_K^≠ ⊕ eN_K, Ñ_K = N_K^≠ ⊕ eÑ_K,

and the same decompositions hold for the images under π, since π(N_K^≠) consists of functions with e = 0. So inc_{T∪∞}(i) − inc_T(i) = dim π(eÑ_K) − dim π(eN_K).

For a Q-invariant f and h = τ^a q we have L_h f = L_τ^a f, because f(τ^a q g) = f(q′τ^a g) = f(τ^a g) with q′ = τ^a q τ^{−a} ∈ Q. So eÑ_K = {f Q-invariant : Δf ∈ eN_K}.

π(eN_K) is a Δ-invariant subspace of P_{p−1}, so it is P_D for some D ∈ {−1, …, p − 1}. Let M ⊂ eN_K be the subspace of the relations all of whose components have degree ≤ p − 2. It is Δ-invariant, so π(M) = P_{D′} with D′ ≤ min(D, p − 2). A family lies in the image of Δ (on Q-invariant families) iff all its components have degree ≤ p − 2; hence Δ(eÑ_K) = M. It follows that π(eÑ_K) = {φ : Δφ ∈ P_{D′}} = P_{D′+1}. Indeed, Δπ(f) = π(Δf) ∈ π(M) for f ∈ eÑ_K. Conversely, if Δφ = π(g) with g ∈ M, choose f ∈ eÑ_K with Δf = g; then φ − π(f) is a constant, and constant families lie in eÑ_K. So

dim π(eÑ_K) = D′ + 2 ≤ D + 2 = dim π(eN_K) + 1,

with equality if M = eN_K. ∎

**Corollary CN1.1.** Let every set K′ ⊂ K of rows satisfy stage |K′| for each of its rows. Then every subnet of K ∪ ∞ satisfies its stage for each of its classes.

*Proof.* For a row use Theorem CN1, for ∞ Theorem CT1 (with E = Q; its proof does not use that p is odd). ∎

For G = Z_p this is Lemma 2.7 of [`difference-matrix-nets.md`](difference-matrix-nets.md).

**Why this fails without a normal p-complement.** Let G = Z_p ⋊ E, E = Z_2^s, with e^{−1}τe = τ^{ε(e)} for a non-trivial character ε of E, and suppose Λ_χ(K) = 0 for χ ≠ 1, ε, in the notation of [CE, §2]. There the part of Ñ_K for the trivial character consists of the families (φ_i) with (φ_i(z + 1) − φ_i(z − 1)) ∈ Λ_ε(K) [CE, §2(C)]: it is tied to a *different* part of N_K. The argument above now gives

inc_T(i) = dim π(Λ_1(K)) + dim π(Λ_ε(K)), inc_{T∪∞}(i) = 1 + dim π(Λ_ε(K)) + dim π(Λ_ε(K) ∩ {degrees ≤ p − 2}),

so the centre can cost 1 + dim π(Λ_ε(K)) − dim π(Λ_1(K)). For the net of [CE, Theorem 1] and its row 4 this is 1 + 2 − 1 = 2: the increment is 5 − 2 = 3 without ∞ and 8 − 3 = 5 with ∞.

## 3. The relations that are Q-invariant, and the others

Write u_i(x) ∈ Qτ^{a_i(x)}, a_i : X → F. The images of the u_l^{−1}u_i in G/Q show that a_i − a_l takes every value exactly m times for i ≠ l (*balanced*). The Q-invariant relations are

Λ_1(K) = { (φ_i) : Σ_i φ_i(z + a_i(x)) = 0 for all x ∈ X, z ∈ F },

the space studied in §3 and §4.1 of the note on central translations (with −a_i for a_i). It depends only on the a_i. If N_K = Λ_1(K), then inc_T(i) = D + 1, where D is the largest degree of the i-component of a relation (D = −1 if all these components are 0), and stage r for (K, i) says exactly D ≤ r − 2. So for relations that are Q-invariant the conjecture would follow from this

**Degree bound (r).** Let a_1, …, a_r : X → F, |X| = mp, have balanced differences. If Σ_i φ_i(z + a_i(x)) = 0 for all x, z, then every φ_i has degree ≤ r − 2.

For r = 2 it is clear (φ_1(z) = −φ_2(z + a_2(x) − a_1(x)) for all x, so φ_1 is constant). For r = 3 it follows from Lemma CT3.2 (p odd; for p = 2 every degree is ≤ 1), for r = 4 from the proof of Theorem CN3 below, for all m.

**Abelian Q.** Let G = Z_p × Q with Q abelian, u_i(x) = τ^{a_i(x)}e_i(x). Over an extension F′ of F that contains the values of the characters χ : Q → F̄^*, N_K is the direct sum over χ of the spaces

Λ_χ(K) = { (φ_i) : Σ_i χ(e_i(x)) φ_i(z + a_i(x)) = 0 for all x, z },

and inc_T(i) = Σ_χ (D_χ + 1), where D_χ is the largest degree of the i-component in Λ_χ(K), because π(Λ_χ(K)) is Δ-invariant. By Lemma CT3.1(a), Λ_χ(K) = 0 if and only if the rows (χ(e_i(x)))_x, i ∈ K, are independent over F′.

**Lemma CN2.** Let Q be abelian, χ a character of Q of order d > 1 with values in F̄, and R_i = (χ(e_i(x)))_{x∈X} for the r rows i ∈ K. Let f be the order of p modulo d.
(a) Any two and any three rows R_i are independent.
(b) If p^f > r^{rφ(d)/2}, the r rows are independent. In particular this holds if p > r^{rφ(d)/2}.
(c) If d is a power of a prime ℓ, then p^f · ℓ^{r−1} > r^{rφ(d)/2} is sufficient.
(d) Four rows are independent if d = 2 (p odd); if d = 3 and p ≥ 5; if d = 4 and p ≥ 37 or p ≡ 3 (mod 4), p ≥ 7.

*Proof.* The values of χ are the reductions of complex d-th roots of unity modulo a prime ideal 𝔭 of ℤ[ζ_d] above p, whose residue field has p^f elements; since p ∤ d, the group μ_d of d-th roots of unity is mapped injectively. For i ≠ l the elements e_l(x)^{−1}e_i(x) run through Q, each p times, so R_i R̄_l takes every value in μ_d equally often (*balanced*).

(a) If αR_i + βR_l = 0 with (α, β) ≠ 0, then R_i/R_l is constant, which is impossible as d > 1. For three rows divide every column by its first entry: the rows become 1, u, v, and u, v and v/u are balanced. Let a + bu + cv = 0. If one of a, b, c is 0, two rows are dependent, so all three are 0. Otherwise v = L(u) with L(t) = αt + β, α ≠ 0, β = −a/c. Since u takes all values in μ_d and v takes values in μ_d, the injective map L permutes μ_d. As Σ_{t∈μ_d} t = 0, we get 0 = Σ_t L(t) = dβ, so β = 0 and a = 0, a contradiction.

(b) Over ℂ the lifted rows are pairwise orthogonal for the Hermitian product, since the sum of all elements of μ_d is 0. So they are independent, and some r × r minor δ ∈ ℤ[ζ_d] is not 0. Every conjugate of δ is again a determinant of order r whose entries are roots of unity, so its absolute value is ≤ r^{r/2} (Hadamard). Hence 0 < |Norm δ| ≤ r^{rφ(d)/2}. If the rows were dependent modulo 𝔭, then δ ∈ 𝔭 and p^f = Norm 𝔭 would divide Norm δ, a contradiction.

(c) Multiply the rows and columns of the matrix of δ by roots of unity so that its first row and first column consist of 1, and subtract the first row from the others. The first column is now 0 below the first row, and the entries in the rows 2, …, r are differences of d-th roots of unity, hence divisible by λ = 1 − ζ_d. So λ^{r−1} divides δ. The norm of λ is ℓ, so Norm δ = ±ℓ^{r−1}·Norm(δ/λ^{r−1}). If δ ∈ 𝔭, then δ/λ^{r−1} ∈ 𝔭, because ℓ ≠ p; so p^f ≤ |Norm δ|/ℓ^{r−1} ≤ r^{rφ(d)/2}/ℓ^{r−1}.

(d) Use (c) with r = 4. d = 2: p·8 > 16. d = 3: p^f·27 > 256 holds for p ≡ 2 (mod 3), p ≥ 5 (f = 2) and for p ≡ 1 (mod 3), p ≥ 13. d = 4: p^f·8 > 256 holds for p ≡ 3 (mod 4), p ≥ 7 (f = 2) and for p ≥ 37. There remains d = 3, p = 7, where μ_3 = {1, 2, 4} ⊂ F_7. Suppose Σ c_i R_i = 0, c ≠ 0. By (a) all c_i ≠ 0. As F_7^* = ±μ_3, we may multiply the rows by cube roots of unity (this keeps all quotients balanced) and assume c_i = ±1. Every pair of rows agrees in one third of the columns, so the mean number of agreeing pairs in a column is 6/3 = 2.
All c_i equal: the entries of a column are, up to order, 1,1,1,4 or 1,2,2,2 or 2,4,4,4 (the solutions of x_1 + x_2 + x_3 + x_4 ≡ 0), with 3 agreeing pairs. Contradiction.
Three equal signs, x_1 + x_2 + x_3 ≡ x_4: the solutions are {1,1,2 | 4}, {2,2,4 | 1}, {1,4,4 | 2}, with one agreeing pair. Contradiction.
Two of each sign, x_1 + x_2 ≡ x_3 + x_4: the six sums of unordered pairs of elements of μ_3 are 2, 4, 1, 3, 5, 6, all different. So {x_1, x_2} = {x_3, x_4} as multisets, and a column has 6 agreeing pairs if x_1 = x_2 and 2 otherwise. The mean 2 excludes x_1 = x_2, but R_1 and R_2 agree in a third of the columns. Contradiction. ∎

(For d = 2 and r ≤ 7 rows, Lemma CT8.1 is the sharper statement.) The balance of the quotients alone does not suffice for all p: for d = 4, p = 5 there are four rows of length 40 = 8·5 with all quotients balanced whose sum is 0 modulo 5 (`check_roots.py`). We do not know whether they come from a difference matrix over a group Z_5 × Q with |Q| = 8.

**Lemma CN2′ (any Q, large p).** Let G = Z_p × Q, Q any group of order m with p ∤ m, and K a set of r rows. If p > r^{(r(m−1)+1)/2}, then N_K = Λ_1(K).

*Proof.* Write u_i(x) = τ^{a_i(x)}e_i(x). τ is central, so L_τ acts on N_K^≠ = {f ∈ N_K : e f = 0}, and L_τ^p = 1. If N_K^≠ ≠ 0, it contains f ≠ 0 with L_τ f = f, i.e. f_i(τ^z q) = g_i(q) with functions g_i : Q → F such that Σ_{q} g_i(q) = 0 and Σ_i g_i(q e_i(x)) = 0 for all x ∈ X, q ∈ Q. Let A be the matrix of this system for (g_i) ∈ F^{rm}: it has a row for each pair (x, q), with r entries 1 and the others 0. Over ℚ, for i ≠ l the pair (q e_i(x), q e_l(x)) takes every value in Q² exactly p times, because e_l^{−1}e_i takes every value p times. So if Σ_i g_i(q e_i(x)) = 0 and g_i = γ_i + g_i° with γ_i constant and Σ g_i° = 0, then the functions g_i°(q e_i(x)) of (x, q) are pairwise orthogonal and orthogonal to the constants; hence all g_i° = 0. So the kernel of A over ℚ has dimension r − 1, and A has rank R = r(m − 1) + 1. Some R × R minor of A is a non-zero integer, of absolute value ≤ r^{R/2} < p by Hadamard's inequality (each row has at most r entries 1). So A has rank R over F too, and its kernel consists of the constant families with sum 0. A constant g_i with Σ_q g_i(q) = m g_i = 0 is 0, a contradiction. ∎

## 4. Three and four rows

**Theorem CN3.** (a) Let G have a normal p-complement, p ∥ |G|, and let K be three rows of a difference matrix over G. Then every subnet of the 4-net K ∪ ∞ satisfies its stage for each of its classes.
(b) Let p be odd, G as in (a), and let K be four rows such that every relation of K is Q-invariant. Then every subnet of the 5-net K ∪ ∞ satisfies its stage for each of its classes.
(c) The hypothesis of (b) holds for all sets of four rows over G = Z_p × Q, p odd, p ∤ |Q|, in each of the following cases: Q = Z_2^s; Q abelian of exponent 3; Q abelian of exponent 4 and p ≥ 37 or p ≡ 3 (mod 4), p ≥ 7; Q abelian of exponent e and p > 16^{φ(e)}; Q any group of order m and p > 2^{4m−3}.

*Proof.* (a) The nets of at most three rows have at most three classes, where the conjecture is known [M91a, Theorem 4.2]: a 3-net of order n with p ∥ n has dim N ≤ 3, and a 2-net has dim N = 1. Now use Corollary CN1.1.

(c) For abelian Q use Lemmas CT3.1(a) and CN2(b), (d) for all characters χ ≠ 1, noting that the order d of χ divides e, so φ(d) ≤ φ(e), and 4^{4φ(d)/2} = 16^{φ(d)}. For general Q use Lemma CN2′: 4^{(4(m−1)+1)/2} = 2^{4m−3}.

(b) Since N_{K′} ⊂ N_K, all relations of all K′ ⊂ K are Q-invariant, so N_{K′} = Λ_1(K′). By (a) and Corollary CN1.1 it is enough to show

dim Λ_1(K) − dim Λ_1(K ∖ i) ≤ 3 for every i ∈ K. (4.1)

This is the inequality of Theorem CT3(iii), stated there for m = 4. We go through its proof and use only statements that hold for functions a_1, …, a_4 : X → F with balanced differences and |X| = mp, m arbitrary. Let V_d be the space of vectors of coefficients of z^d of the relations of degree ≤ d; then dim Λ_1(K) = Σ_d dim V_d, V_0 ⊇ V_1 ⊇ …, dim V_0 = 3 and V_1 = Aff(K). Put α = dim Aff(K).

1. *Three rows* (Lemma CT3.2; its proof uses (3.1), which holds with the factor m): dim Λ_1(K ∖ i) = 2 + s_i, where s_i = dim Aff(K ∖ i) ∈ {0, 1}.
2. *α ≤ 2.* Aff(K) lies in {Σ c_i = 0}, and equality would make a_1 − a_2 constant.
3. *α = 0.* Then dim Λ_1(K) = 3, and (4.1) is 3 − 2 ≤ 3.
4. *α = 1.* Then dim V_2 ≤ 1. If V_3 = 0, then dim Λ_1(K) ≤ 5 and (4.1) holds, because dim Λ_1(K ∖ i) ≥ 2. For p = 3 there is no degree 3. Let p ≥ 5. If Aff(K) is spanned by a vector with a zero coordinate, V_2 = 0 by Lemma CT4.4; if it is spanned by a vector without zero coordinate, V_3 = 0 by Proposition CT4.5. Both are proved in §4.1 of that note for arbitrary m. (Their proofs use m only through (M1): each line {f_il = δ} carries exactly m of the mp points of the multiset. The inequalities needed are 2m < mp in (M3), mp ≤ 6m for the contradiction with p ≥ 7, and for p = 5 the count of Lemma CT4.5′ with total weight 5m.)
5. *α = 2.* The map c ↦ Σ c_i a_i modulo constants on {Σ c_i = 0} has a one-dimensional image, so a_i = a_1 + λ_i a + b_i. By Lemma CT3.3 (any m) the λ_i are distinct, hence p ≥ 5, dim Λ_1(K) = 6, and every triple is collinear, s_i = 1. So (4.1) is 6 − 3 ≤ 3. ∎

The three places where the proof of Theorem CT3 uses m = 4 are Lemma CT4.1(a) (all relations are Q-invariant; here the hypothesis of (b)), Lemma CT4.2 (replaced by step 1) and Lemma CT5.1(a) (α = 0 for p = 3; not needed, see step 4).

In terms of §3, (4.1) for all i is the degree bound for r = 4.

## 5. What is open

- *The degree bound* for r = 5, m ≥ 2, and for r ≥ 6. For m = 1 it is the conjecture for the nets of r × p difference matrices over Z_p; for r = 5 it is Theorem C of [`difference-matrix-nets.md`](difference-matrix-nets.md) (p ≥ 7; by hand for p ≥ 29, by computer for 7 ≤ p ≤ 23).
- *Four rows, abelian Q, small p*: whether Λ_χ(K) ≠ 0 can occur for χ ≠ 1, and what follows for the stages. No such case was met (§6).
- *Four rows over Q ⋊ Z_p* with a non-trivial action, when not all relations are Q-invariant, and over Z_p × Q with Q non-abelian and p ≤ 2^{4m−3}. Theorem CN1 applies, but the rows-only stages are not proved.
- Groups without a normal p-complement: only [CE] and the statements on dihedral groups there.

## 6. Computations

The programs are not needed for any proof. They use one thread and take about two minutes together.

`check_stages.py` builds difference matrices, checks the difference property, computes the space of all relations of the full net by elimination on the incidence matrix over F_p, and from it dim N for **every** set of classes. For every set K of rows and every row it checks Theorem CN1 with its equality clause, Theorem CT1, inc_T(i) ≥ D + 1 with equality if N_K = Λ_1(K), and all stages. The 187 nets:

- known matrices (Handbook of Combinatorial Designs, III.3; base blocks from the SageMath database): (12,6,1), (21,6,1) for p = 7 and 3, (24,8,1), (28,6,1), (39,6,1) for p = 13 and 3, (45,7,1), (48,9,1), (56,8,1), (75,8,1);
- Z_p × F_q with rows (λ_i(j)w + k_i(j), μ_i j), for (p, q) = (3,4), (5,4), (7,4), (11,4), (13,4), (3,8), (5,8), (7,8), (5,3), (7,3), (13,3), (3,5), (7,5), (11,5), (3,7), among them the matrices of Proposition CT4.6(c) (dim N_K = 5 for four rows) and the case α = 2 (dim N_K = 6);
- matrices with a random third row over Z_15, Z_3 × Z_2², Z_5 × Z_2², Z_3 × Z_2³, Z_3 × Z_2 × Z_4, Z_3 × D_4, Z_3 × Q_8, A_4, Z_7 ⋊ Z_3 (D_4, Q_8 of order 8), and three rows over Z_5 × D_4, Z_5 × Q_8, Z_5 × A_4, Z_5 × (Z_7 ⋊ Z_3);
- two rows over Z_3 × Z_4, Z_5 × Z_4, Z_5 × S_3 (there is no third row, as the Sylow 2-subgroup is cyclic), Z_2 × Z_5, Z_2 × Z_7;
- up to six rows over F_q ⋊ Z_p for (q, p) = (4,3), (7,3), (8,7), (11,5), (16,3), (16,5).

Result: 11720 pairs (K, i), the increment with ∞ is exactly one larger in every case, no violation of a stage. In all these nets N_K = Λ_1(K) for every K, and no relation of degree p − 1 occurs; so the data do not test CN1 when N_K has a part that is not Q-invariant, nor the case of strict inequality. Control: for the violating 5-nets of [CE] of orders 20 and 28 the same program finds the increments 3 (without ∞) and 5 (with ∞) for row 4.

`check_roots.py` (integers only) repeats the finite case d = 3, p = 7 of Lemma CN2(d), checks the 40-column example, and lists the primes not covered by Lemma CN2(c) for r = 4.

## 7. Literature

- [M91b, Theorem 2] is Theorem CN3(a) for |G| = p (3 × p difference matrices over Z_p, i.e. 4-nets of order p with a central translation). Its proof uses the chain of ideals of F_p[Z_p]; [M93, p. 3] says that for this reason "a generalization to |G| = n for p ∥ n is not immediately apparent". Theorem CN1 uses the same chain, on the Q-invariant part. For G = Z_p × Z_2² Theorem CN3(a) is Theorem CT2(a).
- [M91b, Theorem 3 and Corollary 4] treat translation nets with an abelian translation group G × G, i.e. difference matrices all of whose rows (after normalisation) are homomorphisms, for every p. Where the nets of this note are of this kind, that corollary gives all stages.
- [M93, Theorem 5]: the conjecture passes from a net of order n, p ∥ n, to its direct products with nets of order n′, p ∤ n′. The nets here need not be direct products, even for G = Z_p × Q.

[M91b] and [M93] were read in full for this note; we did not find Theorems CN1 and CN3 there. This is a statement about what we read, not a claim that the results are new.

- [M91a] G. E. Moorhouse, Bruck nets, codes, and characters of loops, Des. Codes Cryptogr. 1 (1991) 7–29; https://ericmoorhouse.org/pub/loop1.pdf.
- [M91b] G. E. Moorhouse, Codes of nets with translations, in: Advances in Finite Geometries and Designs, Oxford Univ. Press, 1991, 327–336; https://ericmoorhouse.org/pub/james.pdf.
- [M93] G. E. Moorhouse, On codes of Bruck nets and projective planes, in: Coding Theory, Design Theory, Group Theory (Marshall Hall Conference), Wiley, 1993, 237–242; https://ericmoorhouse.org/pub/dp.pdf.
