# Sidon sets and 4-nets of prime order: three obstructions

Throughout, p is an odd prime, V = F_p^d, and ψ(x) = ζ^x with ζ = e^{2πi/p}.
All sums "Σ_a" run over the set named in the subscript.

The note proves four statements about p-point Sidon sets in F_p^d that carry an
orthogonal array of strength 2 inside a zero-sum hyperplane. They arose as partial results
on the case k = 4 of Moorhouse's p-rank conjecture for nets of prime order [M91, M10]; the
connection is explained in §1.4. Nothing here settles that conjecture.

* **Theorem N** (§2). If A is a p-point Sidon set, no set {ε₁α₁ + ε₂α₂ + ε₃α₃ + ε₄α₄ = c} ⊂ A⁴
  (ε_i = ±1) contains an orthogonal array of strength 2.
* **Lemma D** (§3). For four homometric Sidon sets with all sum-fibres of size ≤ 2, the
  zero-sum 4-tuples split into two orthogonal arrays that share one transversal ("double net").
* **Lemma A / Corollary 1** (§4). Arc rigidity; a Sidon configuration whose difference set has only
  trivial zero-sum triples carries no zero-sum orthogonal array.
* **Theorem M** (§5). If three of the four sets are equal ("3 + 1 type") then the fourth is −3A,
  p ≡ 1 (mod 3), A + A = 3A − A as multisets, all moments of A of degree < ord_p(−3) vanish, and if
  ord_p(−3) = (p − 1)/2 then A lies in an affine plane.

§6 records the structure of double nets, §7 the numerical checks, §8 related work.

---

## 1. Setting

### 1.1 Definitions

* A set A ⊂ V is a **Sidon set** if the differences a − b of ordered pairs (a, b) ∈ A², a ≠ b, are
  pairwise distinct. Δ_A(g) := #{(a, b) ∈ A² : a − b = g}; so Δ_A(0) = |A| and, for Sidon A,
  Δ_A(g) ≤ 1 for g ≠ 0.
* S_A(u) := Σ_{a∈A} ψ(u·a) for u ∈ V (dot product), ρ_A := |S_A|². Then
  ρ_A(u) = Σ_g Δ_A(g) ψ(u·g), Σ_u ρ_A(u) = p^d |A| and Σ_u ρ_A(u)² = p^d Σ_g Δ_A(g)².
* Sets A₁, …, A₄ are **homometric** if Δ_{A_i} does not depend on i (equivalently |S_{A_i}(u)| does not
  depend on i).
* Let A₁, …, A₄ ⊂ V be p-point sets. An **orthogonal array on (A₁, …, A₄)** is a set
  N ⊂ A₁ × A₂ × A₃ × A₄ of p² rows such that for all i < j the projection N → A_i × A_j is a
  bijection (strength 2). It is **zero-sum** if α₁ + α₂ + α₃ + α₄ = 0 for every row. We write
  Z := {(α₁, …, α₄) ∈ A₁ × ⋯ × A₄ : Σ α_i = 0}, so N ⊂ Z.
* R_ij(v) := #{(α_i, α_j) ∈ A_i × A_j : α_i + α_j = v}. For a single set, R_A := R for the pair (A, A).

### 1.2 Two identities for zero-sum orthogonal arrays

Let N be a zero-sum orthogonal array on (A₁, …, A₄), S_i := S_{A_i}, and {i, j, k, l} = {1, 2, 3, 4}.

**Lemma 1.1** (cf. [M10, Lemma 3.5]). S_i(u) S_j(u) = conj(S_k(u) S_l(u)) for all u. Equivalently
R_ij(v) = R_kl(−v) for all v.

*Proof.* By strength 2, Σ_{P∈N} ψ(u·(α_i + α_j)) = S_i(u) S_j(u). On N, α_i + α_j = −(α_k + α_l), so the same
sum equals Σ_P ψ(−u·(α_k + α_l)) = conj(S_k(u) S_l(u)). The left side is the Fourier transform of R_ij,
the right side that of v ↦ R_kl(−v). ∎

**Lemma 1.2** (cf. [M10, Theorem 3.4]). If p ≠ 3, then Σ_{a∈A_i} a = 0 for each i.

*Proof.* Put σ_i := Σ_{a∈A_i} a. Summing α₁ + ⋯ + α₄ = 0 over the p rows with a fixed i-th entry x gives
p·x + Σ_{j≠i} σ_j = 0, i.e. Σ_{j≠i} σ_j = 0. Adding the four equations, 3 Σ_j σ_j = 0, so Σ_j σ_j = 0 and
σ_i = 0. ∎

Note that Σ_{a∈A} a is invariant under translation of a p-point set A (it changes by p·t = 0).

**Lemma 1.3** (dichotomy). For every u, either |S₁(u)| = ⋯ = |S₄(u)|, or at least three of the S_i(u)
vanish.

*Proof.* If all S_i(u) ≠ 0, Lemma 1.1 gives |S₁||S₂| = |S₃||S₄| and |S₁||S₃| = |S₂||S₄|; multiply to get
|S₁| = |S₄|, and symmetrically. If S₁(u) = 0, then S₃S₄ = S₂S₄ = S₂S₃ = 0, so two of S₂, S₃, S₄ vanish. ∎

### 1.3 Elementary facts on Sidon sets

Let A ⊂ V be a Sidon set with |A| = p.

**(S1)** R_A(v) ∈ {0, 1, 2}, and R_A(v) = 1 exactly for v ∈ 2A := {2a : a ∈ A}. (If a + b = a′ + b′ with
{a, b} ≠ {a′, b′} then a − a′ = b′ − b contradicts the Sidon property; this includes a + b = 2a′ with
a ≠ b.) Hence Σ_v R_A(v)² = p + 2(p² − p) = 2p² − p.

**(S2)** Σ_g Δ_A(g)² = p² + (p² − p) = 2p² − p, so Σ_u ρ_A(u)² = p^d (2p² − p).

**(S3)** A line contains at most m points of A, where m(m − 1) ≤ p − 1 (the m(m − 1) differences are
distinct nonzero multiples of one vector).

**(S4)** If p ≥ 3 there is no c ∈ V with A = c − A. (The involution a ↦ c − a of A has a fixed point a₀ = c/2
since p is odd. Choose a ≠ a₀. Then a − a₀ = (c − a₀) − (c − a) = a₀ − (c − a), and (a, a₀) ≠ (a₀, c − a), contradicting
the Sidon property.)

### 1.4 Where this comes from: nets

A k-net of order n is a set of n² points with k parallel classes of n lines each, two lines of
different classes meeting in one point. For a 4-net of prime order p with classes X₁, …, X₄ let
𝒱 be the F_p-space of 4-tuples (f₁, …, f₄), f_i : X_i → F_p, with Σ_i f_i(ℓ_i(P)) = 0 for every point P
(ℓ_i(P) the line of class i through P); it contains the 3-dimensional space of constant tuples. Then
rank_p(N) = 4p − dim 𝒱 [M10, Theorem 3.1], and d := dim 𝒱 − 3 is dim V₀ in the notation of [M10]. Moorhouse's
conjecture [M91, Conj. 1.1; M10, Conj. 1.3, 3.2] for k = 4 asserts d ≤ 3, with equality iff the net is
Desarguesian.
Choose relations f^(1), …, f^(d) ∈ 𝒱 that are independent modulo constant tuples, and put
a_i(x) := (f_i^(1)(x), …, f_i^(d)(x)) ∈ F_p^d. Then Σ_i a_i(ℓ_i(P)) = 0 for every point P. If every a_i is injective,
the rows (a_i(ℓ_i(P)))_i form a zero-sum orthogonal array on (A₁, …, A₄), A_i := a_i(X_i), and conversely a
zero-sum orthogonal array is a 4-net with d relations (independent modulo constants iff no nonzero u
has all u·A_i constant). Lemma 1.1 is then [M10, Lemma 3.5] and Lemma 1.2 is [M10, Theorem 3.4].
The hypotheses "Sidon" and "homometric" below are restrictions on the net; this note does not
prove that they hold for any class of nets. By Lemma 1.3, homometry is equivalent to: no u has exactly
one nonvanishing S_i(u).

---

## 2. Theorem N

**Theorem N.** Let p ≥ 3 be prime and A ⊂ F_p^d a Sidon set with |A| = p. For ε ∈ {±1}⁴ and c ∈ F_p^d the set

  Z_{ε,c} := {(α₁, α₂, α₃, α₄) ∈ A⁴ : ε₁α₁ + ε₂α₂ + ε₃α₃ + ε₄α₄ = c}

contains no orthogonal array of strength 2 (p² rows, every pair of coordinates a bijection onto A²).

*Proof.* Up to permuting coordinates and replacing (ε, c) by (−ε, −c) there are three sign patterns.
Suppose N ⊂ Z_{ε,c} is an orthogonal array and write S := S_A, ρ := |S|².

*(+ + − −).* As in Lemma 1.1, Σ_{P∈N} ψ(u·(α₁ − α₃)) = ρ(u), and since α₁ − α₃ = c − α₂ + α₄ on N the same sum equals
ψ(u·c) ρ(u). Hence Δ_A(g) = Δ_A(g − c) for all g. If c ≠ 0 this gives Δ_A(c) = Δ_A(0) = p > 1, impossible. So c = 0,
and by (S1) Z = {α₁ + α₂ = α₃ + α₄} = {{α₁, α₂} = {α₃, α₄}}. For α ≠ β the only element of Z with (α₁, α₃) = (α, β) is
(α, β, β, α), so these p² − p rows all lie in N. Their (1, 4)-entries are the p pairs (α, α), each repeated p − 1 ≥ 2
times, contradicting strength 2.

*(+ + + −).* Σ_P ψ(u·(α₁ + α₂)) = S(u)², and α₁ + α₂ = c − α₃ + α₄ gives S(u)² = ψ(u·c) conj(S(u)) S(u). So
S(u) = ψ(u·c) conj(S(u)) whenever S(u) ≠ 0, and trivially when S(u) = 0. The right side is the transform of
c − A, so A = c − A, contradicting (S4).

*(+ + + +).* Now α₁ + α₂ = c − α₃ − α₄ gives S(u)² = ψ(u·c) conj(S(u))², i.e. R_A(v) = R_A(c − v) for all v. By (S1)
the set where R_A = 1 is 2A, so 2A = c − 2A, i.e. A = c/2 − A, contradicting (S4). ∎

**Corollary 2.1** (rigid configurations). Let N be a zero-sum orthogonal array on (A₁, …, A₄), p ≥ 3, with A₁ Sidon.
(i) It is impossible that A_j = ε_j A₁ + t_j for all j (ε_j = ±1).
(ii) ("2 + 2") It is impossible that A₂ = A₁ + t and A₄ = A₃ + t′.

*Proof.* (i) Writing α_j = ε_j β_j + t_j with β_j ∈ A₁ turns N into an orthogonal array inside Z_{ε,c}, c = −Σ t_j.
(ii) For any p-point set X, R_X(w) is odd iff w ∈ 2X: the involution (b, b′) ↦ (b′, b) on the representations
w = b + b′ has a fixed point iff w = 2b for some b ∈ X, and then exactly one. Now R₁₂(v) = R_{A₁}(v − t) and
R₃₄(w) = R_{A₃}(w − t′), so Lemma 1.1 gives R_{A₁}(v − t) = R_{A₃}(−v − t′) for all v. Comparing the sets where the two
sides are odd, 2A₁ + t = −2A₃ − t′, i.e. A₃ = −A₁ − (t + t′)/2. So all four sets are of the form ±A₁ + t_j and (i)
applies. ∎

---

## 3. Lemma D (double nets)

**Lemma D.** Let p ≥ 5 be prime, A₁, …, A₄ ⊂ F_p^d homometric Sidon sets with |A_i| = p, and N a zero-sum
orthogonal array on (A₁, …, A₄). Assume R₁₂, R₁₃, R₁₄ ≤ 2. For a row P = (α₁, …, α₄) ∈ Z and i < j let
r_ij(P) be the number of rows of Z with the same i-th and j-th entries. Then:

(a) U_ij := {P ∈ N : r_ij(P) = 1} has p elements and is a transversal: its rows have pairwise different
  entries in every coordinate.
(b) All six sets U_ij coincide; call the common set U.
(c) |Z| = 2p² − p, every pair (α_i, α_j) occurs in exactly one row of Z if it occurs in a row of U and in
  exactly two rows of Z otherwise, and N′ := (Z ∖ N) ∪ U is again a zero-sum orthogonal array on
  (A₁, …, A₄). Thus Z = N ∪ N′ and N ∩ N′ = U.
(d) For i ≠ j and k ∉ {i, j}, the Latin squares L, L′ : A_i × A_j → A_k defined by N and N′ are orthogonal,
  and they agree exactly on the cells coming from U.

*Proof.* Let Δ be the common difference function and ρ = |S_i|². By Lemma 1.2 all class sums σ_i vanish.

*Step 0: every element of A_i lies in exactly 2p − 1 rows of Z.* For α ∈ A₁ the number of such rows is

  p^{−d} Σ_u ψ(u·α) S₂(u)S₃(u)S₄(u) = p^{−d} Σ_u ψ(u·α) S₂(u) conj(S₁(u)S₂(u)) = p^{−d} Σ_u ρ(u) ψ(u·α) conj(S₁(u))
  = Σ_{a′∈A₁} Δ(a′ − α) = p + (p − 1),

using Lemma 1.1, homometry, and the Sidon property (Δ(a′ − α) = 1 for a′ ≠ α). The other classes are symmetric.
Summing over α gives |Z| = 2p² − p.

*Step 1: fibres.* By Lemma 1.1, R₃₄(−v) = R₁₂(v), R₂₄(−v) = R₁₃(v), R₂₃(−v) = R₁₄(v); so all six R_ij are ≤ 2, and
r_ij(P) = R_kl(−α_i − α_j) = R_ij(α_i + α_j) = r_kl(P) ∈ {1, 2} for P ∈ N (it is ≥ 1 because P itself is counted).

*(a)* Fix α ∈ A₁ and j ∈ {2, 3, 4}. Each row of Z through α contains a pair (α, α_j), and that pair lies in exactly
one row of N through α. Hence Σ_{P∈N, α₁(P)=α} r_1j(P) = 2p − 1. There are p such P and r_1j ∈ {1, 2}, so exactly
one of them has r_1j = 1. Thus U_1j meets each element of A₁ once; by the same argument with class j it meets
each element of A_j once; and since U_1j = U_kl (Step 1) the same holds for classes k and l.

*(b)* Fix α ∈ A₁ and let P_j be the row of U_1j through α (j = 2, 3, 4). Summing the equation Σ α_i = 0 over the
2p − 1 rows of Z through α and grouping these rows by the N-row that shares their (1, j)-pair:

  0 = (2p − 1) α + Σ_{j=2,3,4} Σ_{P∈N, α₁(P)=α} r_1j(P) α_j(P) = −α + Σ_j (2σ_j − α_j(P_j)) = −α − Σ_j α_j(P_j).

So v := (α, α₂(P₂), α₃(P₃), α₄(P₄)) ∈ Z. The row v contains the pair (α, α₂(P₂)), which lies in only one row of Z,
namely P₂; hence v = P₂. Likewise v = P₃ = P₄. So U₁₂ = U₁₃ = U₁₄, and U₃₄ = U₁₂, U₂₄ = U₁₃, U₂₃ = U₁₄.

*(c)* |Z| was computed in Step 0. A pair (α_i, α_j) lies in r_ij(P) rows of Z, where P is the row of N containing it,
and r_ij(P) = 1 iff P ∈ U. If it is 2, exactly one of the two rows is outside N. Hence N′ contains every pair
exactly once.

*(d)* Take (i, j, k, l) = (1, 2, 3, 4); the other cases are identical. For a cell (x, y) not from U let
(x, y, z, w) ∈ N and (x, y, z′, w′) ∈ N′ ∖ U. These rows are different and share (x, y), so z ≠ z′ (z = z′ would force
w = w′), and z − z′ = w′ − w ≠ 0. The map (x, y) ↦ (z, z′) is injective: (z, z′) determines g = z − z′; as A₄ is Sidon,
g determines (w′, w); and (z, w) determines the row of N. Both sides have p² − p elements, so it is a bijection
onto the ordered pairs with z ≠ z′; the p cells from U give the pairs (z, z). ∎

*Remark 3.1.* In net language, N′ is a second 4-net on the same lines, every relation u·a_i of N is a relation of
N′, and Z contains no row outside N ∪ N′. Examples with d = 2 are in §7; there N and N′ can both be Desarguesian.

*Remark 3.2.* Hypothesis R ≤ 2 is automatic if three of the sets are translates of one another (§5).

---

## 4. Arc rigidity

**Lemma A.** Let X, Y be sets with |X| = |Y| = n ≥ 7, and X^(2), Y^(2) their sets of ordered pairs of distinct
elements ("arcs"). Let φ : X^(2) → Y^(2) be a bijection that maps every directed triangle {(a, b), (b, c), (c, a)}
onto a directed triangle. Then there is a bijection σ : X → Y such that either φ(a, b) = (σa, σb) for all arcs, or
φ(a, b) = (σb, σa) for all arcs.

*Proof.* Both sides have the same number of directed triangles, so φ is a bijection on triangles and φ⁻¹ also
preserves them. Call two distinct arcs *adjacent* if they lie in a common directed triangle; (a, b) and (c, d) are
adjacent iff (b = c and d ≠ a) or (d = a and c ≠ b). The neighbours of (a, b) are (b, x) and (x, a), x ∉ {a, b}.
Counting common neighbours of two distinct arcs e = (a, b) and f:

| f | common neighbours |
|---|---|
| (a, c): same tail | the n − 3 arcs (x, a), x ∉ {a, b, c} |
| (c, b): same head | the n − 3 arcs (b, x), x ∉ {a, b, c} |
| (b, c) or (c, a), c ∉ {a, b}: consecutive | 1 (namely (c, a), resp. (b, c)) |
| (b, a): reversed | 0 |
| (c, d) disjoint from {a, b} | 2 (namely (b, c) and (d, a)) |

For n ≥ 7, n − 3 ≥ 4 > 2, so φ preserves the relation ≈ "same tail or same head". Arrange arcs as the
off-diagonal cells of an n × n array (row = tail, column = head); ≈ is "same row or same column", and its
maximal cliques are the rows T_a and the columns H_a (n − 1 ≥ 2 cells each). Two rows are disjoint, two columns
are disjoint, and T_a ∩ H_b = ∅ iff a = b. So three pairwise disjoint maximal cliques are of the same kind, hence
the images φ(T_a) are all rows or all columns.
If φ(T_a) = T_{σa}, then φ(H_b) = H_{τb} and φ(a, b) = (σa, τb); since T_a ∩ H_a = ∅ we get T_{σa} ∩ H_{τa} = ∅, i.e. τ = σ.
If φ(T_a) = H_{σa}, then φ(H_b) = T_{τb}, φ(a, b) = (τb, σa), and again τ = σ. ∎

**Corollary 4.1.** Let p ≥ 7, A₁, …, A₄ ⊂ F_p^d homometric Sidon p-point sets and D := {g ≠ 0 : Δ(g) = 1}. The number
T₃ of ordered triples (g₁, g₂, g₃) ∈ D³ with g₁ + g₂ + g₃ = 0 is at least 2p(p − 1)(p − 2). If T₃ = 2p(p − 1)(p − 2), there
is no zero-sum orthogonal array on (A₁, …, A₄).

*Proof.* Label the arc (a, b) of A_i by a − b ∈ D; this is a bijection from arcs to D. A directed triangle gives 3
labels with sum 0, hence 6 ordered zero-sum triples, and there are p(p − 1)(p − 2)/3 directed triangles. In the
case of equality, zero-sum triples in D are exactly the label sets of directed triangles, in every A_i. The
label-preserving bijection φ_j from arcs of A₁ to arcs of A_j then satisfies Lemma A. In the first case
σa − σb = a − b, so A_j = A₁ + t_j; in the second σb − σa = a − b, so A_j = t_j − A₁. Corollary 2.1(i) finishes. ∎

(The moment curve {(t, t², t³)} ⊂ F_p³ has T₃ minimal for p = 7, 11, 13 by computation; random Sidon sets in F_p³ do
not, so the corollary only removes a thin family.)

---

## 5. Theorem M (three equal classes)

Let k := ord_p(−3) denote the multiplicative order of −3 modulo p.

**Theorem M.** Let p ≥ 5 be prime and A ⊂ F_p^d a Sidon set with |A| = p.

(I) Suppose B ⊂ F_p^d, |B| = p, and there is a zero-sum orthogonal array on (A, A, A, B). Then
  Σ_{a∈A} a = 0, B = −3A, all R_ij ≤ 2 (so Lemma D applies, with U = {(α, α, α, −3α)}), and

  **(b)** A + A = 3A − A as multisets; equivalently S_A(u)² = S_A(3u)·conj(S_A(u)) for all u; equivalently
    A·A = A^(3)·A^(−1) in the group ring Z[F_p^d].

(II) Suppose A satisfies (b). Then:

  **(a)** p ≡ 1 (mod 3). Moreover the 3-subsets of A whose centroid lies in A form a 2-(p, 3, 2) design.
  **(c)** For every u ∈ F_p^d with S_A(u) ≠ 0 there are c ∈ F_p and ε ∈ {±1} such that the numbers
    n_j := #{a ∈ A : u·a = c + j} satisfy
     ε = +1: n_{3j} = n_{−j} = n_j for all j;  ε = −1: n₀ = 1 and e_j := n_j − 1 satisfies e_{3j} = e_{−j} = −e_j.
    Consequently Σ_{a∈A} P(a) = 0 for every polynomial P in d variables of total degree < k.
  **(d)** If k = (p − 1)/2, then A is contained in a 2-dimensional affine subspace.

For nets (§1.4): if three of the embedded classes A_i of a 4-net of prime order p are translates of one
another and Sidon, then after translation the configuration is (A, A, A, −3A), and for the primes in (d) the space
of relations used for the embedding has dimension d ≤ 2 (indeed d = 2 by (S3)), because no nonzero u can be
constant on A and on −3A. The primes p < 130 with p ≡ 1 (mod 3) and k = (p − 1)/2 are
7, 13, 19, 31, 43, 79, 97, 109, 127; the others are 37 (k = 9), 61 (5), 67 (11), 73 (12), 103 (17).
Note p ≡ 1 (mod 3) means −3 is a square mod p, so k divides (p − 1)/2 and (d) is the case of maximal k.

### 5.1 Proof of (I)

Write S := S_A, S_B, ρ := |S|². By Lemma 1.1 with (i, j) = (1, 2): S² = conj(S)·conj(S_B). So |S_B(u)| = |S(u)| whenever
S(u) ≠ 0. By Parseval Σ_u |S_B|² = p^{d+1} = Σ_u |S|², and the terms with S(u) ≠ 0 already agree, so S_B(u) = 0
whenever S(u) = 0. Hence A, A, A, B are homometric and B is Sidon. By Lemma 1.2, Σ_A a = Σ_B b = 0.

By (S1) R₁₂ = R₁₃ = R_A ≤ 2 and R₁₄ (v) = R₂₃(−v) = R_A(−v) ≤ 2, so Lemma D applies. By (S1), r₃₄(P) = R_A(α₁ + α₂) equals 1
iff α₁ = α₂; so U = U₃₄ = {P ∈ N : α₁ = α₂}, and likewise U = U₂₄ = {α₁ = α₃}. Hence the p rows of U are
(α, α, α, −3α), α ∈ A; in particular −3A ⊂ B, so B = −3A. Then S_B(u) = conj(S(3u)), and the first identity reads
S(u)² = conj(S(u))·S(3u). This is the Fourier transform of the multiset identity A + A = 3A − A. ∎

### 5.2 Proof of (a)

Assume (b) and let Z := {(α₁, α₂, α₃, m) ∈ A⁴ : α₁ + α₂ + α₃ = 3m}. Counting by v = α₁ + α₂ = 3m − α₃,
|Z| = Σ_v R_A(v) R_{3A−A}(v) = Σ_v R_A(v)² = 2p² − p by (S1). The rows of Z with α₁ = α₂ = α correspond to
representations 2α = 3m − α₃, whose number is R_{3A−A}(2α) = R_A(2α) = 1; so (α, α, α, α) is the only one. Z is
invariant under permutations of the first three coordinates, so every row outside the diagonal
U := {(α, α, α, α)} has α₁, α₂, α₃ pairwise distinct, and the symmetric group S₃ acts freely on Z ∖ U. Thus
6 divides |Z ∖ U| = 2p(p − 1), so 3 | p − 1.
Let 𝒯 be the set of 3-subsets {α₁, α₂, α₃} of A with centroid m ∈ A; |𝒯| = p(p − 1)/3. A pair {α₁, α₂}, α₁ ≠ α₂, lies in
R_{3A−A}(α₁ + α₂) = R_A(α₁ + α₂) = 2 rows of Z with these first two coordinates, i.e. in 2 blocks. (Also m ∉ {α₁, α₂, α₃}:
m = α₁ would give α₂ + α₃ = 2α₁, contradicting (S1).) ∎

### 5.3 The Galois lemma

For t ∈ F_p^* let σ_t be the automorphism ζ ↦ ζ^t of Q(ζ); σ_t(S(u)) = S(tu), and σ_{−1} is complex conjugation.
Let H := ⟨3, −1⟩ ⊂ F_p^*.

**Lemma 5.1.** Assume (b) and let s := S(u) ≠ 0. Then there are c ∈ F_p and ε ∈ {±1} such that R := ζ^{−c} s
satisfies σ₃(R) = εR and conj(R) = εR.

*Proof.* (b) says s² = σ₃(s)·σ_{−1}(s) in the Dedekind domain Z[ζ]; applying σ_t, the same holds for every
conjugate σ_t(s) = S(tu), all of which are nonzero. In particular |S(3tu)| = |S(tu)| for all t.

*Valuations.* For a nonzero prime ideal 𝔓 of Z[ζ] put f(𝔓) := v_𝔓(s) ≥ 0. Since v_𝔓(σ(s)) = v_{σ⁻¹𝔓}(s), the
identity gives

  2 f(𝔓) = f(σ₃⁻¹𝔓) + f(σ_{−1}𝔓)  for every 𝔓.

Fix 𝔓 and let 𝒪 be its orbit under the finite group {σ_h : h ∈ H}. Let 𝔔 ∈ 𝒪 be a point where f restricted to 𝒪 is
maximal. Then f(σ₃⁻¹𝔔) and f(σ_{−1}𝔔) are ≤ f(𝔔) and average to f(𝔔), so both equal f(𝔔). Hence the set of
maximum points in 𝒪 is closed under σ₃⁻¹ and σ_{−1}; these generate the group, so the set is all of 𝒪. Thus f is
constant on H-orbits, i.e. the ideals (σ_h(s)) and (s) are equal for every h ∈ H.

*Units.* For h ∈ H, η_h := σ_h(s)/s is therefore a unit of Z[ζ]. Its conjugates are σ_t(η_h) = S(htu)/S(tu), of
absolute value 1 (for h = 3 shown above, for h = −1 trivially, hence for all of H). By Kronecker's theorem [K]
η_h is a root of unity, and the roots of unity in Q(ζ) are ±ζ^j.

*Normalisation.* Write conj(s) = ε′ζ^j s and choose c with 2c ≡ −j (mod p). Then R := ζ^{−c}s satisfies
conj(R) = ζ^{c} ε′ ζ^{j} s = ε′ ζ^{2c+j} R = ε′R. Write σ₃(R) = ε″ζ^e R. Since s = ζ^c R, the identity
s² = σ₃(s) conj(s) reads ζ^{2c}R² = ζ^{3c}σ₃(R)·ζ^{−c}conj(R), i.e. R² = σ₃(R) conj(R) = ε′ε″ζ^e R². Hence ζ^e = ε′ε″ = ±1; as
p is odd, ζ^e = 1 and ε′ = ε″ =: ε. ∎

### 5.4 Proof of (c)

Recall that Σ_j b_j ζ^j = 0 with b_j ∈ Q (j ∈ F_p) iff all b_j are equal. Let u, s, c, ε, R be as in Lemma 5.1, so
R = Σ_j n_j ζ^j with n_j as in (c), Σ_j n_j = p.

ε = +1: σ₃(R) − R = Σ_j (n_{j/3} − n_j) ζ^j = 0, so n_{j/3} − n_j is a constant, whose sum over j is 0; hence n_{3j} = n_j.
Likewise n_{−j} = n_j.
ε = −1: σ₃(R) + R = Σ_j (n_{j/3} + n_j) ζ^j = 0, so n_{j/3} + n_j is a constant κ with pκ = 2p, κ = 2. So n₀ = 1 and
e_{3j} = −e_j; likewise e_{−j} = −e_j.

*Moments.* For 0 ≤ r ≤ p − 2 let μ_r := Σ_j n_j j^r = Σ_{a∈A} (u·a − c)^r ∈ F_p; μ₀ = p = 0. Let 1 ≤ r ≤ p − 2.
If ε = +1: μ_r = Σ_j n_{3j} (3j)^r = 3^r μ_r and μ_r = (−1)^r μ_r. So μ_r ≠ 0 forces 3^r = (−1)^r = 1.
If ε = −1: Σ_j j^r = 0 (as r is not a multiple of p − 1), so μ_r = Σ_j e_j j^r, and substituting j ↦ 3j, j ↦ −j gives
μ_r = −3^r μ_r = −(−1)^r μ_r. So μ_r ≠ 0 forces 3^r = (−1)^r = −1.
In both cases μ_r ≠ 0 implies (−3)^r = 1, i.e. k | r. If S(u) = 0, then all n_j = 1 (for any c) and μ_r = Σ_j j^r = 0 for
0 ≤ r ≤ p − 2. So for every u there is c with μ_r = 0 for all 0 ≤ r < k, and expanding
(u·a)^r = ((u·a − c) + c)^r gives

  F_r(u) := Σ_{a∈A} (u·a)^r = 0 for all u ∈ F_p^d and 0 ≤ r < k.

F_r(u) = Σ_{|e|=r} (r!/e!) M_e u^e with M_e := Σ_{a∈A} a^e (multi-index notation). This polynomial has degree
r ≤ p − 1 in each variable and vanishes on F_p^d, so it is the zero polynomial; r!/e! is invertible mod p; hence
M_e = 0 for all |e| = r, 1 ≤ r < k (and M₀ = p = 0). ∎

### 5.5 The covering lemma

**Lemma C.** Let p ≥ 13 and let A ⊂ F_p^d be a Sidon set with |A| = p not contained in a 2-dimensional affine
subspace. Then there are a₀ ∈ A and at most (p − 3)/2 affine hyperplanes, none containing a₀, whose union
contains A ∖ {a₀}.

*Proof.* We use repeatedly that an affine subspace not containing a₀ lies in a hyperplane not containing a₀.
Let m* be the largest integer with m*(m* − 1) ≤ p − 1; by (S3) every line contains at most m* points of A, and
m* − 1 ≤ (p − 7)/2 because p ≥ 13 (this is equivalent to p² − 16p + 39 ≥ 0).
Choose affinely independent a₀, b₁, b₂, b₃ ∈ A and let R := A ∖ {a₀, b₁, b₂, b₃}, |R| = p − 4.

*Case (i): R contains three points whose affine hull does not contain a₀.* Call them T₂; put T₁ := {b₁, b₂, b₃},
whose affine hull also misses a₀. Take one hyperplane for T₁ and one for T₂. The remaining p − 7 points (an even
number) are partitioned by the lines through a₀; every part has at most m* − 1 ≤ (p − 7)/2 points. List the
points part by part as x₁, …, x_{2h}, h = (p − 7)/2, and pair x_i with x_{i+h}: the two points of a pair lie in
different parts, so the line through them misses a₀ and lies in a hyperplane missing a₀. Total: 2 + (p − 7)/2
hyperplanes.

*Case (ii): every three points of R have a₀ in their affine hull.* As |R| = p − 4 > m* − 1, R is not contained in a
line through a₀; choose b, b′ ∈ R not collinear with a₀ and let Π be the plane through a₀, b, b′. For any other
c ∈ R, the points b, b′, c are not collinear (else their hull, the line bb′, would contain a₀), so their hull is a plane
containing a₀, b, b′, i.e. Π. Thus R ∪ {a₀} ⊂ Π. As A ⊄ Π, some b_i ∉ Π. Take b_i as the new base point: one
hyperplane containing Π and missing b_i, and one hyperplane for each of the other two b_j. Total ≤ 3 ≤ (p − 3)/2. ∎

### 5.6 Proof of (d)

Assume (b) and k = (p − 1)/2; by (a), p ≡ 1 (mod 3), so p = 7 or p ≥ 13.

*p ≥ 13.* If A is not contained in an affine plane, take a₀ and affine forms λ₁, …, λ_h (h ≤ (p − 3)/2) from Lemma C
with λ_i(a₀) ≠ 0 and every a ∈ A ∖ {a₀} a zero of some λ_i. Then P := λ₁⋯λ_h has degree h < k and
Σ_{a∈A} P(a) = P(a₀) ≠ 0, contradicting (c).

*p ≡ 3 (mod 4), in particular p = 7.* Replacing F_p^d by the direction space of the affine hull of A (and
translating; (b) and the Sidon property are unaffected) we may assume that A affinely spans F_p^d, so u·a is
nonconstant on A for every u ≠ 0. Here ⟨−3⟩ is the group of squares and −1 is a non-square, so H = F_p^*.
Let u ≠ 0 with S(u) ≠ 0. In the case ε = +1 of (c), n_j is constant on j ≠ 0, say n′, with n₀ + (p − 1)n′ = p; n′ = 1
gives S(u) = 0 and n′ = 0 gives u·a constant, both excluded. So ε = −1, and e_{hj} = χ(h) e_j for the unique
character χ of F_p^* with χ(3) = χ(−1) = −1, which is the quadratic character; thus n_j = 1 + e₁χ(j), e₁ = ±1, S(u) is ±ζ^c
times the quadratic Gauss sum, and ρ(u) = p. So ρ(u) ∈ {0, p} for all u ≠ 0. Let n be the number of u with ρ(u) = p.
Then Σ_u ρ = p² + pn = p^{d+1} and, by (S2), Σ_u ρ² = p⁴ + p²n = p^d(2p² − p). Eliminating n: p⁴ − p³ = p^{d+2} − p^{d+1}, so
d = 2. ∎

### 5.7 Remarks

1. *Sharpness of (c).* For p ≡ 1 (mod 3) the parabola A = {(t, t²)} is Sidon and satisfies (b) (compare Gauss
   sums: S(u)² and S(3u) conj(S(u)) differ by the factor χ(−3) = 1). Its moment Σ_t (t²)^{(p−1)/2} = −1 is nonzero in
   degree (p − 1)/2. For p = 13 and p = 19 the array Z for the parabola contains orthogonal arrays that are 4-nets
   with a 2-dimensional relation space and no cyclic 3-subnet, besides two Desarguesian nets (§7).
2. *What (d) does not cover.* For k ≤ (p − 1)/4 (p = 37, 61, 67, 73, 103, …) the statement "A lies in a plane" is
   not proved. (c) still gives vanishing of all moments of degree < k, and the degree argument shows that
   A ∖ {a₀} cannot be covered by fewer than k hyperplanes missing a₀.
3. *Dependence on the array.* Parts (a), (c), (d) use only the multiset identity (b) and the Sidon property; the
   orthogonal array enters only through (I).
4. The sets with A = −A = 3A (unions of ⟨3, −1⟩-orbits of scalars acting on vectors) satisfy (b) and the
   conclusion of Lemma 5.1 without being Sidon; so the Sidon property is essential in (d).

---

## 6. Structure of double nets

Assume the hypotheses and notation of Lemma D, and write rows of Z as (α₁, α₂, α₃, α₄).

**6.1 Blocks.** Fix the partition 12|34. For each of the (p² − p)/2 values v with R₁₂(v) = 2 let (x, y), (x′, y′) be the
two pairs in A₁ × A₂ with sum v, and (z, w), (z*, w*) the two pairs in A₃ × A₄ with sum −v (Lemma 1.1). The four
rows {(x, y), (x′, y′)} × {(z, w), (z*, w*)} form a *block*; Z ∖ U is the disjoint union of the blocks (the p values with
R₁₂(v) = 1 give U). Since N contains each (1, 2)-pair and each (3, 4)-pair once, N meets every block in a diagonal
and N′ in the other diagonal. Here x ≠ x′, y ≠ y′, z ≠ z*, w ≠ w* (e.g. x = x′ forces y = y′).
The same holds for 13|24 and 14|23.

**6.2 Involutions.** For a pair {i, j} let ι_ij : Z ∖ U → Z ∖ U send a row to the other row with the same i-th and
j-th entries. These six fixed-point-free involutions depend only on (A₁, …, A₄); each interchanges N ∖ U and N′ ∖ U;
ι₁₂ and ι₃₄ commute, and ι₁₂ι₃₄ maps a row of N to the row of N in the same block, which differs from it in all
four entries by (g, −g, g′, −g′) with g, g′ ≠ 0.

**6.3 The graph Θ.** Let Θ be the graph on Z ∖ U in which two rows are adjacent iff they agree in two entries.
Θ is 6-regular (the six ι_ij(P) are distinct: two rows agreeing in three entries are equal). The orthogonal arrays
contained in Z are exactly the sets U ∪ C with C a colour class of a proper 2-colouring of Θ: such an array must
contain U, and must contain exactly one endpoint of every edge. In particular, if Θ is connected, N and N′ are
the only orthogonal arrays in Z.

**6.4 Orientation.** Let D be the common set of nonzero differences and label the arc (a, b) of A_i by a − b. A
zero-sum triple {g₁, g₂, g₃} ⊂ D is a *triangle in class i* if its three arcs form a directed 3-cycle; the cycle
induces a cyclic order on the triple. Then, for i ≠ j: R_ij ≤ 2 holds iff every zero-sum triple that is a triangle
both in class i and in class j gets the same cyclic order from both.
*Proof.* Three distinct cells (z_m, w_m) ∈ A_i × A_j, m = 1, 2, 3, have the same sum iff z₁ − z₂ = w₂ − w₁ =: g₃,
z₂ − z₃ = w₃ − w₂ =: g₁, z₃ − z₁ = w₁ − w₃ =: g₂. In class i the arcs are (z₁, z₂), (z₂, z₃), (z₃, z₁), a 3-cycle with
cyclic order (g₃, g₁, g₂); in class j they are (w₂, w₁), (w₃, w₂), (w₁, w₃), the 3-cycle w₂ → w₁ → w₃ → w₂ with cyclic order
(g₃, g₂, g₁). Conversely two triangles with opposite cyclic orders give three such cells. ∎

**6.5 An alternating tensor.** For any zero-sum orthogonal array N on (A₁, …, A₄) with p ≠ 3, the tensor

  τ := Σ_{P∈N} α₁ ⊗ α₂ ⊗ α₃ ∈ V ⊗ V ⊗ V

is alternating, i.e. τ ∈ Λ³V. (So τ = 0 if d ≤ 2.)
*Proof.* For classes i, j, k put τ_ijk := Σ_P α_i ⊗ α_j ⊗ α_k. If two indices coincide, strength 2 and Lemma 1.2 give 0,
e.g. τ_iik = (Σ_{a∈A_i} a ⊗ a) ⊗ σ_k = 0 after reordering factors. Inserting Σ_i α_i = 0 in the third factor of
Σ_P α₁ ⊗ α₂ ⊗ (·) gives τ₁₂₃ + τ₁₂₄ = 0, and similarly in any position: replacing one index by the class that is not
present changes the sign (the two terms with a repeated index vanish). The five replacements
(1, 2, 3) → (1, 2, 4) → (3, 2, 4) → (3, 1, 4) → (2, 1, 4) → (2, 1, 3) give τ₂₁₃ = −τ₁₂₃, and τ₂₁₃ is τ₁₂₃ with the first two tensor
factors interchanged. The same argument applies to the other transpositions of factors; as p is odd, τ is
alternating. ∎
(For the Desarguesian nets found in §7, τ = 0. No use of τ is made in this note.)

---

## 7. Numerical checks

Independent scripts (Python, single thread; `enum7.py` takes about 8 minutes, the others under a few minutes), in `code/independent/sidon-sets/` with their outputs (`*.out`): `check_m.py` (takes `twoplane13.json` as its argument), `enum7.py`, `cover.py`, `t3.py`.

* Parabola {(t, t²)}, p = 5, 7, 11, 13, 17, 19, 31, 37: identity (b) holds exactly for p ≡ 1 (mod 3); the first nonzero
  moment is in degree (p − 1)/2; every u ≠ 0 is of type ε = +1 (p = 13, 37), ε = −1 (p = 7, 19, 31), or S(u) = 0.
* (A, A, A, −3A) with A the parabola, p = 7, 13, 19: |Z| = 2p² − p, all R ≤ 2, |U| = p, Θ is 6-regular and bipartite with
  1, 2, 3 components. All orthogonal arrays in Z were listed: p = 7: one pair {N, N′}, both Desarguesian;
  p = 13: additionally a pair with (dim of relations mod constants, number of cyclic 3-subnets) = (2, 0);
  p = 19: additionally three such pairs. For every pair, Lemma D (c), (d), the block structure 6.1 and the
  alternating property 6.5 were verified. For p = 11, Z contains only the diagonal.
* A 4-net of order 13 with no cyclic 3-subnet and a 2-dimensional relation space (169 points, from an earlier
  computation): the four embedded classes are Sidon, three coincide and the fourth is −3 times them; (b) and (c)
  hold with first nonzero moment in degree 6 = ord₁₃(−3).
* p = 7, exhaustive: all Sidon 7-point sets in F₇^e containing 0, e₁, …, e_e (every 7-point set of affine
  dimension e is affinely equivalent to one of these). Their numbers for e = 2, 3, 4, 5, 6 are
  5, 3462920, 2675700, 16696, 1. The identity (b) holds for all 5 sets with e = 2 and for none with e ≥ 3,
  as (d) predicts for p = 7.
* Lemma C: for random Sidon p-point sets spanning F_p³ (p = 13, 19, 31; 300, 60, 10 samples) the construction of the
  proof produced exactly (p − 3)/2 hyperplanes and the product polynomial was verified pointwise.

---

## 8. Related work

* The identities of Lemma 1.1 and the dichotomy of Lemma 1.3 are Moorhouse's [M10, Lemma 3.5]; Lemma 1.2 is
  [M10, Theorem 3.4]. Moorhouse uses them when the net has a cyclic 3-subnet [M10, Theorems 3.7–3.9] and remarks
  that one may compare the factorisations of these expressions (or of the principal ideals they generate) in Z[ζ].
  Lemma 5.1 carries out such a comparison in the special case S² = σ₃(S)·conj(S); the argument is of the same kind
  as the proofs of multiplier theorems for difference sets [BJL, Ch. VI; P; L] (ideal equality from valuations,
  then Kronecker's theorem [K]). We did not find the Sidon hypothesis, Theorem N, Lemma D or Theorem M in the
  literature on nets.
* The graph {(x, f(x))} of a planar function f : F_p → F_p is a p-point Sidon set in F_p², and planar functions over
  F_p are quadratic polynomials (Gluck [G], Hiramine [H], Rónyai–Szőnyi [RS]); so such a Sidon set is a parabola.
  Whether every p-point Sidon set in F_p² is of this kind is an open problem (Cilleruelo, Problem 3 in [CRS];
  see also [EM, §5] and [AB]). The results above do not depend on it. For p = 7 the enumeration in §7 confirms it.
* Lemma A is a statement about the graph whose vertices are the arcs of the complete digraph, adjacent when
  consecutive but not opposite; this is the underlying graph of the line digraph of the complete digraph with
  the digons removed. Compare Villar [V] on recovering a digraph from the underlying graph of its line digraph,
  and Harary–Norman [HN]. We did not find the exact statement, and the proof above is self-contained.
* The counterexample of Howard and Myrvold to Moorhouse's conjecture has order 10; none is known for prime order.

## References

[AB] M. Afifurrahman, A. Barra, Determining Sidon polynomials on Sidon sets over F_q × F_q, J. Algebra Comb. Discrete Struct. Appl. 11 (2024), no. 3, 175–187; arXiv:2111.08886.
[BJL] T. Beth, D. Jungnickel, H. Lenz, Design Theory, 2nd ed., Vol. I, Encyclopedia Math. Appl. 69, Cambridge Univ. Press, 1999.
[CRS] P. Candela, J. Rué, O. Serra, Memorial to Javier Cilleruelo: a problem list, Integers 18 (2018), #A28.
[EM] S. Eberhard, F. Manners, The apparent structure of dense Sidon sets, Electron. J. Combin. 30 (2023), no. 1, #P1.33; arXiv:2107.05744.
[G] D. Gluck, A note on permutation polynomials and finite geometries, Discrete Math. 80 (1990), no. 1, 97–100.
[H] Y. Hiramine, A conjecture on affine planes of prime order, J. Combin. Theory Ser. A 52 (1989), no. 1, 44–50.
[HN] F. Harary, R. Z. Norman, Some properties of line digraphs, Rend. Circ. Mat. Palermo (2) 9 (1960), 161–168.
[K] L. Kronecker, Zwei Sätze über Gleichungen mit ganzzahligen Coefficienten, J. reine angew. Math. 53 (1857), 173–175.
[L] E. S. Lander, Symmetric Designs: An Algebraic Approach, London Math. Soc. Lecture Note Ser. 74, Cambridge Univ. Press, 1983.
[M91] G. E. Moorhouse, Bruck nets, codes, and characters of loops, Des. Codes Cryptogr. 1 (1991), no. 1, 7–29.
[M10] G. E. Moorhouse, Codes of nets and projective planes, in: Error-Correcting Codes, Finite Geometries and Cryptography, Contemp. Math. 523, Amer. Math. Soc., 2010, 207–216.
[P] A. Pott, Finite Geometry and Character Theory, Lecture Notes in Math. 1601, Springer, 1995.
[RS] L. Rónyai, T. Szőnyi, Planar functions over finite fields, Combinatorica 9 (1989), no. 3, 315–320.
[V] J. L. Villar, The underlying graph of a line digraph, Discrete Appl. Math. 37/38 (1992), 525–538.
