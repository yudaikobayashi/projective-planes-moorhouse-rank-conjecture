# Zero-sum orthogonal arrays on sets that are not Sidon

This note continues "Sidon sets and 4-nets of prime order: three obstructions" (cited as [SN]) and uses its
notation. All results of [SN] assume that the four embedded classes are Sidon sets. Here that assumption is
dropped. Nothing here settles the case k = 4 of Moorhouse's conjecture [M91, M10].

Throughout, p is an odd prime, V = F_p^d, ψ(x) = ζ^x with ζ = e^{2πi/p}.

* **Lemma Q** (§1). For every 4-net of prime order p ≠ 3 the space of relations is totally isotropic:
  Σ_i Σ_x f_i(x) g_i(x) = 0 for any two relations f, g.
* **Theorem Z** (§2). Counting identities for arbitrary difference functions: the size of Z, the number of
  rows of Z through a line, and the block structure of Z.
* **Theorem B** (§3). If the configuration is homometric and one of the six sum functions R_ij has all fibres
  of size ≤ 2, then the four maps are injective and the four sets are Sidon. So the hypothesis "Sidon" in
  Lemma D of [SN] is redundant, and every homometric configuration that is not Sidon has a fibre of size ≥ 3
  in each R_ij.
* **Theorem R** (§4). Rigid type (all four sets of the form ±A + t) for an arbitrary p-point set A that is not
  a line: the array can be moved into Z₀ = {a + b = c + e}, and then Σ_A a = 0, Σ_A a ⊗ a = 0, no nonzero
  difference of A occurs exactly once, and every point x of A has at most two partners y such that the
  difference x − y occurs exactly twice or the sum x + y has only the two trivial representations.
  Consequences: Theorem N of [SN] holds for all sets with Δ ≤ 2; a rigid configuration has |Z| ≥ 4p² − 5p;
  for p ≤ 7 the rigid type does not occur.

§5 records the numerical checks, §6 what is not proved, §7 related work.

Names: the statements of this note are called Lemma Q, Theorem Z, Theorem B, Theorem R (with corollaries
B1, R1–R3, Proposition B2, Remarks R.1–R.4); the lemmas and theorems of [SN] are always cited as [SN, …].

---

## 1. Setting

### 1.1 Arrays with maps

X₁, …, X₄ are sets with p elements ("lines of the four classes"), and N ⊂ X₁ × X₂ × X₃ × X₄ is an
**orthogonal array**: p² rows, and for i < j the projection N → X_i × X_j is a bijection. Let a_i : X_i → V be
maps with

  a₁(x₁) + a₂(x₂) + a₃(x₃) + a₄(x₄) = 0 for every row (x₁, x₂, x₃, x₄) ∈ N.

The maps need not be injective. (For a 4-net with classes X_i and d relations f^(1), …, f^(d), take
a_i(x) := (f_i^(1)(x), …, f_i^(d)(x)), as in [SN, §1.4].) Put

* Z := {(x₁, …, x₄) ∈ X₁ × ⋯ × X₄ : Σ a_i(x_i) = 0} ⊇ N;
* S_i(u) := Σ_{x∈X_i} ψ(u·a_i(x));
* Δ_i(g) := #{(x, x′) ∈ X_i² : a_i(x) − a_i(x′) = g}. So Δ_i(g) = Δ_i(−g), Σ_g Δ_i(g) = p², |S_i|² is the Fourier
  transform of Δ_i, and K_i := Δ_i(0) ≥ p with K_i = p iff a_i is injective; if a_i is not injective, K_i ≥ p + 2;
* R_ij(v) := #{(x, y) ∈ X_i × X_j : a_i(x) + a_j(y) = v} for i ≠ j; R_ij = R_ji;
* for a row P = (x₁, …, x₄) ∈ Z and i ≠ j: r_ij(P) := the number of rows of Z with the same i-th and j-th
  entries as P.

All of these count elements of the sets X_i (so values of a_i are counted with multiplicity). When a_i is
injective we identify X_i with A_i := a_i(X_i) ⊂ V; then the definitions agree with those of [SN, §1.1].

The configuration is **homometric** if Δ_i does not depend on i; then Δ := Δ_i and K := Δ(0). It is **Sidon** if
every a_i is injective and Δ_i(g) ≤ 1 for all g ≠ 0 and all i.

### 1.2 Facts from [SN] that hold for maps

Let {i, j, k, l} = {1, 2, 3, 4}. The proofs in [SN, §1.2] use only strength 2 and the zero-sum property, never
injectivity, so they hold in the present setting:

* [SN, Lemma 1.1] (= [M10, Lemma 3.5]): S_i S_j = conj(S_k S_l), i.e. R_ij(v) = R_kl(−v) for all v.
* [SN, Lemma 1.2] (= [M10, Theorem 3.4]): if p ≠ 3, then σ_i := Σ_{x∈X_i} a_i(x) = 0 for each i.
* [SN, Lemma 1.3]: for every u, either |S₁(u)| = ⋯ = |S₄(u)| or at least three of the S_i(u) vanish. Hence the
  configuration is homometric iff no u has exactly one nonvanishing S_i(u).

Homometry is a hypothesis in §§2–3; this note does not prove it for any class of nets.

**The numbers r_ij.** Let P = (x₁, …, x₄) ∈ Z and v := a_i(x_i) + a_j(x_j). A row of Z with the same i-th and j-th
entries is given by a pair (y_k, y_l) with a_k(y_k) + a_l(y_l) = −v, so by [SN, Lemma 1.1]

  r_ij(P) = R_kl(−v) = R_ij(v) = r_kl(P).  (1.1)

### 1.3 Second moments

**Lemma Q.** Let p ≠ 3. Then Σ_{i=1}^{4} Σ_{x∈X_i} a_i(x) ⊗ a_i(x) = 0, i.e. Σ_i Σ_{x∈X_i} (u·a_i(x))(u′·a_i(x)) = 0 for
all u, u′ ∈ V. In net language: for any two relations f, g of a 4-net of prime order p ≠ 3,
Σ_i Σ_{x∈X_i} f_i(x) g_i(x) = 0.

*Proof.* Choose integer vectors ã_i(x) ∈ Z^d that reduce to a_i(x) modulo p, and put σ̃_i := Σ_x ã_i(x),
Q̃_i := Σ_x ã_i(x) ⊗ ã_i(x). For every row of N the vector w := Σ_i ã_i(x_i) lies in pZ^d, so every entry of w ⊗ w is
divisible by p². Sum w ⊗ w over the p² rows. Every x ∈ X_i lies in p rows, so the terms ã_i ⊗ ã_i give p·Q̃_i. By
strength 2, for i ≠ j the terms ã_i ⊗ ã_j give σ̃_i ⊗ σ̃_j, and σ̃_i ≡ 0 (mod p) by [SN, Lemma 1.2], so
σ̃_i ⊗ σ̃_j ≡ 0 (mod p²). Hence p·Σ_i Q̃_i ≡ 0 (mod p²), i.e. Σ_i Q̃_i ≡ 0 (mod p). For two relations f, g apply this
to a_i := (f_i, g_i) and read off the mixed entry. (A constant tuple is a relation and is covered:
its class sums are p·c_i = 0.) ∎

The same proof works for k-nets of order p whenever p does not divide k − 1.

*Remarks.* (1) The form is the standard dot product on F_p^{4p} (coordinates = the 4p lines). If M is the
4p × p² incidence matrix (lines × points), the relations are the vectors f with fᵀM = 0, and the proof is the
computation of f̃ᵀ M Mᵀ g̃ modulo p² for integer lifts f̃, g̃, with M Mᵀ = p·I + J − (the block matrix with four
blocks J_p). Equivalently: the F_p-span of the columns of M (the code of length 4p spanned by the points)
contains its dual.
(2) The hypothesis p ≠ 3 (for k-nets: p ∤ k − 1) is needed. For the 4-net {(x, y, x + y, x − y)} of order 3 (the
affine plane), q := (t², t², t², t²) is a relation, because x² + y² + (x + y)² + (x − y)² = 3x² + 3y² = 0; its class sums are
0 + 1 + 1 = 2 ≠ 0 and Σ_i Σ_t q_i(t)² = 4·2 ≠ 0. The affine planes of order p ≤ 13 (k = p + 1) fail as well (§5.5).
(3) More generally the proof gives: for a k-net of order n and a prime p that divides n exactly once and does
not divide k − 1, the space of F_p-relations is totally isotropic (every line lies on n points, the class
sums vanish as in [SN, Lemma 1.2], and n·Σ_i Q̃_i ≡ 0 (mod p²) gives Σ_i Q̃_i ≡ 0 (mod p)).

---

## 2. Theorem Z: counting for arbitrary Δ

**Theorem Z.** Let (N; a₁, …, a₄) be as in §1.1 (homometry is not assumed unless stated).

(Z1) For all i ≠ j: |Z| = Σ_v R_ij(v)² = Σ_{g∈V} Δ_i(g) Δ_j(g). In the homometric case |Z| = K² + Σ_{g≠0} Δ(g)².

(Z2) For x ∈ X_i let ℓ_i(x) be the number of rows of Z with i-th entry x. Then for every j ≠ i

  ℓ_i(x) = Σ_{y∈X_j} R_ij(a_i(x) + a_j(y)) = Σ_{x′∈X_i} Δ_j(a_i(x′) − a_i(x)).

 In the homometric case every term of the last sum is ≥ 1 and the terms with a_i(x′) = a_i(x) are equal to K;
 so ℓ_i(x) ≥ K + p − 1, and if a_i is injective, ℓ_i(x) = p + Σ_{a′∈A_i, a′≠x} Δ(a′ − x).

(Z3) For i ≠ j: Σ_{P∈N} (r_ij(P) − 2) = Σ_v R_ij(v)(R_ij(v) − 2) = |Z| − 2p². In the homometric case this equals
 K² − K − p² + Σ_{g≠0} Δ(g)(Δ(g) − 1).

(Z4) (blocks) Fix a partition ij|kl. For v ∈ V let F_ij(v) := {(x, y) ∈ X_i × X_j : a_i(x) + a_j(y) = v}. Then Z is the
 disjoint union of the "blocks" F_ij(v) × F_kl(−v), |F_ij(v)| = |F_kl(−v)| = R_ij(v), and N meets every block in the
 graph of a bijection F_ij(v) → F_kl(−v). The rows of Z ∖ N correspond bijectively to the ordered pairs (P, P′) of
 distinct rows of N in the same block (take the (i, j)-entries of P and the (k, l)-entries of P′).

(Z5) (difference matrix) For g, g′ ∈ V let M(g, g′) be the number of ordered pairs (P, P′) ∈ N²,
 P = (x, y, z, w), P′ = (x′, y′, z′, w′), with a₁(x′) − a₁(x) = g = a₂(y) − a₂(y′) and a₃(z′) − a₃(z) = g′ = a₄(w) − a₄(w′).
 Then Σ_{g′} M(g, g′) = Δ₁(g) Δ₂(g), Σ_g M(g, g′) = Δ₃(g′) Δ₄(g′), and M(g, g′) ≤ min(Δ₁(g) Δ₃(g′), Δ₂(g) Δ₄(g′)).

*Proof.* (Z1) Grouping the rows of Z by v = a_i(x_i) + a_j(x_j) gives |Z| = Σ_v R_ij(v) R_kl(−v) = Σ_v R_ij(v)² by
[SN, Lemma 1.1]. The last sum counts the quadruples (x, y, x′, y′) ∈ (X_i × X_j)² with a_i(x) + a_j(y) = a_i(x′) + a_j(y′),
i.e. a_i(x) − a_i(x′) = a_j(y′) − a_j(y) =: g; for each g there are Δ_i(g) Δ_j(g) of them.

(Z2) A row of Z through x is given by y ∈ X_j and a pair (z, w) ∈ X_k × X_l with a_k(z) + a_l(w) = −(a_i(x) + a_j(y)); by
(1.1) the number of such pairs is R_ij(a_i(x) + a_j(y)). This is the first equality. Next, Σ_y R_ij(a_i(x) + a_j(y))
counts the triples (y, x′, y′) with a_i(x′) + a_j(y′) = a_i(x) + a_j(y), i.e. a_j(y) − a_j(y′) = a_i(x′) − a_i(x); for fixed x′
there are Δ_j(a_i(x′) − a_i(x)) pairs (y, y′). In the homometric case Δ_j = Δ_i, and Δ_i(a_i(x′) − a_i(x)) ≥ 1 because the
pair (x′, x) is counted; it is K if a_i(x′) = a_i(x).

(Z3) N contains every pair (x, y) ∈ X_i × X_j exactly once and r_ij depends only on that pair, so by (1.1)
Σ_{P∈N} r_ij(P) = Σ_{(x,y)} R_ij(a_i(x) + a_j(y)) = Σ_v R_ij(v)² = |Z|. Also |N| = Σ_v R_ij(v) = p². In the homometric case
Σ_{g≠0} Δ(g) = p² − K, so |Z| − 2p² = K² + Σ_{g≠0} Δ(g)² − 2p² = K² − K − p² + Σ_{g≠0} Δ(g)(Δ(g) − 1).

(Z4) A row of Z is a pair in F_ij(v) × F_kl(−v), v the sum of its i-th and j-th entries, and conversely; the
sizes agree by [SN, Lemma 1.1]. N contains every (i, j)-pair once and every (k, l)-pair once, and the row of N
through a pair of F_ij(v) has its (k, l)-pair in F_kl(−v); so N restricted to the block is the graph of a
bijection. A row of Z ∖ N has the form ((x, y), (z′, w′)) in some block; let P be the row of N through (x, y) and P′
the row of N through (z′, w′); P ≠ P′ because the row is not in N. Conversely, for P ≠ P′ in the same block the
row ((x, y), (z′, w′)) lies in Z, and not in N, because the row of N through (x, y) is P and P has a different
(k, l)-pair.

(Z5) Choose (x, x′) with a₁(x′) − a₁(x) = g (Δ₁(g) ways) and (y, y′) with a₂(y) − a₂(y′) = g (Δ₂(g) ways). Let P, P′ be
the rows of N through (x, y) and (x′, y′). Then a₁(x) + a₂(y) = a₁(x′) + a₂(y′), hence a₃(z) + a₄(w) = a₃(z′) + a₄(w′), so the
pair (P, P′) is counted in M(g, g′) for exactly one g′. This gives the row sums; the column sums are symmetric
(start from (z, z′) and (w, w′)). Finally (P, P′) is determined by the (1, 3)-pairs (x, z), (x′, z′), with Δ₁(g) choices
for (x, x′) and Δ₃(g′) for (z, z′); likewise by the (2, 4)-pairs. ∎

*Remarks.* (1) For Sidon sets, (Z1) is |Z| = 2p² − p and (Z2) is ℓ = 2p − 1 (Step 0 of [SN, Lemma D]).
(2) (Z1)–(Z3) and the block decomposition use the array only through [SN, Lemma 1.1]. The array itself enters
in "N meets every block in a bijection": one system of matchings must work for the three partitions at once.
(3) By (Z2), max_y R_ij(a_i(x) + a_j(y)) ≥ ℓ_i(x)/p, and by (Z1), max_v R_ij(v) ≥ |Z|/p².
(4) By (Z2), the sum Σ_{x′∈X_i} Δ_j(a_i(x′) − a_i(x)) is the same for the three j ≠ i, also without homometry.

---

## 3. Theorem B: fibres of size ≤ 2 force the Sidon property

For a p-point set A ⊂ V and x ∈ A put t_A(x) := Σ_{a′∈A, a′≠x} (Δ_A(a′ − x) − 1) ≥ 0.

**Lemma B0.** Let A ⊂ V be a finite set (p odd). If A is not Sidon, there is x ∈ A with t_A(x) ≥ 2.

*Proof.* Let Δ_A(g) ≥ 2 with g ≠ 0: there are a ≠ b in A with a + g, b + g ∈ A.
If b = a + g, then a, a + g, a + 2g ∈ A. The point a + g has the two different neighbours a and a + 2g (2g ≠ 0), at
differences −g and g, and Δ_A(−g) = Δ_A(g) ≥ 2; so t_A(a + g) ≥ 2. The case a = b + g is symmetric.
Otherwise a, a + g, b, b + g are four different points. Put h := b − a ≠ 0. The pairs (b, a) and (b + g, a + g) both
have difference h, so Δ_A(h) ≥ 2. The point a has the two different neighbours a + g and b, at differences g and h,
so t_A(a) ≥ 2. ∎

(Points with t_A(x) = 1 exist as well: the end points of a 3-term arithmetic progression a, a + g, a + 2g in an
otherwise generic set.)

**Theorem B.** Let (N; a₁, …, a₄) be as in §1.1 and homometric. If R_ij(v) ≤ 2 for all v, for at least one pair
i ≠ j, then all a_m are injective and all A_m are Sidon sets.

*Proof.* Let x ∈ X_i. By (Z2), ℓ_i(x) = Σ_{y∈X_j} R_ij(a_i(x) + a_j(y)) ≤ 2p.

*Injectivity.* If a_i is not injective, then K ≥ p + 2 and there are x ≠ x″ with a_i(x) = a_i(x″). In the second sum
of (Z2) the two terms x′ = x, x″ equal K and the other p − 2 terms are ≥ 1, so ℓ_i(x) ≥ 2K + p − 2 > 2p. Hence a_i is
injective, K = p, and by homometry Δ_m(0) = p for every m, i.e. every a_m is injective.

*Sidon.* Now Δ = Δ_{A_i}, and (Z2) reads ℓ_i(x) = 2p − 1 + t_{A_i}(x). So t_{A_i}(x) ≤ 1 for every x ∈ A_i, and A_i is Sidon
by Lemma B0. By homometry so are the other A_m. ∎

**Corollary B1.** (i) [SN, Lemma D] holds with the word "Sidon" deleted from its hypotheses (and for maps a_i
that are not assumed injective): homometry and R₁₂, R₁₃, R₁₄ ≤ 2 suffice.
(ii) If the configuration is homometric and not Sidon, then each of the six functions R_ij takes a value ≥ 3,
and

  Σ_{P∈N, r_ij(P)≥3} (r_ij(P) − 2) = K² − K − p² + Σ_{g≠0} Δ(g)(Δ(g) − 1) + #{P ∈ N : r_ij(P) = 1}.

In particular there is no analogue of [SN, Lemma D] "with Δ ≤ 2 in place of Δ ≤ 1 and fibres of size ≤ 2".

*Proof.* (i) is Theorem B. (ii): the first part is the contrapositive of Theorem B. The identity is (Z3):
rows with r_ij = 1 contribute −1 to the left side of (Z3) and rows with r_ij = 2 contribute 0. ∎

**Proposition B2** (the transversal row exists locally). Let p ≥ 5, and let the configuration be homometric
with injective maps. Let x ∈ A₁ be such that Δ(a′ − x) = 1 for all a′ ∈ A₁ ∖ {x} and R_1j(x + y) ≤ 2 for all y ∈ A_j,
j = 2, 3, 4. Then for each j there is exactly one y_j ∈ A_j such that the pair (x, y_j) lies in only one row of Z; the
row u(x) := (x, y₂, y₃, y₄) lies in N; and every other pair (x, y), y ∈ A_j, lies in exactly two rows of Z.

*Proof.* By (Z2), ℓ₁(x) = 2p − 1 = Σ_{y∈A_j} R_1j(x + y) for each j, and every term is 1 or 2 (it is ≥ 1 because the row of
N through (x, y) is counted). So for each j exactly one y_j ∈ A_j has R_1j(x + y_j) = 1; by (1.1) R_1j(x + y) is the
number of rows of Z through the pair (x, y). Sum the equation Σ α_i = 0 over the 2p − 1 rows of Z through x; with
σ_j = Σ_{A_j} y = 0 ([SN, Lemma 1.2])

  0 = (2p − 1)x + Σ_{j=2,3,4} (2σ_j − y_j) = −x − y₂ − y₃ − y₄.

Hence v := (x, y₂, y₃, y₄) ∈ Z. The only row of Z through (x, y₂) is the row of N through that pair, so v is that
row; in particular v ∈ N. ∎

So in a homometric configuration with injective maps a point all of whose differences are unique and all of
whose fibres have size ≤ 2 still carries its transversal row. A point x with t(x) ≥ 2 has ℓ(x) ≥ 2p + 1 and hence,
for each j, a fibre of size ≥ 3 through it; a point with t(x) = 1 has ℓ(x) = 2p, and then for each j either all
p fibres through x have size 2 or one has size ≥ 3.

---

## 4. Theorem R: the rigid type without the Sidon hypothesis

For a p-point set A ⊂ V, ε ∈ {±1}⁴ and c ∈ V let Z_{ε,c} := {(α₁, …, α₄) ∈ A⁴ : Σ ε_i α_i = c} as in [SN, Theorem N], and

  Z₀ := {(a, b, c, e) ∈ A⁴ : a + b = c + e}.

An orthogonal array in Z_{ε,c} has p² rows and every pair of coordinates is a bijection onto A². Notation:

* Δ := Δ_A, n_k := #{g ≠ 0 : Δ(g) = k} (n_k is even, because Δ(g) = Δ(−g) and g ≠ −g);
* R_A(v) := #{(b, b′) ∈ A² : b + b′ = v}; R_A(v) is odd iff v ∈ 2A (the involution (b, b′) ↦ (b′, b) has a fixed point
  iff v = 2b with b ∈ A, and then exactly one). So R_A(x + y) ≥ 2 for x ≠ y, and R_A(x + y) = 2 means that x + y has
  only the representations (x, y), (y, x);
* for x ∈ A: w(x) := #{y ∈ A ∖ {x} : Δ(x − y) = 2 or R_A(x + y) = 2};
* a **line** is a coset of a 1-dimensional subspace.

**Theorem R.** Let p be an odd prime and A ⊂ F_p^d a p-point set that is not a line.

(0) If some Z_{ε,c} contains an orthogonal array, then Z₀ contains an orthogonal array. Moreover, for the sign
  patterns (+ + + −) and (+ + + +) (up to permutation and global sign) A is centrally symmetric: A = c′ − A.

Let N ⊂ Z₀ be an orthogonal array. Then:

(i) Σ_{a∈A} a = 0 and Σ_{a∈A} a ⊗ a = 0 (i.e. Σ_A (u·a)(u′·a) = 0 for all u, u′).

(I/II) N contains exactly p rows with first entry = third entry; they are (a, π(a), a, π(a)), a ∈ A, with π a
  permutation of A ("type I"). N contains exactly p rows with first entry = fourth entry; they are
  (a, τ(a), τ(a), a), with τ a permutation of A ("type II"). For a ∈ A: π(a) = a ⟺ τ(a) = a ⟺ (a, a, a, a) ∈ N. If
  π(a) ≠ a then π(a) ≠ τ(a). Let f be the number of rows (a, a, a, a) in N.

(ii) n₁ = 0: no nonzero difference of A occurs exactly once.

(iii) If Δ(g) = 2 and (x₁, y₁), (x₂, y₂) are the two pairs of difference g, then exactly one of the following holds:
  τ(x₁) = y₁ and τ(x₂) = y₂; or π(x₁) = y₁ and π(x₂) = y₂.

(iv) If x ≠ y and R_A(x + y) = 2, then exactly one of the following holds: π(x) = y and π(y) = x; or τ(x) = y and
  τ(y) = x. If R_A(2x) = 1, then (x, x, x, x) ∈ N.

(v) (pointwise bound) For every x ∈ A, every y counted in w(x) is π(x) or τ(x). Hence w(x) ≤ 2 for all x ∈ A, and
  w(x) = 0 if (x, x, x, x) ∈ N, in particular if R_A(2x) = 1. Consequently n₂ ≤ p − f, and the number of v with
  R_A(v) = 2 is at most p − f.

Statements (I/II), (ii)–(v) and the first half of (i) do not use that p is prime or that A is not a line (see
Remark R.1).

*Proof.* (0) Up to permuting coordinates and replacing (ε, c) by (−ε, −c) there are three patterns. Let S := S_A.

*(+ + − −).* By strength 2, Σ_{P∈N} ψ(u·(α₁ − α₃)) = |S(u)|², and since α₁ − α₃ = c − α₂ + α₄ on N the same sum equals
ψ(u·c)|S(u)|². So Δ(g) = Δ(g − c) for all g. If c ≠ 0 then Δ(c) = Δ(0) = p, i.e. a + c ∈ A for every a ∈ A; then A is a
union of cosets of F_p c and has p points, so it is a line. Hence c = 0 and Z_{ε,c} = Z₀.

*(+ + + −).* Σ_P ψ(u·(α₁ + α₂)) = S(u)², and α₁ + α₂ = c − α₃ + α₄ gives S(u)² = ψ(u·c) conj(S(u)) S(u), so
S(u) = ψ(u·c) conj(S(u)) for all u (trivially if S(u) = 0). The right side is the transform of the indicator of
c − A; so A = c − A. Replace the third entry α₃ of every row by β := c − α₃ ∈ A. This is a bijection of A, so the
result is an orthogonal array, and α₁ + α₂ = β + α₄.

*(+ + + +).* α₁ + α₂ = c − α₃ − α₄ gives S² = ψ(u·c) conj(S)², i.e. R_A(v) = R_A(c − v) for all v. Comparing the sets where
both sides are odd, 2A = c − 2A, i.e. A = c/2 − A. Replace α₃, α₄ by β₃ := c/2 − α₃, β₄ := c/2 − α₄: then α₁ + α₂ = β₃ + β₄.

From now on N ⊂ Z₀ and rows are written (a, b, c, e).

(i) Sum a + b = c + e over the p rows with a fixed first entry a: p·a + σ = 2σ with σ := Σ_A a; so σ = 0. The second
moment is Lemma Q for the zero-sum array (a, b, −c, −e) on (A, A, −A, −A), which gives 4·Σ_A a ⊗ a = 0. (Lemma Q
needs only that the class sums vanish, which was just shown; so p = 3 is allowed here.)

(I/II) The (1, 3)-pair (a, a) lies in exactly one row (a, b, a, e) of N, and b = e. So N has exactly p rows with first
entry = third entry, (a, π(a), a, π(a)); π is a permutation because the (2, 4)-pairs (b, b) also occur once each, and
a row with second entry = fourth entry has first entry = third entry. In the same way (pairs (1, 4) and (2, 3)) N
has exactly p rows (a, τ(a), τ(a), a), τ a permutation. A row is of both types iff it is (a, a, a, a). If π(a) = a,
the row (a, a, a, a) is in N and is the row with (1, 4)-pair (a, a), so τ(a) = a; and conversely. If π(a) = τ(a) = b ≠ a,
the rows (a, b, a, b) and (a, b, b, a) are different and have the same (1, 2)-pair, which contradicts strength 2.

*The maps φ_g, ψ_g.* For g ≠ 0 let D_g := {(x, y) ∈ A² : x − y = g}, |D_g| = Δ(g). A row of N with a − c = g has e − b = g, so
its (1, 3)-pair and its (4, 2)-pair both lie in D_g. Each (1, 3)-pair and each (4, 2)-pair lies in exactly one row of
N. So the rows of N with a − c = g define a bijection φ_g : D_g → D_g, (a, c) ↦ (e, b). A fixed point (a, c) of φ_g is a
row (a, c, c, a) of type II, i.e. τ(a) = c. In the same way the rows with a − e = g (then c − b = g) define a bijection
ψ_g : D_g → D_g, (a, e) ↦ (c, b), and a fixed point (a, e) is a row (a, e, a, e) of type I, i.e. π(a) = e.

(ii) Let Δ(g) = 1, D_g = {(x, y)}, x ≠ y. Then φ_g and ψ_g are the identity, so N contains (x, y, y, x) and (x, y, x, y):
two different rows with the same (1, 2)-pair, contradicting strength 2.

(iii) Let Δ(g) = 2, D_g = {(x₁, y₁), (x₂, y₂)}. If φ_g and ψ_g were both the identity, N would contain (x₁, y₁, y₁, x₁) and
(x₁, y₁, x₁, y₁), as in (ii). If φ_g is not the identity it is the transposition, and N contains
r₁ := (x₁, y₂, y₁, x₂) and r₂ := (x₂, y₁, y₂, x₁). If ψ_g is not the identity, N contains s₁ := (x₁, y₂, x₂, y₁) and
s₂ := (x₂, y₁, x₁, y₂). The rows r₁, s₁ have the same (1, 2)-pair, and r₁ = s₁ iff y₁ = x₂; likewise r₂ = s₂ iff y₂ = x₁.
Both equalities together give x₁ − x₂ = g = x₂ − x₁, i.e. 2g = 0, impossible. So if both φ_g and ψ_g were
transpositions, two different rows of N would share a (1, 2)-pair. Hence exactly one of φ_g, ψ_g is the identity:
φ_g = id means τ(x_m) = y_m (m = 1, 2), and ψ_g = id means π(x_m) = y_m.

(iv) Let x ≠ y and R_A(x + y) = 2. The rows of Z₀ with (1, 2)-pair (x, y) are (x, y, x, y) and (x, y, y, x), so N contains
exactly one of them; the first is the type I row of x (π(x) = y), the second the type II row of x (τ(x) = y). The
rows of Z₀ with (3, 4)-pair (x, y) are (x, y, x, y) and (y, x, x, y), and N contains exactly one of them. So if
(x, y, x, y) ∈ N, then (y, x, x, y) ∉ N, hence (y, x, y, x) ∈ N (it is the other row with (1, 2)-pair (y, x)), i.e. π(y) = x. If
(x, y, y, x) ∈ N, then (x, y, x, y) ∉ N, hence (y, x, x, y) ∈ N, i.e. τ(y) = x. If R_A(2x) = 1, the only row of Z₀ with
(1, 2)-pair (x, x) is (x, x, x, x).

(v) If Δ(x − y) = 2, then (x, y) ∈ D_{x−y} and by (iii) y = τ(x) or y = π(x). If R_A(x + y) = 2, the same holds by (iv). As
y ≠ x, this gives w(x) ≤ 2, and w(x) = 0 if π(x) = τ(x) = x. The ordered pairs (x, y) with Δ(x − y) = 2 are the elements
of the sets D_g with Δ(g) = 2; there are 2n₂ of them, and by (iii) each is of the form (x, π(x)) or (x, τ(x)) with x not
one of the f fixed points; so 2n₂ ≤ 2(p − f). The ordered pairs (x, y), x ≠ y, with R_A(x + y) = 2 number twice the
number of v with R_A(v) = 2, and the same bound applies. ∎

**Corollary R1** (Theorem N for Δ ≤ 2). Let A ⊂ F_p^d be a p-point set with Δ_A(g) ≤ 2 for all g ≠ 0. Then no Z_{ε,c}
contains an orthogonal array. Consequently, for a zero-sum orthogonal array on p-point sets (A₁, …, A₄) with
Δ_{A₁}(g) ≤ 2 for all g ≠ 0: (i) it is impossible that A_j = ε_j A₁ + t_j for all j; (ii) it is impossible that A₂ = A₁ + t
and A₄ = A₃ + t′.

*Proof.* A is not a line (a line has Δ = p ≥ 3). If an array existed, (ii) and (v) of Theorem R would give
p(p − 1) = Σ_k k·n_k = 2n₂ ≤ 2p, so p ≤ 3; and for p = 3 it would give n₂ = 3, but n₂ is even. Statement (i) follows
as in [SN, Corollary 2.1(i)]. For (ii), the proof of [SN, Corollary 2.1(ii)] uses only [SN, Lemma 1.1] and the
parity of R_X, not the Sidon property: it shows A₃ = −A₁ − (t + t′)/2, so (i) applies. ∎

**Corollary R2** (a rigid configuration is far from Sidon). If A is not a line and some Z_{ε,c} contains an
orthogonal array, then

  #{g ≠ 0 : Δ_A(g) > 0} ≤ p²/3 and |Z₀| = p² + Σ_{g≠0} Δ_A(g)² ≥ 4p² − 5p.

The same holds for A = A₁ in the "2 + 2" configurations of Corollary R1(ii).

*Proof.* By Theorem R(0) we may assume the array is in Z₀. Σ_{k≥2} k·n_k = p² − p with n₂ ≤ p. So
Σ_{k≥3} n_k ≤ (p² − p − 2n₂)/3 and Σ_k n_k ≤ (p² − p + n₂)/3 ≤ p²/3. Also, as k² ≥ 3k for k ≥ 3,
Σ_k k² n_k ≥ 4n₂ + 3(p² − p − 2n₂) = 3p² − 3p − 2n₂ ≥ 3p² − 5p; and |Z₀| = Σ_g Δ(g)² counts the solutions of a − c = e − b. ∎

For comparison, a Sidon set has p² − p nonzero differences and |Z₀| = 2p² − p.

**Corollary R3** (p ≤ 7, by computation of Δ only). For p = 3, 5, 7 no p-point set in any F_p^d, other than a
line, satisfies n₁ = 0 and n₂ ≤ p (§5.3). So for p ≤ 7 no Z_{ε,c} contains an orthogonal array unless A is a line.

*Remark R.1* (what the proof uses; a pseudo-model of order q²). Let A be a finite subset of an abelian group G,
n := |A|, and N ⊂ Z₀ a set of n² rows in which every pair of coordinates is a bijection onto A². Then the first
half of (i) reads n·a = Σ_A a for all a ∈ A, and (I/II), (ii), (iv) hold verbatim; (iii) and (v) hold if G has no
element of order 2. (Moreover (ii) and (iii) do not use the (3, 4)-pair at all.) In this generality one cannot
prove "Z₀ contains no orthogonal array unless A is a coset": let q be an odd prime power, Nm(x) = x^{q+1} the
norm F_{q²} → F_q and A := {(x, Nm(x)) : x ∈ F_{q²}} ⊂ F_{q²} × F_q, |A| = q². For g ≠ 0, Δ_A(g, h) = #{x : Tr(x g^q) = h − Nm(g)} = q
for every h, so A is not a coset. If λ, μ ∈ F_{q²} satisfy Nm(λ) + Nm(1 − λ) = 1, Nm(μ) + Nm(1 − μ) = 1 and
λμ^q + (1 − λ)(1 − μ)^q = 0 (a unitary 2 × 2 matrix with column sums 1), then the rows (a, b, λa + μb, (1 − λ)a + (1 − μ)b),
lifted to A, form an orthogonal array in Z₀ provided λ, μ, 1 − λ, 1 − μ, λ − μ are nonzero. For q = 3 this happens
(λ = 2 + i, μ = 2 + 2i with i² = −1; §5.3): A is a 9-point set in F_3³, not a coset, with Δ_A = 3 on its 24 nonzero
differences. Over a prime field the analogous equation λ² + (1 − λ)² = 1 forces λ ∈ {0, 1}. So any proof that the
rigid type is impossible for all non-lines must use that |A| is a prime, not only a power of the
characteristic; of the statements about arrays in Z₀ above, only Σ_A a ⊗ a = 0 does.

*Remark R.2* (the conditions do not exclude all sets). Identify A = {(x, χ(x)) : x ∈ F_p} ⊂ F_p², χ(x) := x^e, with F_p.
The scalings x ↦ tx act on A, so Δ, R_A and w are invariant, and for g ≠ 0
Δ_A(g, h) = #{t : (t + 1)^e − t^e = h/g^e}. Condition (i) holds iff p − 1 divides none of e, 2e, e + 1.

* e = (p − 1)/2, p ≡ 3 (mod 4), 19 ≤ p < 200: n₁ = 0 and n₂ = p − 1, but (i) fails (Σ_x χ(x)² = −1). Similarly the
  set (I × {0}) ∪ (J × {1}), I the squares and 0, J the non-squares, has n₁ = n₂ = 0 for 11 ≤ p < 200 and fails (i)
  (Σ_A a = (0, (p − 1)/2)).
* e = (p − 1)/4 or 3(p − 1)/4, p ≡ 5 (mod 8): for p = 101, 109, 149, 157, 173, 181, 197 the set satisfies (i), n₁ = 0 and
  n₂ = p − 1, so it passes the counting conditions. It is excluded by (v): the differences occurring twice are
  g = (a, χ(a)), a ≠ 0, with D_g = {(a, 0), (0, −a)}, so w(0) = p − 1.
* e = (p − 1)/6 or 5(p − 1)/6, p ≡ 1 (mod 6): the set satisfies (i), n₁ = 0, n₂ ≤ p and w(x) ≤ 2 for all x, for
  p = 139, 157, 193 and for every prime p ≡ 1 (mod 6) with 211 ≤ p < 1000 except 271; for p = 109, 181, 199 it
  satisfies (i), n₁ = 0, n₂ ≤ p but w(1) = 4. Here Δ and R_A are sums of cyclotomic numbers of order 6, which are
  p/36 + O(√p), so one expects the conditions to hold for all large p ≡ 1 (mod 6) (we have not worked out a
  bound; the range above is by computation). The reason that order 6 works and order 4 does not is that
  1 = ζ − ζ⁵ and 1 + ζ² = ζ for a primitive 6th root of unity ζ, so the terms coming from x = 0 fall into
  classes that occur anyway. For p = 109, 139, 157 a complete exact-cover search shows that Z₀ nevertheless
  contains no orthogonal array (§5.4); for the other primes this is not decided, except that there is no array
  invariant under the scalings for the primes tested in §5.4.

So Theorem R gives necessary conditions only; the smallest monomial graph that passes all of them has p = 139.

*Remark R.3.* (iii) cannot be extended to Δ(g) = 3 by the same argument: φ_g and ψ_g can be the two 3-cycles of
D_g, and then no row of type I or II is forced (§5.3 lists how often this local configuration is possible).

*Remark R.4.* In terms of Theorem Z for the array (a, b, −c, −e) on (A, A, −A, −A): the blocks of the partition
12|34 have sizes R_A(v)², those of 13|24 and 14|23 have sizes Δ(g)². Statements (ii)–(iv) say that the blocks of
size 1 and 4 force rows of type I or II, which are the rows of the blocks g = 0, and that such rows are scarce
(two per point).

---

## 5. Numerical checks

Python scripts, each run a few minutes at most on one thread; they are independent of the scripts used when
the statements were found. Outputs are in the files `*.out`.

**5.1 Instances** (`check_counting.py`, which takes the stored nets as arguments). Zero-sum orthogonal arrays
with maps, embedded by a basis of all relations modulo constants (own implementation of the relation space):

* all 4-subnets of the stored nets of order 7, 11, 13, 17 (139 4-nets);
* the arrays (m + s, m + ωs, m + ω²s, m), ω² + ω + 1 = 0, on (A, A, A, −3A) with A the parabola, p = 7, 13, 19;
* Desarguesian 4-nets (x, y, x + y, x + ty), p = 5, 7, 11, 13;
* 1-dimensional projections u·a_i of all arrays with d ≥ 2 (these give non-injective maps).

In total 536 instances: 402 homometric (375 of them with non-injective maps) and 134 not homometric.
s = number of cyclic 3-subnets, d = dimension of relations modulo constants:

| p | s | d | number | injective | homometric | K | \|Z\| | max R_ij |
|---|---|---|---|---|---|---|---|---|
| 13 | 0 | 2 | 1 (two-plane net) | yes, Sidon | yes | p | 325 = 2p² − p | 2 |
| 7 | 0 | 1 | 2 | no | yes | 13 = 2p − 1 | 385 | 8 or 13 |
| 13 | 0 | 1 | 28 | no | yes | 25 = 2p − 1 | 2353 to 2481 | 14 to 25 |
| 17 | 0 | 1 | 1 | no | yes | 33 = 2p − 1 | 5185 | 33 |
| 11 | 0 | 1 | 1 | yes (bijective relation) | yes | p | 1331 | 11 |
| 7, 11, 13, 17 | ≥ 1 | 1 to 3 | 106 | — | no | — | — | — |

Every stored net with s = 0 is homometric. The only stored net with s = 0 and d ≥ 2 is Sidon; so are the
nets with (d, s) = (2, 0) of [SN, §7], whose classes are parabolas. **No 4-net of prime order with s = 0, d ≥ 2
and a non-Sidon class is known to us.**

**5.2 Lemma Q, Theorems Z and B, Proposition B2** (`check_counting.py`). On each of the 536 instances the
following were computed from the definitions (Z by enumeration) and compared: [SN, Lemma 1.1, 1.2]; Lemma Q;
(1.1); (Z1) for all six pairs; (Z2) for all i ≠ j and all x; (Z3); (Z4) for the three partitions, including the
bijection between Z ∖ N and pairs of rows; (Z5) with both bounds. Theorem B: 5 homometric instances have a
function R_ij ≤ 2, and all are Sidon; the 397 homometric instances that are not Sidon have a fibre ≥ 3 in each
of the six R_ij, and each of their points with ℓ ≥ 2p + 1 has a fibre ≥ 3 in each direction. Proposition B2:
verified at all 260 points to which it applies. Lemma B0: 16000 random p-point sets in F_p^d (p = 5, 7, 11, 13;
d = 2, 3), 12431 of them not Sidon; a point with t = 1 occurs in 4017 of them. No exception was found.

**5.3 Theorem R** (`check_rigid.py`).

* *Local statements* (part `local`). For random sets in F_p^d (p = 5, 7, 11, 13) and in Z_9, Z_15, Z_21, Z_9 × Z_3, Z_3³,
  Z_5², and every g with Δ(g) ≤ 2, all subsets S of the rows of Z₀ whose (1, 3)- or (1, 4)-pair lies in D_g were
  listed that contain every pair of D_g exactly once as (1, 3)-, (4, 2)-, (1, 4)- and (3, 2)-pair and repeat no
  (1, 2)-pair: none for Δ(g) = 1 (40932 cases); for Δ(g) = 2 (12630 cases) either none or exactly two, and these
  are the two solutions of (iii). For Δ(g) = 3 a solution without rows of type I, II exists in 3658 of 7136
  cases (Remark R.3). For (iv): in 14533 cases with R_A(x + y) = 2 the subsets of the four rows concerned that
  contain the (1, 2)-pairs (x, y), (y, x) and the (3, 4)-pairs (x, y), (y, x) once each are exactly the two of (iv).
* *p = 5* (part `p5`). All 5-point sets containing 0, e₁, …, e_d (d = 2, 3, 4: 231 + 121 + 1 sets; every p-point set
  of affine dimension d is affinely equivalent to one of this form): none has n₁ = 0, none has w ≤ 2
  everywhere, and an exact-cover search finds no orthogonal array in any Z_{ε,c} (all three sign patterns, all
  c; 64575 searches). Control: for a line the search finds arrays in Z₀, and they satisfy (I/II)–(v).
* *p = 7* (part `p7`). d = 2, 3, 4, 5, 6: 163185, 6435689, 2869210, 16801, 1 sets; 60 sets (all with d = 2) have
  n₁ = 0; they have n₂ = 12 > 7 and max w = 6, and none carries an array in Z₀ (exact search). This and the case
  p = 5 give Corollary R3 (for p = 3 a non-line is an affinely independent triple, with n₁ = 6).
* *The pseudo-model of Remark R.1* (part `norm9`). q = 3: Δ = 3 on 24 differences; exactly the pairs
  (λ, μ) = (2 + i, 2 + 2i), (2 + 2i, 2 + i) satisfy the unitary conditions; Z₀ contains exactly 4 orthogonal arrays,
  all with f = 9, and they satisfy (I/II)–(v); no Z_{ε,c} other than Z₀ contains an array, in accordance with the
  proof of (0) (A + c ≠ A for c ≠ 0 and A ≠ c − A).
* *Search for instances with n₂ > 0* (part `relaxed`). To test (iii) on complete arrays one needs an array with
  n₂ > 0. None was found: among all 6-point subsets of Z_3², Z_3³ (affine representatives) and random 6-, 9-,
  10-, 12-point subsets of Z_3³, Z_3⁴, Z_9 × Z_3, Z_9², Z_5², no proper subset carries even a "relaxed" array
  (all pairs bijective except (3, 4)); the whole group Z_3² does (for the whole group Z_9 the search was cut off). So (iii) is verified by the local enumeration
  above and by its consistency with all exact searches, not on a complete array with n₂ > 0. For (iv) complete
  arrays exist in groups with elements of order 2 (§5.5).
* *The set of two half-lines* (part `quad`): for all primes 11 ≤ p < 200, n₁ = n₂ = 0 and Σ_A a ≠ 0.

**5.4 Monomial graphs** (Remark R.2). `search_candidates.py`: all exponents 2 ≤ e ≤ p − 2 for 5 ≤ p < 200, and
e = (p − 1)/6, (p − 1)/4 for 200 ≤ p < 1000, with the results stated in Remark R.2 (47 pairs (p, e) with p < 200
satisfy n₁ = 0 and n₂ ≤ p; 26 of them also (i); 6 of them also (v): (139, 23), (157, 26), (193, 32) and the
exponents p − 1 − e). `monomial_full_search.py`: complete exact-cover search for an orthogonal array in Z₀, no
symmetry assumed: none for (p, e) = (101, 25), (109, 18), (139, 23), (157, 26) (the searches end after 3, 7, 26, 12
nodes); for (193, 32) the search was stopped at the time limit, undecided. `homogeneous_search.py`: orthogonal arrays in Z₀ that
are invariant under the scalings: none for the 26 pairs with p < 200 and for (p, e) = (211, 35), (211, 175),
(223, 37), (229, 38), (241, 40), (277, 46) (complete searches; controls: found for lines, none for the parabola).

**5.5 Second independent check of Lemma Q and Theorem R (iv), (v)** (`lemma_q.py`, `lemma_q_composite.py`,
`rigid_iv_v.py`; written without reading the scripts above).

* *Lemma Q.* Relation spaces computed as the left null space of the incidence matrix, Gram matrix for the dot
  product: zero for all 105 different stored 4-nets and 4-subnets (p = 7, 11, 13, 17; d = 1, 2, 3; this includes
  the two-plane net of order 13), for the stored 5- and 6-nets (p = 7, 11), and for Desarguesian k-nets,
  p = 3, 5, 7, 11, 13, 3 ≤ k ≤ p. Not zero for the affine planes (k = p + 1) of order 3, 5, 7, 11, 13; in particular
  not for the 4-net of order 3. For the nets (x, y, x + ty) over Z_n, n = 6, 10, 12, 14, 15, 21, 35, 45, 55 and primes p
  dividing n exactly once: zero whenever p ∤ k − 1 (Remark (3) of §1.3).
* *Theorem R in the generality of Remark R.1.* For every abelian group G and all n-point subsets A ∋ 0 with
  (n, |G|) in the ranges n = 3, |G| ≤ 40; n = 4, |G| ≤ 28; n = 5, |G| ≤ 22; n = 7, |G| ≤ 14; n = 8, |G| ≤ 11, all sets
  of n² rows of Z₀ with all six pairs bijective were listed (99133 sets; for one set, the group Z_2³ itself, only
  the first 3000 arrays). In groups of odd order only cosets carry an array (3 sets, 200 arrays). In groups with
  elements of order 2 there are 48 sets that are not cosets and carry an array, all with n = 4, in
  Z_2 × Z_4, Z_2² × Z_4, Z_2 × Z_8, Z_4², Z_2 × Z_12; the smallest is A = {(0, 0), (0, 1), (1, 0), (1, 3)} ⊂ Z_2 × Z_4, with
  R_A = 2 on six sums and two arrays. On all arrays found, (I/II), (ii), (iv) hold, and so do (iii), (v) when G
  has no element of order 2; (iv) was tested on 768 pairs x ≠ y with R_A(x + y) = 2, all in the 96 arrays on the
  48 sets just described.

---

## 6. What is not proved

* The rigid type for arbitrary non-lines A. The conditions of Theorem R are satisfied by graphs of sextic
  characters (Remark R.2; p = 139, 157, 193, …), so they do not suffice; for these sets with p ≥ 193 it is not
  known whether Z₀ contains an orthogonal array. By Remark R.1 a proof must use the primality of |A|.
* Any statement for four non-Sidon sets that are not ± translates of one another, beyond Lemma Q and Theorems
  Z and B. In particular the 3 + 1 type (A, A, A, B) for non-Sidon A.
* The Sidon case with a fibre of size ≥ 3 (outside [SN, Lemma D]).
* Whether a 4-net of prime order without cyclic 3-subnet, d ≥ 2, with a non-Sidon class exists at all.
* Whether an orthogonal array in Z₀ with n₂ > 0, or with a sum x + y, x ≠ y, having only the trivial
  representations, exists in an abelian group of odd order (§5.3). In groups with elements of order 2 the
  second kind exists (§5.5: a 4-point set in Z_2 × Z_4 that is not a coset).

## 7. Related work

[M10] contains the identities S_i S_j = conj(S_k S_l), the dichotomy for |S_i| and the vanishing of the class sums
([M10, Lemma 3.5, Theorem 3.4]) and uses them when the net has a cyclic 3-subnet ([M10, Lemma 3.6, Theorems
3.7–3.9]). It does not consider the sets Z, difference functions, the sizes of the fibres of R_ij, or
configurations of the form ±A + t. For 3-nets, [M06, Theorem 5.4] shows that all power sums Σ_x f(x)^r,
r ≤ p − 2, of a relation vanish; Lemma Q is a statement of this kind for 4-nets in degree 2, with a different
proof (reduction modulo p²). The proof of Lemma Q is the usual argument for self-orthogonality of codes of
designs when p divides the order exactly once (compute M Mᵀ modulo p²), applied to the columns of the incidence
matrix and combined with [M10, Theorem 3.4]; [M10] states the vanishing of the class sums and that it fails
for k = p + 1, but no statement about Σ_i Σ_x f_i(x) g_i(x). We did not find Lemma Q, Theorem Z, Theorem B or
Theorem R in [M91], [M06], [M10], in Moorhouse's two other papers on codes of nets (Codes of nets with
translations, 1991; On codes of Bruck nets and projective planes, 1993), or in the literature on Sidon sets
and homometric sets that we searched.

## References

[SN] Sidon sets and 4-nets of prime order: three obstructions (the note this one continues).
[M91] G. E. Moorhouse, Bruck nets, codes, and characters of loops, Des. Codes Cryptogr. 1 (1991), no. 1, 7–29.
[M06] G. E. Moorhouse, Ranks of nets, Quasigroups Related Systems 14 (2006), 61–72.
[M10] G. E. Moorhouse, Codes of nets and projective planes, in: Error-Correcting Codes, Finite Geometries and
Cryptography, Contemp. Math. 523, Amer. Math. Soc., 2010, 207–216.
