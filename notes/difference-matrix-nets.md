# Moorhouse's p-rank conjecture for difference-matrix nets of prime order: the stages k = 4 and k = 5

This note proves two stages of Moorhouse's conjecture on the p-ranks of nets for one family of nets of prime order p: the nets obtained from a k× p difference matrix over Z_p, equivalently the nets of order p having an automorphism of order p that permutes the lines of every parallel class in a p-cycle. Together with the (closely related) nets having a central translation of order p, this covers every 4-net and every 5-net of prime order p ≥ 7 whose automorphism group has order divisible by p.

Nothing here settles the conjecture itself. The statements are about this family only.

## 0. Results and their status

Throughout, p is a prime, F = F_p, and rank_p is the rank over F_p of the point-line incidence matrix. Definitions are in Sections 1 and 2.

| Statement | Content | How it is established |
|---|---|---|
| Theorem A (Section 4) | p ≥ 7, N the 4-net of a 4 × p difference matrix over Z_p. Then rank_p N − rank_p N' ≥ p−3 for every 3-subnet N'. | Proof by hand, complete in this note. Computations (Section 8) are corroboration only. |
| Corollary A1 | 4-nets of prime order p ≥ 7 with p dividing the order of the automorphism group satisfy the stage k=4. | By hand: Theorem A plus the central-translation case, which is Moorhouse's Theorem 2 of [M91b] and is also reproved here (Lemma 2.7 with k=3). |
| Corollary A2 | 5-nets of prime order p ≥ 7 with a central translation of order p satisfy the stage k=5. | By hand (Theorem A and Lemma 2.7). |
| Theorem B (Section 5) | Classification of the 4 × p difference matrices whose net has no cyclic 3-subnet and p-rank 4p−5. They exist if and only if (p−1)/2 is composite. | By hand. Compared with exhaustive enumerations for p ≤ 17 (Section 8). |
| Theorem C (Section 6) | p ≥ 7, N the 5-net of a 5 × p difference matrix over Z_p. Then rank_p N − rank_p N' ≥ p−4 for every 4-subnet N'. | By hand for p ≥ 29. By computer for p ∈ { 7, 11, 13, 17, 19, 23} (Section 8.2). |
| Corollary C1 | 5-nets of prime order p ≥ 7 with p dividing the order of the automorphism group satisfy the stage k=5. | Theorem C (so: computer-assisted for p ≤ 23) and Corollary A2. |
| Corollary C2 | 6-nets of prime order p ≥ 7 with a central translation of order p satisfy the stage k=6. | Theorem C and Lemma 2.7. |

The primes p ≤ 5 are excluded from the statements because the arguments need p ≥ 7; for those primes the conjecture is known for all nets by classification [M10, Section 1].

Status of verification. **Not peer reviewed, not formally verified.** Every proof below was written out in full and then re-derived line by line in two further separate passes; the computations were repeated with independently written programs (Section 8). Derivations and programs were made by AI (Claude, Anthropic) under the author's direction, as in the rest of this repository.

Relation to the rest of this repository. The other notes derive consequences of Moorhouse's conjecture for planes of composite order pm. This note is independent of them: it proves cases of the conjecture itself, for nets of prime order, and uses none of the other notes. Its numbering is its own: Theorems A, B, C and Lemmas 2.1 to 3.3 below are not the Theorems A to D of the README or the lemmas of the other notes.

## 1. Background

### 1.1 Nets and the conjecture

A k-net of order n is an incidence structure with n² points and kn lines, the lines partitioned into k parallel classes of n lines each, such that every class partitions the point set and two lines from different classes meet in exactly one point. A (k−1)-subnet is obtained by deleting one parallel class. An (n+1)-net of order n is an affine plane of order n.

**Conjecture (Moorhouse; [M91a], stated as Conjecture 1 in [M91b]).** Let N_k be a k-net of order n and N_{k−1} any (k−1)-subnet. If p is a prime with p² ∤ n, then

rank_p N_k − rank_p N_{k−1} ≥ n−k+1 .

For nets of prime order p this is Conjecture 1.3 of [M10]. We call the inequality for a given k the *stage k* of the conjecture.

What is known, as far as the sources we read go (see the References for what was read):

- Stages k ≤ 3 hold ([M91a]; for prime order also [M10, Theorem 3.3]: a 3-net of order p has at most a one-dimensional space of relations modulo constants, with equality exactly for the cyclic 3-net, i.e. the 3-net of the cyclic Latin square of order p).
- The conjecture in its original generality is false: Howard and Myrvold found a 4-net of order 10 with 2-rank 34 all of whose 3-subnets have 2-rank 28 ([HM10]; we read the account in [HM]). Moorhouse then restricted the conjecture to nets completable to an affine plane [HM, statement revised December 2009], and wrote about nets of prime order that no counterexample is known but that he would not be surprised if one were found.
- For prime order, [M10, Theorem 1.5]: if the conjecture holds for all nets of order p, then every plane of order p is Desarguesian.
- Stage k=4, prime order: [M10, Theorem 3.9] proves that a 4-net of prime order with at least one cyclic 3-subnet has dim V_0 ≤ 3, with equality iff the net is Desarguesian (V_0 is the space of relations modulo constants, d in our notation). Since dim V_0 ≤ 1 for 3-nets, this gives the stage k=4 for all 4-nets of prime order having a cyclic 3-subnet. (Theorem 1.6(iii) of [M10] is printed as "rank at least 4p−3"; the bound that follows from Theorem 3.9 and rank_p N = 4p−3−dim V_0 is 4p−6.) The case of 4-nets of prime order **without** a cyclic 3-subnet is not covered by [M10].
- [M91b, Theorem 2]: the stage k=4 holds for 4-nets of prime order p admitting a central translation of order p (4-nets constructed from 3× p difference matrices over Z_p). [M91b, Theorem 3, Corollary 4]: the conjecture holds for translation nets with abelian translation group.
- Computer verification [M10, end of Section 1]: "Conjecture 1.3 holds for p ≤ 11. For p ≤ 7, this is easily checked using a complete classification of all nets of order p [...]. We have also verified Conjecture 1.3 for 4-nets of order p = 11." We read this as: all nets of order p ≤ 7, and all 4-nets of order 11.
- The slides [Msl] list the cases in which the conjecture is known as: k ≤ 3; translation nets with abelian translation group; 4-nets of prime order with a central translation; direct products of smaller nets that satisfy the conjecture.

### 1.2 Where the present results sit

Theorem A treats a family that contains nets without any cyclic 3-subnet (Theorem B describes those of rank 4p−5), so it is not a consequence of [M10, Theorem 3.9]; its proof also does not use that theorem. Combined with [M91b, Theorem 2] it gives Corollary A1. Theorem C and its corollaries concern k = 5 and k=6, where the proved cases we are aware of in the literature concern special classes such as translation nets with abelian translation group [M91b, Corollary 4]. By the computer verifications quoted above, Theorem A was already known for p = 7 and p = 11, and Theorem C for p = 7; what is added here is p ≥ 13 for Theorem A and p ≥ 11 for Theorem C.

We searched the papers listed in the references, Moorhouse's publication list and web pages, zbMATH Open (the reviews of [M91a], [M91b], [M10], [D93], [HM10] and of Peeters, *On the p-ranks of net graphs*, 1995, and a keyword search), and the web. We did not find the "p-cycle on every class" case for k = 4 or k = 5, nor Theorem B. We could not obtain complete lists of the papers citing [M91a], [M91b], [M10], and we have not read [D93]. So this is a statement about what we found, not a claim of priority.

## 2. Difference-matrix nets and their relations

### 2.1 The nets

A k × p *difference matrix* over Z_p is a family D = (D_1, …, D_k) of maps D_j : F → F such that D_i − D_j is a bijection for all i ≠ j. (The matrix has rows D_j and columns indexed by ℓ ∈ F.) We write D(ℓ) = (D_1(ℓ), …, D_k(ℓ)) ∈ F^k and 𝟏 = (1,…,1).

The net N(D): points are the pairs (ℓ, m) ∈ F²; the lines of class j are the level sets of

x_j(ℓ, m) := m + D_j(ℓ), j = 1, …, k .

Two lines x_i = s, x_j = t with i ≠ j meet where D_i(ℓ) − D_j(ℓ) = s − t, which determines ℓ and then m; so N(D) is a k-net of order p. Adding the class x_0 := ℓ gives a (k+1)-net N⁺(D); in particular k ≤ p.

The map θ : (ℓ, m) ↦ (ℓ, m+1) is an automorphism of N(D) and of N⁺(D). It satisfies x_j ∘ θ = x_j + 1 for j ≥ 1 and fixes every line of class 0.

The following operations on D give isomorphic nets, and we call the resulting matrices *equivalent*: adding a constant to a row; adding the same function g(ℓ) to all rows; permuting the columns; multiplying D by a nonzero scalar; permuting the rows.

**Lemma 2.1 (nets with an automorphism of order p).** Let N be a k-net of prime order p, and let ϑ be an automorphism of N of order p that maps each parallel class to itself.

(a) If ϑ fixes no line, then N ≅ N(D) for a k × p difference matrix D over Z_p, with ϑ corresponding to θ.

(b) If ϑ fixes every line of exactly one class (a *central translation* of order p, in the terminology of [M91b]), then N ≅ N⁺(D) for a (k−1)× p difference matrix D.

(c) No other case occurs. In particular, if k < p and p divides | Aut(N) |, then (a) or (b) applies to some ϑ.

*Proof.* On the p lines of a class, ϑ acts as the identity or as a p-cycle. If ϑ fixes a point, it fixes the k lines through it, hence every line, hence every point (a point is the intersection of two lines), so ϑ = 1. So ϑ has no fixed point, all point orbits have size p, and ϑ is the identity on the lines of at most one class (two classes of fixed lines would fix all points). This is (c), except for its last sentence: an element of order p in Aut(N) permutes the k < p classes, hence fixes each class.

Let 𝒞 be a class on which ϑ is a p-cycle, L ∈ 𝒞, and O a point orbit. The sets O ∩ ϑ^i L = ϑ^i(O ∩ L) have equal size and partition O, so every line of 𝒞 meets every orbit in exactly one point. Label the lines of each such class by F so that ϑ acts as t ↦ t+1, label the orbits by ℓ ∈ F, choose a base point P_ℓ in each orbit, and give ϑ^m P_ℓ the coordinates (ℓ, m). Then the class j is given by x_j = m + D_j(ℓ), where D_j(ℓ) is the label of the line through P_ℓ. Since lines of two such classes i ≠ j meet in exactly one point, D_i − D_j takes each value exactly once. This proves (a). In case (b), each fixed line is a union of orbits and has p points, so the fixed lines are exactly the orbits, i.e. the sets ℓ = const. ∎

### 2.2 Relations, rank, and degrees

Let N be N(D) or N⁺(D), with classes indexed by a set I (I = { 1..k} or { 0..k}). A *relation* of N is a family f = (f_j)\_{j ∈ I} of functions F → F with

Σ_{j ∈ I} f_j(x_j(P)) = 0 for every point P .

The relations form the left null space Rel(N) of the incidence matrix (columns = points), so

rank_p N = | I | p − dim Rel(N).

The relations with all f_j constant form a subspace of dimension | I| − 1. We put d(N) := dim Rel(N) − (| I | − 1), so rank_p N = | I|(p−1) + 1 − d(N). A 3-subnet is called *cyclic* if it has a non-constant relation (by [M10, Theorem 3.3] this agrees with the usual meaning; we only use the definition).

Every function F → F is a unique polynomial of degree ≤ p−1; "degree" always refers to this polynomial. Let (Δg)(X) := g(X+1) − g(X). For 1 ≤ n ≤ p−1, Δ maps a polynomial of degree exactly n to one of degree exactly n−1 (the leading coefficient is multiplied by n ≠ 0).

**Lemma 2.2 (degree lemma).** Let N be N(D) or N⁺(D) and j ≥ 1 a class on which θ acts by x_j ↦ x_j + 1. Let N^{(j)} be the subnet obtained by deleting class j. Then the set of j-th components of relations of N is exactly the space of polynomials of degree < a_j, where

a_j = p − (rank_p N − rank_p N^{(j)}) .

Consequently, for N = N(D) with k rows, the following are equivalent: (i) the stage k holds for N, i.e. rank_p N − rank_p N^{(j)} ≥ p−k+1 for all j; (ii) every component of every relation of N has degree ≤ k−2; (iii) N has no relation whose maximal component degree is exactly k−1.

*Proof.* Since θ is an automorphism, (f_i) a relation implies that (f_i(X+1))\_{i ≥ 1} (with f_0 unchanged) is a relation; hence Rel(N) is stable under the operator that applies Δ to the components i ≥ 1 and replaces f_0 by 0, and the projection W_j of Rel(N) to the j-th component is a Δ-stable space of polynomials of degree ≤ p−1. If W_j contains a polynomial of degree n, then applying Δ repeatedly gives polynomials of every degree n, n−1, …, 0 in W_j, so W_j contains all polynomials of degree ≤ n. Hence W_j is the space of polynomials of degree < a_j with a_j = dim W_j. The kernel of the projection is Rel(N^{(j)}), so dim W_j = (| I| p − rank_p N) − ((| I |−1)p − rank_p N^{(j)}).

(i) ⇔ (ii) is now immediate. (ii) ⇒ (iii) is trivial. If (ii) fails, take a relation with maximal component degree n ≥ k−1; note k − 1 ≤ p−1. Applying Δ to all components n−(k−1) times gives a relation of maximal degree exactly k−1. ∎

**Lemma 2.3 (coefficient equations).** Let f be a relation of N(D) all of whose components have degree ≤ n < p. For i ≥ 0 put

E_i(x) := Σ_{j=1}^k f_j^{(i)}(x_j), x ∈ F̄_p^{k},

where f^{(i)} is the i-th formal derivative. Then E_i(D(ℓ) + s𝟏) = 0 for every column ℓ, every s ∈ F̄_p and every i ≥ 0. In particular (f_j')\_j is again a relation.

*Proof.* For fixed ℓ, g(m) := Σ_j f_j(m + D_j(ℓ)) is a polynomial in m of degree ≤ n < p vanishing on F_p, hence the zero polynomial; so are its formal derivatives g^{(i)}(m) = E_i(D(ℓ) + m𝟏). ∎

Suppose the maximal degree is exactly n (2 ≤ n < p) and write f_j = c_j X^n/n! + b_j X^{n−1}/(n−1)! + …. We call c = (c_j) the *leading vector* and J := { j : c_j ≠ 0} its *support*. The first two equations are

E_n: Σ_j c_j = 0, E_{n−1}: Σ_j (c_j x_j + b_j) = 0 .

**Lemma 2.4 (support and normalisation).** (a) | J | ≥ 3. (b) After replacing D by an equivalent matrix (adding constants to rows), we may assume b_j = 0 for all j ∈ J.

*Proof.* (a) c ≠ 0 and Σ c_j = 0 give | J| ≥ 2; if J = { i, j } then E_{n−1} says that c_i(D_i − D_j) is constant, contradicting bijectivity. (b) Replacing D_j by D_j + t_j replaces f_j(X) by f_j(X − t_j), whose X^{n−1}/(n−1)!-coefficient is b_j − c_j t_j. Take t_j = b_j/c_j. ∎

**Lemma 2.5 (three rows).** Let p ≥ 3 and D a 3 × p difference matrix. Every relation of N(D) has all components of degree ≤ 1.

*Proof.* Otherwise, by Lemma 2.2 (with k=3) there is a relation of maximal degree exactly 2, f_j = c_jX²/2 + b_jX + a_j; by Lemma 2.4, J = { 1,2,3 } and we may take b = 0. Use Lemma 2.3 at the representative y := D(ℓ) − D_1(ℓ)𝟏 and relabel the columns so that y_2 = ℓ. Then E_1 gives y_3 = ρ ℓ with ρ = −c_2/c_3, and E_0 gives (c_2 + c_3ρ²)ℓ²/2 + Σ a_j = 0 for all ℓ ∈ F. But c_2 + c_3 ρ² = c_2(c_2+c_3)/c_3 = −c_1c_2/c_3 ≠ 0, and a polynomial of degree 2 has at most 2 roots. ∎

**Lemma 2.6 (the numbers s and d).** Let D be a k × p difference matrix, p ≥ 3, and

Γ := { c ∈ F^k : Σ_j c_j = 0, Σ_j c_j D_j(ℓ) is constant in ℓ } .

(a) Every nonzero c ∈ Γ has support of size ≥ 3. The 3-subnet on rows i,j,l is cyclic iff Γ contains a vector with support exactly { i,j,l }.

(b) Let Rel_n be the space of relations with all degrees ≤ n. For 1 ≤ n ≤ p−1, taking leading vectors embeds Rel_n/Rel_{n−1} into Γ, and Rel_1/Rel_0 ≅ Γ. For n ≥ 2, Δ induces an injection Rel_n/Rel_{n−1} → Rel_{n−1}/Rel_{n−2}.

(c) If k = 4 and N(D) has no cyclic 3-subnet, then dimΓ ≤ 1 and d(N(D)) equals the maximal degree occurring in a relation.

*Proof.* (a) The first statement is the argument of Lemma 2.4(a). By Lemma 2.5, the relations of the 3-subnet have degree ≤ 1; a relation (c_iX + e_i, c_jX+e_j, c_lX+e_l) is non-constant iff (c_i,c_j,c_l) ≠ 0, and then (c_i, c_j, c_l) extended by zeros lies in Γ (equations E_1, E_0) and has support exactly { i,j,l} by the first statement. Conversely such a vector gives a non-constant relation. (b) The equations E_n, E_{n−1} show that the leading vector lies in Γ; it vanishes iff the relation is in Rel_{n−1}. For n=1 every c ∈ Γ occurs. Δ lowers the maximal degree by exactly one. (c) By (a), every nonzero vector of Γ has full support, and a space of vectors in F⁴ in which every nonzero vector has full support has dimension ≤ 1. By (b), each quotient Rel_n/Rel_{n−1} has dimension ≤ 1 and is nonzero exactly for 1 ≤ n ≤ (maximal degree). ∎

### 2.3 Passing to nets with a central translation

**Lemma 2.7 (lifting).** Let D be a k × p difference matrix such that every relation of N(D) has all components of degree ≤ k−2 (i.e. the stage k holds for N(D)). Then the stage k+1 holds for the (k+1)-net N⁺(D): for each of its k+1 subnets N' obtained by deleting a class,

rank_p N⁺(D) − rank_p N' ≥ p − k,

with equality for N' = N(D).

*Proof.* A relation of N⁺(D) is (f_0; f_1, …, f_k) with Σ_{j ≥ 1} f_j(m + D_j(ℓ)) = −f_0(ℓ) for all ℓ, m. For fixed ℓ the left side is a polynomial in m of degree ≤ p−1 which is constant as a function on F_p, hence a constant polynomial; its formal derivative in m vanishes, i.e. (f_1', …, f_k') is a relation of N(D). By hypothesis deg f_j' ≤ k−2, and since deg f_j ≤ p−1 this gives deg f_j ≤ k−1 for j ≥ 1. By Lemma 2.2 applied to N⁺(D), a_j ≤ k, i.e. rank_p N⁺(D) − rank_p N⁺(D)^{(j)} ≥ p−k for j = 1..k.

For the class 0: the map ∂ : Rel(N⁺(D)) → Rel(N(D)), f ↦ (f_1', …, f_k'), has as kernel the relations with f_1, …, f_k constant (then f_0 is the constant −Σ f_j), of dimension k. Hence dim Rel(N⁺(D)) ≤ dim Rel(N(D)) + k and rank_p N⁺(D) − rank_p N(D) ≥ p − k. Finally ∂ is onto: a relation (g_j) of N(D) has degrees ≤ k−2 ≤ p−2, so there are f_j with f_j' = g_j and deg f_j ≤ p−1; then Σ_j f_j(m + D_j(ℓ)) has zero m-derivative and degree ≤ p−1 in m, so it does not depend on m, and f_0(ℓ) can be defined as its negative. So equality holds. ∎

With k=3, Lemmas 2.5 and 2.7 give the stage k=4 for N⁺(D), D a 3× p difference matrix. This is [M91b, Theorem 2] (proved there with group algebras).

## 3. Tools

Notation for Sections 4 and 6. 𝕂 := F̄_p. For a relation with leading vector c and support J, we work in 𝕂^J with

⟨ x, y ⟩ := Σ_{j ∈ J} c_j x_j y_j, q(x) := ⟨ x, x⟩, H := { x ∈ 𝕂^J : Σ_{j ∈ J} c_j x_j = 0 } , H̄ := H/𝕂𝟏 .

For a pair B = { i,j } let φ_{ij} := x_i − x_j and let 𝟏_B be the indicator vector of B. A subset B ⊆ J is *zero-sum* if Σ_{j ∈ B} c_j = 0.

**Lemma 3.1 (the quadratic form).** Suppose c_j ≠ 0 for all j ∈ J and Σ_J c_j = 0. Then 𝟏 ∈ H, the form q is constant on cosets of 𝕂𝟏 in H, and the induced quadratic form q̄ on H̄ (of dimension | J | − 2) is nondegenerate. Everything is defined over F_p.

*Proof.* ⟨ , ⟩ is nondegenerate on 𝕂^J and H = 𝟏^⊥, so H^⊥ = 𝕂𝟏 ⊆ H (as ⟨ 𝟏,𝟏⟩ = Σ c_j = 0), and the radical of ⟨ , ⟩ restricted to H is H ∩ H^⊥ = 𝕂𝟏. For x ∈ H: q(x + s𝟏) = q(x) + 2s⟨ x, 𝟏⟩ + s²⟨𝟏,𝟏⟩ = q(x). ∎

**Lemma 3.2 (Vandermonde).** Let c, y ∈ 𝕂^n and Σ_j c_j y_j^i = 0 for i = 0, …, r. If y takes at most r+1 distinct values, then every block B of the partition of the index set by the value of y is zero-sum. Consequently, if all c_j ≠ 0:

(a) (n=4, r=2, y not constant) either the y_j are pairwise distinct, and then Σ c_j y_j³ ≠ 0; or y = α𝟏 + β𝟏_B for a zero-sum pair B (whose complement is then also a zero-sum pair).

(b) (n=5, r=3, y not constant) either the y_j are pairwise distinct, and then Σ c_j y_j⁴ ≠ 0; or y = α𝟏 + β𝟏_B for a zero-sum pair B.

(c) (n = 5, Σ c_j = 0, p ≠ 2, 3) any two zero-sum pairs share an index, and there are at most three zero-sum pairs. So, up to permutation of indices and a scalar, the zero-sum pairs are: none; { 1,2 } only; { 1,2}, { 1,3 } only; or { 1,2},{ 1,3},{ 1,4}, in which case c is proportional to (1,−1,−1,−1,2).

(d) (n=4, Σ c_j = 0, p ≠ 2) the zero-sum pairs form 0, 1 or 2 complementary couples; in the last case c is proportional, up to permutation, to (1,−1,−1,1).

*Proof.* If the distinct values are v_1, …, v_t (t ≤ r+1) with block sums s_1, …, s_t, then Σ_a s_a v_a^i = 0 for i = 0..t−1, and the Vandermonde matrix is invertible, so all s_a = 0. (a), (b): if the values are pairwise distinct and the next power sum vanished too, the same argument with singleton blocks would give c = 0. Otherwise there are at least two blocks, each zero-sum, hence each of size ≥ 2; for n = 4 this forces sizes (2,2), for n = 5 sizes (2,3). (c) Two disjoint zero-sum pairs would force the fifth coefficient to vanish. Three pairs forming a triangle { 1,2}, { 1,3 }, { 2,3} give 2c_1 = 0. So the pairs form a star; with centre 1 and four pairs, c ∝ (1,−1,−1,−1,−1) has sum −3 ≠ 0. (d) The complement of a zero-sum pair is one; three couples would give c_1 = −c_2 = −c_3 = −c_4 and Σ c_j = −2c_1 ≠ 0. ∎

**Conventions on curves.** A curve is a reduced algebraic set of pure dimension 1 over 𝕂. For an irreducible affine curve Z ⊂ 𝔸^n let Z̃ be the smooth projective model of its function field. The *places at infinity* of Z are the points P of Z̃ at which some coordinate function has a pole; all other points of Z̃ lie over points of Z. Every Z has at least one place at infinity. For a rational function g ≢ 0 on Z and a place P, ord_P g is its order, and the *pole order* is o_P(g) := max(0, −ord_P g). We put ν_P := max_i o_P(x_i) over the coordinates x_i of 𝔸^n; this is the order at P of the equation of the hyperplane at infinity, so that

Σ_{P at infinity } ν_P = deg Z̄ (Z̄ the projective closure ).

A non-constant function on Z̃ has as many zeros as poles, counted with multiplicity (its *degree*). A function without poles is constant.

**Lemma 3.3 (pole count).** Let 𝒞 ⊂ 𝔸^n be an affine curve and G a polynomial. Call a component of 𝒞 *good* if G does not vanish identically on it, and *bad* otherwise. Then the number of points of 𝒞 that lie on a good component and at which G vanishes is at most

Σ_{P} o_P(G),

the sum being over the places at infinity of the good components.

*Proof.* On a good component Z, G is a nonzero rational function on Z̃ whose poles are all at infinity; so the number of its zeros on Z̃ is Σ_{P ∈ Z̃} o_P(G), and over every point of Z where G vanishes there is at least one zero on Z̃. ∎

**The setting of all the proofs.** Given a relation of maximal degree n with leading vector c, Lemma 2.3 gives polynomial equations satisfied by the p lines D(ℓ) + 𝕂𝟏. We write Ω for this set of p columns, regarded as points of 𝕂^k/𝕂𝟏. The linear forms φ_{ij} are well defined on 𝕂^k/𝕂𝟏, and **each φ_{ij} (i ≠ j) restricts to a bijection Ω → F_p**. This is the only way the difference-matrix property is used. In particular the p points of Ω are distinct, and a set on which some φ_{ij} is constant contains at most one point of Ω.

## 4. The stage k = 4

**Theorem A.** Let p ≥ 7 be a prime and D a 4 × p difference matrix over Z_p. Then every relation of N(D) has all components of degree ≤ 2. Equivalently, rank_p N(D) − rank_p N' ≥ p − 3 for every 3-subnet N' of N(D). In particular, if N(D) has no cyclic 3-subnet then d(N(D)) ≤ 2, i.e. rank_p N(D) ≥ 4p−5.

*Proof.* By Lemma 2.2 it suffices to show that there is no relation of maximal degree exactly 3. Suppose there is one:

f_j = c_j X³/6 + b_j X²/2 + a_j X + a_j', c ≠ 0 .

By Lemma 2.3, with A := Σ a_j, A' := Σ a'\_j, the following hold at x = D(ℓ) + s𝟏:

Σ c_j = 0, (L) Σ (c_j x_j + b_j) = 0, (Q) Σ (c_j x_j²/2 + b_j x_j) + A = 0, (C) Σ (c_j x_j³/6 + b_j x_j²/2 + a_j x_j) + A' = 0 .

By Lemma 2.4, | J | ∈ { 3, 4} and we may assume b_j = 0 for j ∈ J.

*Case | J | = 3*, say c_4 = 0, b_1=b_2=b_3 = 0. Use the representative y = D(ℓ) − D_1(ℓ)𝟏, so y_1 = 0, and relabel columns so that y_2 = ℓ. By (L), y_3 = ρℓ + const with ρ = −c_2/c_3. Then (Q) reads

q_2(ℓ) + b_4 y_4 + A = 0, q_2(ℓ) := (c_2ℓ² + c_3 y_3²)/2,

and the coefficient of ℓ² in q_2 is (c_2 + c_3ρ²)/2 = −c_1c_2/(2c_3) ≠ 0. If b_4 = 0, a polynomial of degree 2 vanishes at p points. If b_4 ≠ 0, then y_4 = D_4 − D_1 is a polynomial of degree exactly 2 in ℓ, which is not injective on F_p (ℓ and ℓ_0 − ℓ have the same image for a suitable ℓ_0). Both are contradictions.

*Case | J | = 4*, b = 0. Use Lemma 3.1: H̄ is a plane with a nondegenerate quadratic form q̄. By (L), D(ℓ) ∈ H, and by (Q), q(D(ℓ)) = κ := −2A. So Ω is a set of p points of the conic { w ∈ H̄ : q̄(w) = κ}.

Fix a linear section σ : H̄ → H of the projection. Over 𝕂, q̄ has exactly two isotropic lines; choose generators Ū, V̄ and put U := σ(Ū), V := σ(V̄), ω := ⟨ U, V⟩ ≠ 0. In the coordinates w = uŪ + vV̄ we have q̄(w) = 2ωuv. Let

g(w) := Σ_j (c_j σ(w)\_j³/6 + a_jσ(w)\_j) + A' ,

a polynomial of degree ≤ 3 on H̄. Since σ(w) ∈ D(ℓ) + 𝕂𝟏 when w is the point of column ℓ, equation (C) gives g = 0 on Ω. The coefficient of u³ in g is M(U)/6 and that of v³ is M(V)/6, where M(y) := Σ c_j y_j³.

The vector U is not constant and satisfies Σ c_j U_j^i = 0 for i=0,1,2. By Lemma 3.2(a) there are two possibilities, and likewise for V:

- *(distinct type)* the U_j are pairwise distinct, and then M(U) ≠ 0;
- *(pair type)* U ∈ 𝕂𝟏 + 𝕂𝟏_B for a pair B = { i,j}. Then φ_{ij}(Ū) = 0, so φ_{ij}(w) = vφ_{ij}(V̄) with φ_{ij}(V̄) ≠ 0 (φ_{ij} is a nonzero linear form on H̄, being injective on Ω).

*Subcase κ ≠ 0.* On the conic, v ≠ 0 and u ≠ 0. If U were of pair type, φ_{ij} = vφ_{ij}(V̄) would never vanish on Ω, but φ_{ij} maps Ω onto F_p. So U is of distinct type, and so is V. Parametrise the conic by u = τ, v = κ/(2ωτ), τ ∈ 𝕂^×. Then g becomes a Laurent polynomial in τ with exponents in [−3, 3] and τ³-coefficient M(U)/6 ≠ 0. So τ³ g is a nonzero polynomial of degree ≤ 6, and g has at most 6 zeros on the conic: p ≤ 6.

*Subcase κ = 0.* The conic is the union of the lines 𝕂Ū and 𝕂V̄. On 𝕂Ū: if U is of pair type, φ_{ij} vanishes identically on the line, so the line contains at most one point of Ω; if U is of distinct type, g(uŪ) is a polynomial of degree exactly 3 in u, so the line contains at most 3 points of Ω. The same holds for 𝕂V̄. So p ≤ 6.

Both subcases contradict p ≥ 7. The last sentence of the theorem is Lemma 2.6(c). ∎

*Remark.* The bound p ≥ 7 is what the argument gives. In the subcase κ = 0 with both lines of distinct type one only gets |Ω| ≤ 6.

**Corollary A1.** Let N be a 4-net of prime order p ≥ 7 whose automorphism group has order divisible by p. Then rank_p N − rank_p N' ≥ p−3 for every 3-subnet N'.

*Proof.* By Lemma 2.1(c), N ≅ N(D) with D a 4× p difference matrix (Theorem A applies), or N ≅ N⁺(D) with D a 3× p difference matrix. The latter case is [M91b, Theorem 2]; alternatively Lemmas 2.5 and 2.7. ∎

**Corollary A2.** Let N be a 5-net of prime order p ≥ 7 with a central translation of order p. Then rank_p N − rank_p N' ≥ p − 4 for each of the five 4-subnets N', with equality for the 4-subnet obtained by deleting the direction of the translation.

*Proof.* By Lemma 2.1(b), N ≅ N⁺(D) with D a 4 × p difference matrix. Apply Theorem A and Lemma 2.7. ∎

## 5. The nets of rank 4p − 5 without cyclic 3-subnets

By Theorem A and Lemma 2.6(c), a 4× p difference-matrix net without cyclic 3-subnets has d ∈ { 0,1,2}. The extreme case d = 2 can be described completely.

**Theorem B.** Let p ≥ 7 be a prime.

(a) Let Λ be a proper subgroup of F_p^× containing −1; let β, γ ∈ Λ be such that the six elements ± 1, ±β, ±γ are pairwise distinct; and let F_p = S_1 ⊔ S_2 where 0 ∈ S_1, S_1 ≠ { 0 }, S_2 ≠ ∅, and S_1∖{ 0} and S_2 are unions of cosets of Λ. Put

U := (0, β+γ, 1+γ, 1+β), V := (0, β+γ, β(1+γ), γ(1+β)),

D_j(ℓ) := ℓU_j (ℓ ∈ S_1), D_j(ℓ) := ℓV_j (ℓ ∈ S_2) .

Then D is a 4 × p difference matrix, N(D) has no cyclic 3-subnet, d(N(D)) = 2 and rank_p N(D) = 4p−5.

(b) Conversely, every 4× p difference matrix over Z_p whose net has no cyclic 3-subnet and has d = 2 (i.e. p-rank 4p−5) is equivalent to one of the matrices in (a).

(c) Such matrices exist if and only if (p−1)/2 is composite. Thus they exist for p = 13, 17, 19, 29, 31, 37, 41, 43, … and do not exist for p = 7, 11, 23, 47, 59, …

(The theorem lists representatives; it does not say when two matrices of the list are equivalent.)

*Proof of (a).* Put r_{ij} := (V_i − V_j)/(U_i − U_j). The entries of U are pairwise distinct: they are nonzero because β+γ, 1+γ, 1+β ≠ 0, and distinct because β ≠ 1, γ ≠ 1, β ≠ γ. A direct computation gives

r_{12} = 1, r_{13} = β, r_{14} = γ, r_{23} = −γ, r_{24} = −β, r_{34} = −1 .

(For instance r_{23} = (β+γ − β − βγ)/(β − 1) = −γ.) So all r_{ij} ∈ Λ and r_{ij}S_2 = S_2. The image of D_i − D_j is (U_i−U_j)S_1 ∪ (V_i−V_j)S_2 = (U_i − U_j)(S_1 ∪ r_{ij}S_2) = F_p, so D_i − D_j is a bijection.

Let c_j := ∏\_{i ≠ j}(U_j − U_i)⁻¹. Then Σ_j c_j U_j^i = 0 for i = 0,1,2 (Lagrange interpolation: this is the X³-coefficient of the interpolation polynomial of X^i). Since ∏\_{i ≠ j} r_{ij} = βγ for every j, the vector c is proportional to (∏\_{i ≠ j}(V_j − V_i)⁻¹)\_j, so also Σ_j c_jV_j^i = 0 for i=0,1,2. Hence Σ_j c_j D_j(ℓ)^i = 0 for i = 0,1,2 and all ℓ, and

Σ_j c_j (m + D_j(ℓ))² = 0 for all ℓ, m:

(c_jX²)\_j is a relation of degree 2. If c' ∈ Γ (Lemma 2.6), then Σ c'\_jD_j(ℓ) is constant, equal to its value 0 at ℓ = 0; taking ℓ ∈ S_1 ∖ { 0} and ℓ ∈ S_2 gives c' ⊥ U, V, and c' ⊥ 𝟏. The vectors 𝟏, U, V are linearly independent (compare the coordinates 1, 2, 3, using β ≠ 1 and 1+γ ≠ 0), so Γ is spanned by c, which has full support. By Lemma 2.6(a) there is no cyclic 3-subnet. By Theorem A the maximal degree of a relation is 2, so d = 2 by Lemma 2.6(c).

*Proof of (b).* Let D be such a matrix. By Lemma 2.6(c) there is a relation of maximal degree 2, f_j = c_jX²/2 + a_jX + e_j, and its leading vector c ∈ Γ has full support. By Lemma 2.4(b) we may assume a = 0. Lemma 2.3 gives Σ c_j = 0, Σ c_j D_j(ℓ) = 0 and q(D(ℓ)) = κ := −2Σ e_j. As in the proof of Theorem A, Ω is a set of p points of the plane H̄(F_p) on the conic q̄ = κ, where q̄ is a nondegenerate binary quadratic form over F_p, and every φ_{ij} is a linear form on H̄, defined over F_p, mapping Ω bijectively onto F_p.

*Step 1: the conic is a pair of lines over F_p.* If q̄ is split and κ ≠ 0, the conic has p−1 points. If q̄ is non-split and κ = 0, it has one point. Suppose q̄ is non-split and κ ≠ 0. Choose a linear form ψ so that (φ_{12}, ψ) are coordinates, and write q̄ = λ_1φ_{12}² + λ_2φ_{12}ψ + λ_3ψ² with λ_3 ≠ 0 and δ := λ_2² − 4λ_1λ_3 a non-square. The line φ_{12} = t meets the conic in an F_p-point iff δt² + 4λ_3κ is a square or zero. Since Ω has a point on each of these p lines, χ(δt² + 4λ_3κ) ≥ 0 for all t ∈ F_p (χ the quadratic character), with at most two zeros, so Σ_t χ(δt² + 4λ_3κ) ≥ p−2. But Σ_t (1 + χ(δt² + ε)) is the number of points of the conic z² − δt² = ε (ε ≠ 0), which is p+1 for non-square δ; so the sum is 1 < p−2. Hence q̄ is split and κ = 0: there are U, V ∈ H(F_p), linearly independent modulo 𝟏, with q(U) = q(V) = 0, and

Ω = { uŪ : u ∈ S_1 } ∪ { vV̄ : v ∈ S_2}, S_1 ⊆ F_p, S_2 ⊆ F_p^×, | S_1| + | S_2| = p .

We normalise U_1 = V_1 = 0.

*Step 2: Ω is not contained in a line.* If Ω ⊆ w_0 + F_pW, then every c' with c' ⊥ 𝟏, W lies in Γ; these form a space of dimension ≥ 2, which contains a nonzero vector with a zero coordinate, i.e. (Lemma 2.6(a)) with support of size 3. That is a cyclic 3-subnet, contrary to the hypothesis.

*Step 3: the U_j are pairwise distinct, and so are the V_j.* The argument is the same for both lines (it does not use the convention that the origin is counted in S_1); we give it for U. Suppose U_i = U_j with i ≠ j. Then φ_{ij} vanishes on F_pŪ, so this line (the origin included) contains at most one point of Ω, and at least p−1 points of Ω lie on F_pV̄ ∖ { 0 }; so Ω = (F_p^× V̄) ∪ { P } with P ∈ F_pŪ. By Step 2, P ≠ 0 (otherwise Ω is the line F_pV̄). As U is not constant, there is a pair k,l with U_k ≠ U_l, so φ_{kl}(P) ≠ 0. But φ_{kl} is injective on the p−1 points F_p^×V̄, so it takes there every nonzero value, including φ_{kl}(P). This contradicts injectivity on Ω.

*Step 4: the shape of U and V.* Since c ⊥ 𝟏, U, U² (coordinatewise square) and the U_j are distinct, c is proportional to (∏\_{i ≠ j}(U_j−U_i)⁻¹)\_j; likewise with V. Hence, with r_{ij} := (V_i−V_j)/(U_i−U_j) ≠ 0, the product ∏\_{i ≠ j} r_{ij} does not depend on j:

r_{12}r_{13}r_{14} = r_{12}r_{23}r_{24} = r_{13}r_{23}r_{34} = r_{14}r_{24}r_{34}.

The first equality gives r_{13}r_{14} = r_{23}r_{24}, the last gives r_{13}r_{23} = r_{14}r_{24}; multiplying, r_{13}² = r_{24}². Symmetrically r_{12}² = r_{34}² and r_{14}² = r_{23}². Write r_{34} = ε_1r_{12}, r_{24} = ε_2r_{13}, r_{23} = ε_3r_{14} with signs ε_i. Then r_{13}r_{14} = r_{23}r_{24} gives ε_2ε_3 = 1, and r_{12}r_{14} = r_{23}r_{34} (first = third) gives ε_1ε_3 = 1. So ε_1=ε_2=ε_3 =: ε.

Rescale V (and S_2 inversely) so that r_{12} = 1, and put β := r_{13}, γ := r_{14}. Then V_2 = U_2, V_3 = βU_3, V_4 = γU_4, and the three equations r_{34} = ε, r_{24} = εβ, r_{23} = εγ become

(β − ε)U_3 = (γ − ε)U_4, (1 − εβ)U_2 = (γ − εβ)U_4, (1−εγ)U_2 = (β − εγ)U_3 ,

where U_2, U_3, U_4 are nonzero and pairwise distinct.

*ε = +1 is impossible.* If 1, β, γ are pairwise distinct, the first two equations give U_3 = (γ−1)/(β−1)U_4 and U_2 = (γ−β)/(1−β)U_4, and the third becomes ((1−γ)(γ−β))/(1−β) = ((β−γ)(γ−1))/(β−1), whose right side is the negative of the left; so (1−γ)(γ−β) = 0, a contradiction. If β = 1 ≠ γ the first equation gives U_4 = 0; if γ = 1 ≠ β it gives U_3 = 0; if β = γ ≠ 1 the second gives U_2 = 0. If β = γ = 1 then V = U, but Ū, V̄ are independent.

*ε = −1.* The equations are (1+β)U_3 = (1+γ)U_4, (1+β)U_2 = (β+γ)U_4, (1+γ)U_2 = (β+γ)U_3. If one of 1+β, 1+γ, β+γ vanishes then all three do (e.g. 1+β = 0 forces 1+γ = 0 and β+γ = 0 by the first two equations), which is impossible since p is odd. So all three are nonzero, and U is proportional to (0, β+γ, 1+γ, 1+β). Rescaling U and V by the same factor (and S_1, S_2 inversely) we get exactly the U, V of (a). The U_j being distinct means β ≠ 1, γ ≠ 1, β ≠ γ; together with the three non-vanishing sums, the six elements ±1, ±β, ±γ are pairwise distinct. The values of r_{ij} are those listed in the proof of (a).

*Step 5: the sets S_1, S_2.* The form φ_{ij} takes on Ω the values (U_i−U_j)u (u ∈ S_1) and (V_i − V_j)v (v ∈ S_2). So φ_{ij} is a bijection Ω → F_p iff F_p = S_1 ⊔ r_{ij}S_2. For r_{12} = 1 this says F_p = S_1 ⊔ S_2; then the other five pairs say rS_2 = S_2 for r ∈ { −1, ±β, ±γ}. So S_2 is a union of cosets of Λ := ⟨ −1, β, γ ⟩, hence so is S_1 ∖ { 0 }, and 0 ∈ S_1. By Step 2, S_2 ≠ ∅ and S_1 ≠ { 0 }; hence Λ ≠ F_p^×.

Finally, label the columns by ℓ ∈ F_p = S_1 ⊔ S_2, the column ℓ being the point ℓŪ or ℓV̄. Then D(ℓ) ≡ ℓU or ℓV modulo 𝟏, and adding a suitable function of ℓ to all rows gives the matrix of (a). All operations used were equivalences.

*Proof of (c).* The data of (a) exist iff the cyclic group F_p^× has a proper subgroup Λ of even order ≥ 6 (even order means −1 ∈ Λ; order ≥ 6 is needed and sufficient for choosing β,γ; a proper subgroup has at least two cosets, which is what S_1, S_2 need). That is: p−1 = 2xy with x ≥ 3, y ≥ 2, i.e. (p−1)/2 = xy. A composite number has such a factorisation unless it equals 4, and (p−1)/2 = 4 means p = 9. ∎

*Example.* p = 19, Λ = { 1,7,8,11,12,18} (index 3), β = 7, γ = 8: U = (0,15,9,8), V = (0,15,6,7), S_2 = 2Λ or 2Λ ∪ 4Λ. The p-rank is 71 = 4· 19 − 5 and all four 3-subnets have rank 55 = 3· 19−2 (computed directly). Since 19 ≡ 3 (mod 4), this shows that such nets are not confined to p ≡ 1 (mod 4); the index-2 subgroup (the squares) can be used exactly when p ≡ 1 (mod 4) and p ≥ 13.

## 6. The stage k = 5

**Theorem C.** Let p ≥ 7 be a prime and D a 5 × p difference matrix over Z_p. Then every relation of N(D) has all components of degree ≤ 3. Equivalently, rank_p N(D) − rank_p N' ≥ p−4 for every 4-subnet N' of N(D).

*How it is proved.* By Lemma 2.2, the theorem says that there is no relation of maximal degree exactly 4. Sections 6.1 to 6.6 prove by hand:

> **Proposition 6.0.** Let p ≥ 7 and suppose a 5× p difference matrix has a relation of maximal degree exactly 4 with leading vector c and support J. Then: | J| = 3 implies p ≤ 12; | J | = 4 implies p ≤ 18; | J| = 5 and p ≥ 13 imply p ≤ 23.

This proves Theorem C for p ≥ 29. For p ∈ { 7, 11, 13, 17, 19, 23 } the non-existence of a relation of maximal degree 4 was established by computer (Section 8.2). Using Proposition 6.0, the computation is logically needed only in the following cases: p = 7, 11 (everything); p=13 and p = 17 (| J | = 4 with e ≠ 0, and | J | = 5); p = 19, 23 (| J | = 5). The computations cover all supports for all six primes.

### 6.1 Setup

Let

f_j = c_jX⁴/24 + b_jX³/6 + a_jX²/2 + a_j'X + a_j''

be a relation of maximal degree exactly 4 (p ≥ 7), and A := Σ a_j, A' := Σ a_j', A'' := Σ a''\_j. By Lemma 2.3 the following polynomials vanish at all x ∈ D(ℓ) + 𝕂𝟏:

Σ c_j = 0

(L) Σ (c_jx_j + b_j)

(Q) Σ (c_jx_j²/2 + b_jx_j) + A

(C) Σ (c_jx_j³/6 + b_jx_j²/2 + a_jx_j) + A'

(G) Σ (c_jx_j⁴/24 + b_jx_j³/6 + a_jx_j²/2 + a'\_jx_j) + A''

By Lemma 2.4, | J| ∈ { 3,4,5} and we assume b_j = 0 for j ∈ J. In each case we use (L), (Q), (C) to put Ω on an affine curve, and bound the number of zeros of (G) on it with Lemma 3.3.

### 6.2 Support of size 3: p ≤ 12

Let J = { 1,2,3}, b_1=b_2=b_3=0. Use the representative y = D(ℓ) − D_1(ℓ)𝟏 and relabel the columns so that y_2 = ℓ. As in Section 4, (L) gives y_3 = ρℓ + const, and (Q) gives

b_4y_4 + b_5y_5 = −q_2(ℓ) − A, q_2(ℓ) = (c_2ℓ² + c_3y_3²)/2 of degree exactly 2 .

If b_4 = b_5 = 0, a quadratic polynomial vanishes at p points. If exactly one of b_4, b_5 vanishes, then y_4 or y_5 is a quadratic polynomial in ℓ, not injective. If b_4 + b_5 = 0 ≠ b_4, then y_4 − y_5 = D_4 − D_5 is a quadratic polynomial in ℓ, not injective. So

b_4b_5(b_4+b_5) ≠ 0 .

Substitute y_3 = ρℓ + const and y_5 = −(b_4y_4 + q_2(ℓ) + A)/b_5 into (C) and (G), obtaining polynomials Φ(ℓ, y_4) and G(ℓ, y_4). The points (ℓ, y_4(ℓ)), ℓ ∈ F_p, are p distinct points of the plane curve 𝒞 := { Φ = 0} at which G vanishes.

The terms of (C) are c_2ℓ³/6 + c_3y_3³/6, (b_4y_4² + b_5y_5²)/2, and terms of degree ≤ 1 in y_2, …, y_5. So the coefficient of y_4² in Φ is the constant b_4(b_4+b_5)/(2b_5) ≠ 0, and deg_{y_4}Φ = 2. Consequently y_4 is integral over 𝕂[ℓ] on 𝒞, no component of 𝒞 is a line ℓ = const, the places at infinity are exactly the poles of ℓ, and

Σ_{P at infinity } λ_P ≤ 2, λ_P := o_P(ℓ) ≥ 1 ,

because the degrees of the function ℓ on the components of 𝒞 add up to at most deg_{y_4}Φ.

Fix a place P at infinity with uniformiser τ, λ := λ_P, and let μ := max(o_P(y_4), o_P(y_5)), with y_4 = η_4τ^{−μ} + …, y_5 = η_5τ^{−μ} + …, (η_4,η_5) ≠ 0. By (Q), b_4y_4 + b_5y_5 has pole order exactly 2λ, so μ ≥ 2λ. In (C), the term (b_4y_4²+b_5y_5²)/2 has τ^{−2μ}-coefficient (b_4η_4² + b_5η_5²)/2, and all other terms have pole order ≤ max(3λ, μ) < 2μ. Hence

b_4η_4² + b_5η_5² = 0 .

If μ > 2λ, then also b_4η_4 + b_5η_5 = 0 by (Q), and the two equations give b_4η_4²(b_4+b_5)/b_5 = 0, so η_4 = 0 and then η_5 = 0. Hence μ = 2λ.

In (G) the term (b_4y_4³ + b_5y_5³)/6 has τ^{−6λ}-coefficient (b_4η_4³+b_5η_5³)/6, and all other terms have pole order ≤ 4λ (the quartic terms c_jy_j⁴/24, j = 2,3, and the terms a_jy_j²/2). If b_4η_4³ + b_5η_5³ = 0, then (b_4, b_5) is a nonzero solution of a 2× 2 system with determinant η_4²η_5²(η_5−η_4); but η_4 = 0 or η_5 = 0 forces η_4=η_5 = 0, and η_4 = η_5 ≠ 0 forces b_4+b_5 = 0. So o_P(G) = 6λ_P exactly.

In particular G vanishes identically on no component, and Lemma 3.3 gives p ≤ Σ_P 6λ_P ≤ 12.

### 6.3 Support of size 4: p ≤ 18

Let J = { 1,2,3,4}, c_5 = 0, b_1 = … = b_4 = 0, e := b_5. We use Lemma 3.1 for c|\_J: H ⊂ 𝕂⁴, the plane H̄, a section σ, isotropic generators Ū, V̄, U = σ(Ū), V = σ(V̄), ω = ⟨ U, V⟩ ≠ 0, coordinates w = uŪ + vV̄, q̄(w) = 2ωuv, exactly as in the proof of Theorem A. Put M_{30} := Σ_J c_jU_j³, M_{03} := Σ_J c_jV_j³. By Lemma 3.2(a), M_{30} ≠ 0 iff the U_j are pairwise distinct ("distinct type"), and otherwise U ∈ 𝕂𝟏 + 𝕂𝟏_B for a zero-sum pair B ⊂ J ("pair type"); in the latter case Σ_J c_jU_j⁴ = 0 as well, and φ_B(w) = vφ_B(V̄).

**6.3.1 The case e = 0: p ≤ 12.** Here deg f_5 ≤ 2. If a_5 = 0, then f_5' is the constant a_5', and (f_1', f_2', f_3', f_4' + a_5') is a relation of the net of the rows 1..4 (Lemma 2.3) of maximal degree 3, contradicting Theorem A. So a_5 ≠ 0.

By (L) and (Q), D_J(ℓ) ∈ H and q(D_J(ℓ)) = κ := −2A, so Ω maps injectively (via φ_{12}) to p points of the conic q̄ = κ in H̄. For a point w of column ℓ, the representative with x_J = σ(w) has, by (C),

x_5 = T(w) := −(Σ_J (c_jσ(w)\_j³/6 + a_jσ(w)\_j) + A')/a_5 ,

a polynomial of degree ≤ 3 with u³-coefficient −M_{30}/(6a_5) and v³-coefficient −M_{03}/(6a_5). Substituting into (G) gives a polynomial G(w) of degree ≤ 6 vanishing on Ω:

G(w) = Σ_J(c_jx_j⁴/24 + a_jx_j²/2 + a_j'x_j) + a_5T²/2 + a_5'T + A'', x_J = σ(w) .

The coefficient of u⁶ in G is M_{30}²/(72a_5), of v⁶ it is M_{03}²/(72a_5); these come from a_5T²/2, all other terms having degree ≤ 4.

If κ ≠ 0: as in Section 4, pair type is impossible for U and for V (φ_B would not vanish on Ω). With u = τ, v = κ/(2ωτ), G is a Laurent polynomial in τ with exponents in [−6,6] and nonzero τ⁶-coefficient, so it has at most 12 zeros.

If κ = 0: on the line 𝕂Ū there is at most one point of Ω if U is of pair type, and at most 6 if it is of distinct type (G(uŪ) has degree exactly 6). The same holds for 𝕂V̄.

In all cases p ≤ 12.

**6.3.2 The case e ≠ 0.** Now (L) reads Σ_J c_jx_j = −e. Fix x⁰ ∈ F_p⁴ with Σ_J c_jx⁰_j = −e. Every column has a unique w ∈ H̄ such that x_J = x⁰ + σ(w) is a representative, and distinct columns have distinct w. By (Q),

x_5 = S(w) := −(q(x⁰ + σ(w))/2 + A)/e = −(ω/e)uv + ( terms of degree ≤ 1) .

Substituting into (C) and (G) gives polynomials C(u,v) of degree 4 and G(u,v) of degree ≤ 6:

C = Σ_J (c_jx_j³/6 + a_jx_j) + eS²/2 + a_5S + A', G = Σ_J(c_jx_j⁴/24 + a_jx_j²/2 + a_j'x_j) + eS³/6 + a_5S²/2 + a_5'S + A'' .

The top form of C is (ω²/(2e))u²v² ≠ 0. The cubic part of Σ_J c_jx_j³/6 is (M_{30}u³ + 3M_{21}u²v + 3M_{12}uv² + M_{03}v³)/6. The points of Ω are p distinct points of the plane quartic 𝒞 := { C = 0} at which G vanishes.

*Places at infinity of 𝒞.* For a place P put α := −ord_P(u), β := −ord_P(v) (possibly ≤ 0, or −∞). At a place at infinity max(α,β) > 0. If α = β > 0, the term u²v² of C has pole order 4α and every other term at most 3α, which is impossible. So either α > β (centre [1:0:0]) or β > α (centre [0:1:0]). Since the top form u²v² vanishes to order 2 at each of these two points of the line at infinity,

Σ_{P over [1:0:0]} ν_P ≤ 2, Σ_{P over [0:1:0]}ν_P ≤ 2 , ν_P = max(α,β).

Let P be a place over [1:0:0], so α > 0, α > β, ν_P = α.

- *First kind: β > 0.* Then o_P(S) = α+β exactly. In C the term eS²/2 has pole order exactly 2α+2β. The terms u²v, uv², v³, the terms of degree ≤ 2 of Σ_J c_jx_j³, and a_5S, a_jx_j have pole orders 2α+β, α+2β, 3β, ≤ 2α, α+β, ≤ α, all smaller than 2α + 2β. The only remaining term is M_{30}u³/6, of pole order 3α if M_{30} ≠ 0. For the poles to cancel we need M_{30} ≠ 0 and 3α = 2α+2β. So

M_{30} ≠ 0, α = 2β =: 2λ .

In G, the term eS³/6 has pole order exactly 9λ, while Σ_J c_jx_j⁴/24 has pole order ≤ 4α = 8λ and a_5S²/2 has 6λ. Hence o_P(G) = 9λ = (9/2)ν_P exactly.

- *Second kind: β ≤ 0.* Then o_P(S) ≤ α, and in C every term other than M_{30}u³/6 has pole order ≤ 2α. Hence M_{30} = 0, U is of pair type, the coefficient of u⁴ in Σ_J c_jx_j⁴ vanishes, and all terms of G have pole order ≤ 3α: o_P(G) ≤ 3ν_P. Moreover v has no pole at P.

The same holds over [0:1:0] with U and V exchanged. So all places over [1:0:0] are of the first kind if M_{30} ≠ 0 and of the second kind if M_{30} = 0.

By Lemma 3.2(d) there are three cases.

*(i) c|\_J has no zero-sum pair.* Then M_{30}M_{03} ≠ 0, all places at infinity are of the first kind, G vanishes identically on no component, and by Lemma 3.3, p ≤ (9/2)Σ_Pν_P ≤ 18.

*(ii) c|\_J has exactly one couple of complementary zero-sum pairs*, say { 1,2}, { 3,4}. Then 𝟏_{12} ∈ H and q(𝟏_{12}) = 0, so one isotropic line is spanned by the class of 𝟏_{12}; call it Ū. The other, V̄, is of distinct type: if V ∈ 𝕂𝟏+𝕂𝟏_{B'} for a zero-sum pair B', then B' is { 1,2} or { 3,4} (there is only one couple), and 𝟏_{34} = 𝟏 − 𝟏_{12} gives V̄ ∈ 𝕂Ū, which is false. So the places over [0:1:0] are of the first kind and contribute at most (9/2)· 2 = 9 to the sum in Lemma 3.3, and the places over [1:0:0] are of the second kind. A bad component has only places of the second kind over [1:0:0]; on it v has no pole, so v is constant, and then φ_{12} = φ_{12}(x⁰) + vφ_{12}(V̄) is constant (as U_1 = U_2): a bad component contains at most one point of Ω. Each place P of the second kind therefore accounts for at most 3ν_P points of Ω, whether its component is good (o_P(G) ≤ 3ν_P) or bad (at most one point for the whole component, and ν_P ≥ 1). Hence p ≤ 9 + 3· 2 = 15, so p ≤ 13.

*(iii) c|\_J is proportional to (1,−1,−1,1).* Scale the relation so that c|\_J = (1,−1,−1,1); still e ≠ 0. Put P := D_1 − D_2 and R := D_1 − D_3 (bijections of F_p). By (L), D_4 = D_1 − P − R − e. Then

D_1² − D_2² − D_3² + D_4² = −2eD_1 + 2PR + 2e(P+R) + e²,

and (Q), i.e. (1/2)(D_1²−D_2²−D_3²+D_4²) + eD_5 + A = 0, gives with k_0 := −e/2 − A/e:

D_5 − D_2 = −R(P+e)/e + k_0, D_5−D_3 = −P(R+e)/e + k_0, D_5 − D_4 = −PR/e + k_0 + e .

D_5 − D_2 takes the value k_0 at the column where R = 0 and at the column where P = −e; being a bijection, these are the same column ℓ_a. Likewise the column where P = 0 and the column where R = −e coincide; call it ℓ_b. D_5 − D_4 takes the value k_0 + e at ℓ_a (R=0) and at ℓ_b (P = 0), so ℓ_a = ℓ_b, and then P(ℓ_a) = −e and P(ℓ_a) = 0. This contradicts e ≠ 0. So case (iii) does not occur for any p.

Altogether, a support of size 4 forces p ≤ 18.

### 6.4 Support of size 5: the curve and the count

Now b = 0 and all c_j ≠ 0. By Lemma 3.1, H̄ has dimension 3 and q̄ is nondegenerate. Fix a section σ : H̄ → H. By (L) and (Q), Ω is a set of p distinct points of the quadric surface

𝒬_κ := { w ∈ H̄ : q̄(w) = κ}, κ := −2A ,

which is irreducible (a nondegenerate ternary form minus a constant). Let C(w) and G(w) be the polynomials (C) and (G) evaluated at x = σ(w); they have degrees ≤ 3 and ≤ 4 with top forms Σ c_jσ(w)\_j³/6 and Σ c_jσ(w)\_j⁴/24, and they vanish on Ω. Let

E := 𝒬_κ ∩ { C = 0 } ⊇ Ω .

**Claim 1: C does not vanish identically on 𝒬_κ; hence E is a curve, and the sum of ν_P over all places at infinity of E is at most 6.**

Suppose C vanishes on 𝒬_κ. Then q̄ − κ divides C (it is an irreducible polynomial), so the cubic form of C is a multiple of q̄ (possibly zero); equivalently, on H, the cubic form Σ c_jx_j³ equals λ(x)q(x) for a linear form λ (note that Σ c_j(x_j+s)³ = Σ c_jx_j³ + 3sq(x) on H). Substitute x_i = s_i/c_i and d_i := 1/c_i: on { Σ s_i = 0} we have q = Σ d_is_i² and Σ c_jx_j³ = Σ d_i²s_i³. By Lemma 3.2(c) we can choose four indices no two of which form a zero-sum pair (delete the centre of the star; if there is no zero-sum pair delete any index). For three of them, i,j,l, restrict to s = (α', β', −α'−β') supported on { i,j,l}:

d_i²α'³ + d_j²β'³ − d_l²(α'+β')³ = λ(α',β')(d_iα'² + d_jβ'² + d_l(α'+β')²).

Setting β' = 0 and using d_i + d_l ≠ 0 gives λ(α', 0) = (d_i − d_l)α'; likewise λ(0,β') = (d_j−d_l)β'. Comparing the coefficients of α'²β': −3d_l² = 2d_l(d_i−d_l) + (d_j−d_l)(d_i+d_l), i.e.

d_id_j + d_id_l + d_jd_l = 0 .

Subtracting this for { i,j,l} and { i,j,l'} gives (d_i+d_j)(d_l − d_{l'}) = 0, so d_l = d_{l'}; hence the four d's are all equal, and then 3d² = 0, a contradiction.

So E is the intersection of an irreducible quadric with a cubic surface not containing it: a curve whose projective closure has degree ≤ 6 (Bézout). The statement on Σ ν_P follows from the conventions of Section 3.

**Claim 2 (types of places).** Let P be a place at infinity of E, ν = ν_P, and w = yτ^{−ν} + … with y ∈ H̄ ∖ { 0}. Put ỹ := σ(y). Then exactly one of the following holds:

- *(g-type)* the ỹ_j are pairwise distinct, and o_P(G) = 4ν_P exactly;
- *(𝟏_B-type)* ỹ ∈ 𝕂𝟏 + 𝕂𝟏_B for a zero-sum pair B, and o_P(G) ≤ 4ν_P − 1.

Indeed, ỹ ∈ H is not constant, and the coefficients of τ^{−2ν} in q̄(w) = κ and of τ^{−3ν} in C(w) = 0 give Σ c_jỹ_j² = Σ c_jỹ_j³ = 0. So Σ c_jỹ_j^i = 0 for i = 0..3 and Lemma 3.2(b) applies. The coefficient of τ^{−4ν} in G is Σ c_jỹ_j⁴/24, which is nonzero in the first case and zero in the second.

In particular every place of a bad component is of 𝟏_B-type.

**Claim 3 (the count).** If every bad component of E contains at most one point of Ω, then p ≤ 23.

By Lemma 3.3, the number of points of Ω on good components is at most Σ 4ν_P over the places of good components. Each bad component has a place at infinity, with 4ν_P ≥ 1. So p = |Ω| ≤ Σ_P 4ν_P ≤ 24.

If c has no zero-sum pair, there are no 𝟏_B-type places, hence no bad components, and p ≤ 23. It remains to verify the hypothesis of Claim 3 when zero-sum pairs exist.

### 6.5 Places of pair type

Let B = { 1,2} be a zero-sum pair, c_2 = −c_1; then c_3 + c_4 + c_5 = 0. Use the following linear forms, which are invariant under x ↦ x + s𝟏:

t := x_1 − x_2, s := x_1+x_2−2x_5, y_3 := x_3 − x_5, y_4 := x_4−x_5 .

Take σ to be the section with x_5 = 0, so x_1 = (s+t)/2, x_2 = (s−t)/2, x_3 = y_3, x_4 = y_4. With Q_i := c_3y_3^i + c_4y_4^i, A_{12} := a_1+a_2, A_{12}' := a_1' + a_2', the equations become

(L) c_1t + c_3y_3 + c_4y_4 = 0

(Q) c_1ts + Q_2 = κ

(C) c_1t(3s²+t²)/24 + Q_3/6 + A_{12}s/2 + (a_1−a_2)t/2 + a_3y_3 + a_4y_4 + A' = 0

(G) c_1ts(s²+t²)/48 + Q_4/24 + A_{12}(s²+t²)/8 + (a_1−a_2)st/4 + (a_3y_3²+a_4y_4²)/2 + A_{12}'s/2 + (a_1'−a_2')t/2 + a_3'y_3 + a_4'y_4 + A''

(using x_1² − x_2² = ts, x_1³ − x_2³ = t(3s²+t²)/4, x_1⁴−x_2⁴ = ts(s²+t²)/2). (t, y_3, s) are coordinates on H̄. We also need:

> (∗) If c_3η_3 + c_4η_4 = 0 and (η_3,η_4) ≠ 0, then c_3η_3² + c_4η_4² = −c_3c_5η_3²/c_4 ≠ 0.

**Lemma T.** Let P be a place at infinity of E of 𝟏_{12}-type and ν := ν_P. Then:

1. o_P(s) = ν, and t, y_3, y_4 have no pole at P. Hence φ_{12} and all differences x_i − x_j with i,j ∈ { 3,4,5} are regular at P.
2. ord_P(c_1ts + 4A_{12}) ≥ ν; in particular ord_P(t) ≥ ν.
3. If G vanishes identically on the component of P, then A_{12} = 0 and ord_P(t) ≥ 2ν. (If A_{12} ≠ 0, then o_P(G) = 2ν.)

The same statements hold for any zero-sum pair { i,j } in place of { 1,2}, with t replaced by φ_{ij} and { 3,4,5} by the complement of { i,j}; the proof only uses c_i + c_j = 0 and that the three other coefficients are nonzero.

*Proof.* The leading vector of w at P is proportional to the class of 𝟏_{12}, whose coordinates are (t,y_3,s) = (0,0,2). So o_P(s) = ν, and μ := −ord_P(t) and m' := max(−ord_P y_3, −ord_Py_4) are both < ν.

(1) Suppose μ > 0. In (Q), c_1ts has pole order exactly μ+ν, so Q_2 has pole order μ+ν, and therefore 2m' ≥ μ + ν > 2μ. So m' > μ; by (L) the leading coefficients (η_3,η_4) of (y_3,y_4) at τ^{−m'} satisfy c_3η_3+c_4η_4 = 0; by (∗), Q_2 has pole order exactly 2m'; so m' = (μ+ν)/2 < ν. Now in (C) the term c_1ts²/8 has pole order exactly μ+2ν, while the others have pole orders 3μ, ≤ 3m' = (3/2)(μ+ν), ν, ≤ max(μ,m'), all < μ + 2ν. This is impossible; so μ ≤ 0.

Suppose m' > 0 (and μ ≤ 0). By (L), c_3y_3 + c_4y_4 = −c_1t is regular, so c_3η_3+c_4η_4 = 0 and, by (∗), Q_2 has pole order exactly 2m' > 0. By (Q), c_1ts has pole order exactly 2m'; in particular t ≢ 0 and μ = 2m' − ν. In (C) the term c_1ts²/8 has pole order exactly 2m'+ν, while the others have pole orders ≤ 0 (t³), ≤ 3m' (Q_3), ν (A_{12}s), ≤ m'; all are < 2m'+ν because m' < ν. Impossible; so m' ≤ 0.

(2) Now t, y_3,y_4 are regular at P, so c_1ts = κ − Q_2 is regular, and (C) reads s·(c_1ts/8 + A_{12}/2) = ( regular ). As s has a pole of order ν, c_1ts/8 + A_{12}/2 vanishes to order ≥ ν. Since ts is regular, ord_P t ≥ ν.

(3) In (G), the terms c_1t³s/48 = c_1t²(ts)/48, (a_1−a_2)st/4, Q_4, A_{12}t²/8 and those of degree ≤ 2 in t,y_3,y_4 are regular, and A_{12}'s/2 has pole order ν. So

G = s²(c_1ts/48 + A_{12}/8) + O(τ^{−ν}) = (A_{12}/24)s² + O(τ^{−ν}),

using (2): c_1ts/48 + A_{12}/8 = −A_{12}/12 + A_{12}/8 + O(τ^{ν}). If A_{12} ≠ 0 this has pole order exactly 2ν. If G ≡ 0 on the component, then A_{12} = 0, and (2) gives ord_P(ts) ≥ ν, i.e. ord_P t ≥ 2ν. ∎

### 6.6 Support of size 5 with zero-sum pairs: bad components

By Lemma 3.2(c) there are three cases. Let Z be a bad component of E. All its places at infinity are of 𝟏_B-type for zero-sum pairs B. For j ∈ { 2,3,4} let t_j := φ_{1j} and

N_j := Σ ν_P over the places of Z of 𝟏_{1j} −type .

A place cannot be of two types. If P is of 𝟏_{1i}-type with i ≠ j, then t_j = x_1 − x_j takes the value 1 on 𝟏_{1i}, so t_j has a pole of order exactly ν_P at P. If P is of 𝟏_{1j}-type, then by Lemma T, t_j is regular at P and vanishes there to order ≥ 2ν_P.

**(a) The only zero-sum pair is { 1,2}.** All places of Z are of 𝟏_{12}-type, so t_2 = φ_{12} has no pole on Z̃ and is constant on Z. Hence Z contains at most one point of Ω, and Claim 3 gives p ≤ 23.

**(b) The zero-sum pairs are { 1,2} and { 1,3}.** If t_2 is not constant on Z, its degree is N_3 (poles) and at least 2N_2 (zeros): N_3 ≥ 2N_2. If t_3 is not constant, N_2 ≥ 2N_3. If neither were constant we would get N_2 = N_3 = 0, i.e. Z would have no place at infinity. So t_2 or t_3 is constant on Z, Z contains at most one point of Ω, and p ≤ 23.

**(c) The zero-sum pairs are { 1,2}, { 1,3}, { 1,4}; c = (1,−1,−1,−1,2) after scaling.** Here we assume p ≥ 13. If one of t_2,t_3,t_4 is constant on Z, then Z contains at most one point of Ω. Suppose none is constant. Counting poles and zeros of t_2, t_3, t_4:

N_3 + N_4 ≥ 2N_2, N_2+N_4 ≥ 2N_3, N_2+N_3 ≥ 2N_4 .

Adding the three gives equality in each, so N_2 = N_3 = N_4 =: N, and moreover the zeros of t_j are exactly the places of 𝟏_{1j}-type, with order exactly 2ν_P. As 3N ≤ Σν_P ≤ 6 and N ≥ 1, we have N ∈ { 1,2}.

Put z_j := 2(x_5 − x_j) for j = 2,3,4. From (L), i.e. x_1 − x_2−x_3−x_4+2x_5 = 0, we get t_2+t_3+t_4 = 2(x_1−x_5) and

z_2 = t_2 − t_3 − t_4, t_2 = −(z_3+z_4)/2 ( and cyclically ),

and (Q), i.e. x_1²−x_2²−x_3²−x_4²+2x_5² = κ, becomes (take x_5 = 0, x_j = −z_j/2, x_1 = −(z_2+z_3+z_4)/2)

z_2z_3+z_2z_4+z_3z_4 = 2κ, equivalently 4t_3t_4 = z_2²+2κ .

By Lemma T(1), z_2 is regular at places of 𝟏_{13}- and 𝟏_{14}-type (the indices 2 and 5 lie in the complement of the pair), and at a place of 𝟏_{12}-type it has a pole of order exactly ν_P (x_5−x_2 = −1 on 𝟏_{12}). So z_2 has degree N on Z; similarly z_3, z_4.

*N = 1 is impossible.* Then z := z_2 has degree 1, so Z̃ ≅ ℙ¹ with coordinate z, and there is exactly one place of each type, with ν = 1: P_2 = { z = ∞}, P_3 = { z = ρ_3}, P_4 = { z = ρ_4}, ρ_3 ≠ ρ_4. From the divisors (double zero at P_j, simple poles at the other two):

t_3 = β_3((z−ρ_3)²)/(z−ρ_4), t_4 = β_4((z−ρ_4)²)/(z−ρ_3), t_2 = δ/((z−ρ_3)(z−ρ_4)) .

4t_3t_4 = z²+2κ gives 4β_3β_4 = 1 and ρ_3 = −ρ_4 =: ρ ≠ 0. Substituting into z = t_2−t_3−t_4 and clearing denominators:

z(z²−ρ²) = δ − β_3(z−ρ)³ − β_4(z+ρ)³ .

The coefficients of z³ and z² give β_3+β_4 = −1 and β_3 = β_4, so β_3=β_4 = −1/2; the coefficient of z then gives −ρ² = 3ρ², so ρ = 0. Contradiction.

*N = 2 is impossible for p ≥ 13.* Then Σ_{P ∈ Z}ν_P = 6, so Z is all of E: E is irreducible, G ≡ 0 on E, and Ω ⊆ E. The relation has coefficients in F_p and the section σ may be taken over F_p, so E is defined over F_p (and it is irreducible over 𝕂). The functions z_2,z_3 have degree 2 on E, and (z_2,z_3,z_4) are affine coordinates on H̄. On E we have z_4(z_2+z_3) = 2κ − z_2z_3 with z_2+z_3 = −2t_4 ≢ 0, so the function field of E is 𝕂(z_2,z_3), and ψ := (z_2,z_3) maps E birationally onto a curve Γ ⊂ ℙ¹×ℙ¹ of bidegree (2,2), defined over F_p. Such a curve has arithmetic genus 1, so the genus g of E is 0 or 1.

Since z_2 = −2φ_{25} is a bijection Ω → F_p, for every v ∈ F_p there is a point x_v ∈ Ω ⊆ E(F_p) with z_2(x_v) = v, and ψ(x_v) ∈ Γ(F_p). If ψ(x_v) is a nonsingular point of Γ, the unique place of Ẽ above it is F_p-rational; the fibre z_2 = v on Ẽ is an F_p-rational divisor of degree 2 containing a rational place, so it consists of two rational places or of one rational place with multiplicity 2 (a ramification point of z_2).

- g = 1: Γ is nonsingular and z_2 has at most 4 ramification points (Hurwitz). So Ẽ has at least 2p−4 rational places. The Hasse-Weil bound gives 2p−4 ≤ p+1+2√p, i.e. p ≤ 11.
- g = 0: Γ has exactly one singular point, which lies over at most one v; z_2 has 2 ramification points; and Ẽ has p+1 rational places. So 2(p−1) − 2 ≤ p+1, i.e. p ≤ 5.

Both contradict p ≥ 13.

So in case (c), for p ≥ 13, every bad component contains at most one point of Ω, and Claim 3 gives p ≤ 23.

This completes the proof of Proposition 6.0: | J| = 3 ⇒ p ≤ 12 (6.2); | J| = 4 ⇒ p ≤ 18 (6.3); | J | = 5 and p ≥ 13 ⇒ p ≤ 23 (6.4 to 6.6). ∎

## 7. Consequences of Theorem C

**Corollary C1.** Let N be a 5-net of prime order p ≥ 7 whose automorphism group has order divisible by p. Then rank_p N − rank_pN' ≥ p−4 for every 4-subnet N'.

*Proof.* By Lemma 2.1(c) (5 < p), either N ≅ N(D) with D a 5× p difference matrix (Theorem C), or N has a central translation of order p (Corollary A2). ∎

**Corollary C2.** Let N be a 6-net of prime order p ≥ 7 with a central translation of order p. Then rank_pN − rank_pN' ≥ p−5 for each of the six 5-subnets N', with equality for the 5-subnet obtained by deleting the direction of the translation.

*Proof.* Lemma 2.1(b), Theorem C and Lemma 2.7 with k = 5. ∎

Corollary A2 and the part of Corollary C1 that rests on it are proved entirely by hand. Corollary C2 and the difference-matrix part of Corollary C1 inherit the status of Theorem C: by hand for p ≥ 29, computer-assisted for 7 ≤ p ≤ 23.

**What is not proved.** Nothing is claimed for nets of prime order without an automorphism of order p; in particular the stage k=4 for general 4-nets of prime order without a cyclic 3-subnet remains open. Within the difference-matrix family, the stages k ≥ 6 are not treated. The method uses in an essential way that every parallel class carries a bijective coordinate in which all relations are polynomials of low degree.

## 8. Computations

Three sets of programs exist: the original ones (`code/author/difference-matrix/`, `code/author/difference-matrix-k5/`), independent re-implementations written without reading the original code (`code/independent/difference-matrix/`, `code/independent/difference-matrix-k5/`), and a third set of direct rank computations written for the final check (`code/independent/difference-matrix-direct/`). In this repository they are under `code/author/` (the first set) and `code/independent/` (the other two). All runs are short: the whole of Section 8.2(b) takes less than a minute on one core.

Normal form used for exhaustive enumeration: every k× p difference matrix is equivalent to one with rows 0, ℓ, σ_3 < σ_4 < … (lexicographic order) and σ_i(0) = 0. "All matrices" below means all matrices in this normal form.

### 8.1 Stage k = 4 and Theorem B (corroboration; the proofs do not depend on these)

| What | Range | Method and files | Result |
|---|---|---|---|
| All 4× p difference matrices; rank of the net and of its four 3-subnets | p = 7 (10 matrices), p = 11 (2016), p = 13 (395242) | Direct Gaussian elimination on incidence matrices; `code/independent/difference-matrix/vd.cpp`, `vd2.cpp` | Minimum of rank_pN − rank_pN' is p−3; no violation. Numbers of nets by (d, number of cyclic 3-subnets): p=7: (3,4) 10. p = 11: (1,0) 132, (1,1) 1848, (3,4) 36. p=13: (0,0) 389480, (1,0) 819, (1,1) 4836, (2,0) 52, (3,4) 55. |
| 4× p difference matrices having an affine dependency of the four rows with all coefficients nonzero (this contains all nets with no cyclic 3-subnet and d ≥ 1) | p = 7, 11, 13, 17 (80, 840, 2842, 34662 matrices in a second normal form) | Enumeration `code/author/difference-matrix/enum4.cpp`, `enum4b.cpp`; ranks `code/author/difference-matrix/rankds.cpp`, `check_enum.py` | No net with no cyclic 3-subnet and d ≥ 3. The nets with (2,0): 0, 0, 104, 408. |
| Comparison of the (2,0) nets with the list of Theorem B | p = 7, 11, 13, 17 (original, `code/author/difference-matrix/check_r.py`); p = 13 (independent, `code/independent/difference-matrix/t2check.py`) | Normal forms of all matrices of Theorem B(a), compared as sets | Equal as sets: 0, 0, 104, 408 in the normal form of `code/author/difference-matrix/`; 52 in the normal form of `code/independent/difference-matrix/` for p=13 (the two counts refer to different normal forms and are not comparable with each other). |
| Matrices of Theorem B(a), rank computed directly | p = 13 (16), 17 (48), 19 (48), 29 and 31 (60 random each) | `code/independent/difference-matrix/t2check.py` | All are difference matrices, with no cyclic 3-subnet and rank 4p−5. |
| Corollary A2: N⁺(D) for all 4 × p matrices D | p = 7 (10), p = 11 (2016) | `code/independent/difference-matrix/vd.cpp`; also `code/author/difference-matrix/central5.py` | rank_pN⁺(D) = rank_pN(D) + p − 4; minimum difference to the five 4-subnets is p−4. |
| 4-nets N⁺(D), D a 3× p matrix ([M91b, Theorem 2]) | p = 7 (19), p = 11 (3441) | `code/independent/difference-matrix/vd.cpp` | Minimum rank difference p−3. |

### 8.2 Stage k = 5 (part of the proof of Theorem C for p ≤ 23)

**(a) Exhaustive enumeration of all 5× p difference matrices, p = 7, 11, 13.**

- `code/author/difference-matrix-k5/bf5.cpp`: for each matrix, the dimension of the space of relations of degree ≤ 4 is compared with that of degree ≤ 3 by linear algebra on the coefficient equations (this uses Lemmas 2.2 and 2.3). Numbers of matrices: 10, 788, 7250. Matrices with a relation of maximal degree 4: **0**. The same conclusion for all k× p matrices, k ≤ p ≤ 13, was obtained with a different program, `code/author/difference-matrix/cliq.cpp`.
- `code/independent/difference-matrix-k5/vbf.py` (independent, no theory: direct ranks of the 5-net and its five 4-subnets), p = 7 and 11: the minimum of rank_pN − rank_pN' is p−4; no violation. For p = 11: 84 nets with all five differences equal to 7, 220 with differences (8,8,8,8,10), 484 with all equal to 9. Also `code/author/difference-matrix/indep_k.py` (direct ranks, p=7 and p = 11).
- `code/independent/difference-matrix-direct/direct13.cpp` (independent, no theory: it enumerates the matrices itself and computes the ranks of the 5-net and of its five 4-subnets by Gaussian elimination on the incidence matrices), p = 7, 11, 13: 10, 788, 7250 matrices; the minimum of rank_pN − rank_pN' is p−4; no violation. For p = 13 the sorted difference patterns are (9,9,9,9,9): 490, (10,10,10,10,10): 260, (10,10,10,10,11): 780, (10,10,10,10,12): 1300, (11,11,11,11,11): 2860, (11,11,11,12,12): 1560. So for p ≤ 13 Theorem C is confirmed without any use of Section 2. `code/independent/difference-matrix-direct/chk.py` (Python) repeats p = 7, 11 for k = 4 and k = 5 with the same results as in the tables.

**(b) Search for a relation of maximal degree 4, p = 7, 11, 13, 17, 19, 23.** Programs: `code/author/difference-matrix-k5/k5srch.cpp` and, independently, `code/independent/difference-matrix-k5/vsrch.cpp`.

The search uses only Section 2 and the normalisations of Section 6.1: b_j = 0 on J; the column representative with x_1 = 0; a global scalar D → λD and the scaling of the relation; a shift of a row outside J. For each leading vector c (up to scalar and permutation) and each value of the remaining discrete parameters, the columns are chosen one at a time for φ_{12} = 0, 1, 2, … by depth-first search. A column is admissible if it satisfies (L) and (Q), if the ten differences φ_{ij} take new values, and if the linear system given by (C) and (G) in the still unknown coefficients (a_j, a_j', A'') remains solvable. Four types:

- type 2: | J | = 5, κ ∈ { 0, 1, a non−square };
- type 1: | J | = 4, e ≠ 0, normalised to e = 1, A = 0;
- type 0: | J | = 4, e = 0, κ ∈ { 0, 1, a non−square };
- type 3: | J | = 3, b_4 = 1, b_5 ∈ F_p, A = 0. (The subcase b_4 = b_5 = 0 is excluded by the one-line argument at the beginning of Section 6.2 and is not searched.)

Number of parameter cases, and number of difference matrices with a relation of maximal degree 4 found:

| p | type 2 | type 1 | type 0 | type 3 |
|---|---|---|---|---|
| 7 | 18 cases, 0 found | 4, 0 | 12, 0 | 14, 0 |
| 11 | 57, 0 | 8, 0 | 24, 0 | 22, 0 |
| 13 | 84, 0 | 11, 0 | 33, 0 | 39, 0 |
| 17 | 171, 0 | 17, 0 | 51, 0 | 51, 0 |
| 19 | 231, 0 | 20, 0 | 60, 0 | 76, 0 |
| 23 | 390, 0 | 28, 0 | 84, 0 | 92, 0 |

No partial matrix survives beyond 6 or 7 columns. The independent program `vsrch.cpp` reproduces, for every p and type, the number of cases and the maximal depth, and finds 0. In the final check `vsrch.cpp` was read line by line against Sections 2 and 6.1 (equations, normalisations, classes of c), recompiled and rerun for all 24 pairs (p, type); the output agrees with the stored output case by case.

Checks of the search programs: (i) run for relations of degree 3 instead of 4 (type 2), the search finds exactly the matrices that the exhaustive enumeration `bf5.cpp` marks as having a degree-3 relation with full-support leading vector, as sets of normal forms: 10, 84, 490 matrices for p = 7, 11, 13 (`code/author/difference-matrix-k5/cmp3.py`); (ii) a third implementation in Python (`code/author/difference-matrix-k5/pycheck.py`), which builds the equations by binomial expansion, agrees with `k5srch` on the number of accepted partial matrices at each depth for all types at p = 7 and for types 1 and 3 at p = 11.

**(c) Checks of the hand proof (not part of the proof).**

- Pole counts. For random coefficients, the number of common solutions of (L),(Q),(C),(G) over 𝕂, counted with multiplicity, was computed with Gröbner bases (`code/author/difference-matrix-k5/gbcount.py`, `gbcount2.py` at p=101; `code/independent/difference-matrix-k5/vgb.py` at p = 10007). Results: support 5 with no / one / two / three zero-sum pairs: 24 / 20 / 16 / 12 (10 also occurs in the last case); with A_{12} = 0 imposed for the pairs: 18 / 12 / 6; support 4, e ≠ 0: 18 in case (i), 13 or 12 in case (ii); support 4, e = 0: 12; support 3: 12. These agree with the bounds of Sections 6.2 to 6.6 (for instance 20 = 16 + 2 + 2 by Lemma T(3)).
- Theorem B(a), again: `code/independent/difference-matrix-direct/chkB.py` computes the ranks directly for all 16 matrices at p=13 and for 30 random ones each at p = 17, 19, 29: rank 4p−5, all 3-subnets of rank 3p−2; the list of Theorem B(a) is empty for p = 7, 11, 23.
- The identities of Section 6.3.2(iii), Section 6.4 (Claim 1) and Section 6.6(c) were checked symbolically (`code/author/difference-matrix-k5/symcheck.py`, `code/independent/difference-matrix-k5/vsym.py`).
- In the range covered by the hand proof, the search was also run for p = 29: type 2 (744 cases) and type 1 (43 cases), 0 found. For p=31, type 2, 464 of 900 cases were completed, 0 found.

## 9. How this note was checked

1. The results were first obtained in working notes, together with the programs of the first set.
2. Each working note was then checked in a separate pass that re-derived the statements before reading the proofs and wrote the second set of programs without reading the first.
3. A fair copy was written. Where the working proofs were one step short, the step was added: in Theorem B the argument that the V_j are distinct (Step 3) and the collinear case for arbitrary affine lines (Step 2); in Theorem A the definition of g through a section σ; Lemma 2.5 as a separate lemma; the case N = 2 of Section 6.6(c).
4. The fair copy was read line by line once more, with every computation in the proofs redone by hand, and the third set of programs was written (direct ranks for p ≤ 13, Theorem B(a)). No error affecting a statement was found in passes 2 to 4.

The parts where another reader's time is best spent are Section 6.5 (Lemma T) and Section 6.6(b),(c), and, for p ≤ 23, the search of Section 8.2(b).

## References

For each item we say what was read. Page and volume data for Moorhouse's papers are from the author's publication list (https://ericmoorhouse.org/pub/, read on 2026-12-25 and 2026-12-27); the texts were read in the author's versions on that site.

- [D93] S. T. Dougherty, *Nets and their codes*, Designs, Codes and Cryptography 3 (1993), 315-331. **Not read** (only the zbMATH review, Zbl 0788.51015: the paper recasts Moorhouse's conjecture in terms of subcodes).
- [HM] G. E. Moorhouse, *The Howard-Myrvold 4-net of order 10*, web page (revised December 2009), https://ericmoorhouse.org/pub/howard_myrvold.html. **Read.** It reports the example of L. Howard and W. Myrvold and states the revised conjecture.
- [HM10] L. Howard, W. Myrvold, *A counterexample to Moorhouse's conjecture on the rank of nets*, Bulletin of the Institute of Combinatorics and its Applications 60 (2010), 101-105. **Not read** (bibliographic data from zbMATH, Zbl 1244.05042).
- [M91a] G. E. Moorhouse, *Bruck nets, codes, and characters of loops*, Designs, Codes and Cryptography 1 (1991), 7-29. **Read in part**: abstract, introduction with Conjecture 1.1, and the discussion of the computed examples (nets from difference matrices, i.e. with a group of central translations).
- [M91b] G. E. Moorhouse, *Codes of nets with translations*, in: Advances in Finite Geometries and Designs (ed. J. Hirschfeld et al.), Oxford University Press, 1991, pp. 327-336. **Read** (all).
- [M93] G. E. Moorhouse, *On codes of Bruck nets and projective planes*, in: Coding Theory, Design Theory, Group Theory (Proceedings of the Marshall Hall Conference, ed. D. Jungnickel and S. A. Vanstone), Wiley, 1993, pp. 237-242. **Read in part** (introduction; its Theorem 2 lists the same known cases as [M91b]).
- [M06] G. E. Moorhouse, *Ranks of nets*, Quasigroups and Related Systems 14 (2006), 61-72. **Read** (Sections 1 to 5 and 7).
- [M10] G. E. Moorhouse, *Codes of nets and projective planes*, in: Error-Correcting Codes, Finite Geometries and Cryptography (ed. A. A. Bruen and D. L. Wehlau), Contemporary Mathematics 523, American Mathematical Society, 2010, pp. 207-216. **Read** (Sections 1 and 3).
- [Msl] G. E. Moorhouse, *p-Ranks of Nets*, slides, https://ericmoorhouse.org/slides/quasigp.pdf. **Read** (the slide listing the known cases of the conjecture).
- [Mweb] G. E. Moorhouse, *Nets and Latin squares of small order*, web pages, http://www.uwyo.edu/moorhouse/pub/nets/ (as cited in [M10]). Cited only as the source of the classifications used in [M10]; not used here.
