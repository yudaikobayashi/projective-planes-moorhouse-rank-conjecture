# Nets of order 4p with a central translation group of order 4p: stages of Moorhouse's rank conjecture

This note proves some stages of Moorhouse's conjecture on p-ranks of nets for one family of nets of composite order: the nets of a difference matrix over a group G of order n = pm (p a prime, p ∤ m), i.e. the nets with a group of central translations of order n with a common direction. The main case is n = 4p, G = Z_p × Z_2². Nothing here settles the conjecture or says anything about the existence of a plane; the nets treated are not assumed to lie in a plane.

Status. **Not peer reviewed, not formalised.** Every proof below was written out and then re-derived line by line in a separate pass, which changed several proofs (the step that used a computer search for p = 5 is now proved by hand); all computations were repeated with independently written programs (Section 6). Derivations and programs were made by AI (Claude, Anthropic) under the author's direction.

Relation to the rest of this repository. The note is independent of the other notes and uses none of them. Its numbering is its own: all statements carry the prefix CT (Theorem CT1, Lemma CT3.1, …) and are not the Theorems A to D of the README or the statements of the other notes. [`difference-matrix-nets.md`](difference-matrix-nets.md) treats the nets of difference matrices over Z_p (prime order); the proof of Proposition CT4.5 for p ≥ 7 follows the proof of its Theorem A and extends it from arrays with p columns to arrays with mp columns.

## 0. Results

Throughout, p is an odd prime, F = F_p, rank_p is the F_p-rank of the point–line incidence matrix, and for a net K, N_K is its space of relations (functions on the lines whose sum over the lines through each point is 0), so rank_p K = kn − dim N_K for a k-net of order n. As in the other notes, *stage k* of the conjecture for a k-net K and a class i of K is

rank_p K − rank_p (K ∖ i) ≥ n − k + 1, equivalently dim N_K − dim N_{K∖i} ≤ k − 1.

| statement | content | how |
|---|---|---|
| Theorem CT1 (§2) | G of order n with a normal subgroup E, p ∤ \|E\|, G/E ≅ Z_p; 𝒩 the net of a difference matrix over G, ∞ its centre class, K a set of r ≥ 1 other classes. Then dim N_{K∪∞} − dim N_K = r − dim ν(N_K^E), and 0 ≤ dim ν(N_K^E) ≤ r − 1. So stage r + 1 holds for K ∪ ∞ and the class ∞. | by hand |
| Theorem CT2 (§4) | n = 4p, G = Z_p × Z_2². Every 4-subnet and every 5-subnet containing the centre class satisfies its stage (4 resp. 5), for every class removed. | by hand |
| Theorem CT3 (§4) | n = 4p, G = Z_p × Z_2². Every 4-subnet not containing the centre class satisfies stage 4; dim N_K ∈ {3, 4, 5, 6}, with a description of the four cases. | by hand |
| Proposition CT4.5 (§4) | A p-ary array (p ≥ 5) with four rows, all of whose row differences are balanced, whose space of affine dependencies is one-dimensional and spanned by a vector without zero coordinate, has no polynomial relation of degree ≥ 3. Any number mp of columns. | by hand |
| Proposition CT4.6 (§4) | The same arrays have no relation of degree 2 if p = 5; for every p ≥ 7 there is a difference matrix over Z_p × Z_2² with such a relation. | by hand |
| Theorem CT4 (§5) | n = 12. Every net of a difference matrix over a group of order 12 satisfies every stage of the conjecture for p = 3, for every subnet. | G = Z_3 × Z_2²: by hand for at most 5 rows, by complete enumeration for 6 rows (there are none with 7); A_4, D_6: complete enumeration; Z_12, Dic_3: there are only two rows |

What was known before is listed in §7. The nets here are in general not translation nets and not direct products, and their order is not prime.

## 1. Setting

Let G be a group of order n. A *difference matrix* over G with row set I is a family of maps s_i : G → G (i ∈ I) such that x ↦ s_i(x) s_l(x)^{−1} is a bijection of G for all i ≠ l. Its net 𝒩 has point set G × G, the *centre class* ∞ with lines {x} × G (x ∈ G), and for each i ∈ I a class with lines

ℓ_{i,g} = {(x, g s_i(x)) : x ∈ G}, g ∈ G.

Lines ℓ_{i,g} and ℓ_{l,h} with i ≠ l meet where s_i(x) s_l(x)^{−1} = g^{−1}h, in exactly one point; so 𝒩 is a (|I| + 1)-net of order n. The point (x, y) lies on ℓ_{i,g} with g = y s_i(x)^{−1}.

A *central translation* of a net is an automorphism that maps every parallel class to itself and fixes every line of one class, its direction [M91b, §2]. The maps τ_h(x, y) = (x, hy), h ∈ G, are central translations of 𝒩 with direction ∞: τ_h maps ℓ_{i,g} to ℓ_{i,hg}. Conversely, every net with at least three classes and a group of n central translations with a common direction arises in this way [M91b, §2]. (A central translation with a fixed point P fixes the lines through P, hence every point of such a line ℓ outside the direction, hence every line of a third class, since it meets ℓ, hence every point. So the group is regular on the points of each line of the direction, and coordinates can be introduced.)

We identify the line set X_i of a row i with G (ℓ_{i,g} ↔ g); G acts on it regularly by left multiplication, and trivially on X_∞.

For K ⊂ I we write N_K for the relation space of the |K|-net formed by the rows in K, and N_{K∪∞} for that of K together with ∞. A relation of K ∪ ∞ is a family f_∞ : G → F, f_i : G → F (i ∈ K) with

f_∞(x) + Σ_{i∈K} f_i(y s_i(x)^{−1}) = 0 for all x, y ∈ G.

N_K is the subspace f_∞ = 0. The constant relations of a k-net form a space of dimension k − 1.

Replacing s_i by h_i s_i (h_i ∈ G) relabels the lines of row i; replacing all s_i by s_i t for one map t : G → G relabels the points; a bijective change of the variable x relabels the points. So every difference matrix with at least two rows can be normalised to s_1 = 1, s_2 = id, s_i(1) = 1, and then s_i (i ≥ 3) is an *orthomorphism* of G: a bijection θ with θ(1) = 1 such that x ↦ θ(x)x^{−1} is a bijection. The rows in a subset of I form a difference matrix again. So every subnet of 𝒩, with or without ∞, is the net (resp. the part without the centre class of the net) of a normalised difference matrix.

## 2. The centre class

**Theorem CT1.** Let G have a normal subgroup E with p ∤ |E| and G/E ≅ Z_p, and let τ ∈ G generate G modulo E. Put ν = 1 + τ + … + τ^{p−1}. For a non-empty set K of r rows of a difference matrix over G,

dim N_{K∪∞} − dim N_K = r − dim ν(N_K^E),

where N_K^E is the space of E-invariant relations of K, and ν(N_K^E) is contained in the (r − 1)-dimensional space of constant relations of K. In particular 1 ≤ dim N_{K∪∞} − dim N_K ≤ r, i.e. rank_p(K ∪ ∞) − rank_p(K) ≥ n − r: stage r + 1 holds for the (r + 1)-net K ∪ ∞ and the class ∞.

*Proof.* Let A = N_{K∪∞} and B = N_K ⊂ A. The group G acts on A through the translations τ_h and preserves B; A/B is isomorphic to the image of A in F^{X_∞}, on which G acts trivially. Taking E-invariants is exact because p ∤ |E|, so dim A − dim B = dim A^E − dim B^E.

Let M = (⊕_{i∈K} F^{X_i})^E. Since G is regular on X_i and E is normal, the E-invariant functions on X_i are the functions on G/E ≅ Z_p, on which τ acts by a p-cycle; so M is a free module of rank r over R = F[τ]/(τ^p − 1) = F[u]/(u^p), u = τ − 1. In R we have ν = u^{p−1}, so ker ν = uM in M.

(i) *u A^E = B^E ∩ uM.* The component at ∞ of a relation is τ-invariant, so u A^E ⊂ B^E, and u A^E ⊂ uM. Conversely let h ∈ B^E with h = ug, g ∈ M. For a point P put σ(g)(P) = Σ_{i∈K} g_i(L_i(P)), where L_i(P) is the line of class i through P. The map σ commutes with G, so σ(g) is E-invariant and uσ(g) = σ(h) = 0; hence σ(g) is invariant under E and τ, i.e. under G. As G is transitive on the points of each line of ∞, σ(g) is a function of L_∞(P). Put g_∞ = −σ(g). Then (g, g_∞) ∈ A^E and u(g, g_∞) = (h, 0).

(ii) *The kernel of u on A^E is A^G.* A G-invariant relation is constant on every X_i (G is transitive), and then f_∞ is the constant −Σ f_i; so A^G has dimension r.

Hence dim A^E = r + dim(B^E ∩ ker ν) = r + dim B^E − dim ν(B^E), and dim A − dim B = r − dim ν(B^E). Finally ν(B^E) ⊂ B^G (E is normal), and B^G is the space of constant relations of K, of dimension r − 1. ∎

So removing the centre class never violates the conjecture, for every number of rows and every such G.

For n = 4p, a group G with a difference matrix of at least 3 rows has an orthomorphism θ, and then its Sylow 2-subgroup is not cyclic. (This is the elementary direction of the theorem of Hall and Paige. Here: if the Sylow 2-subgroup is cyclic, the Sylow p-subgroup P is normal and G/P ≅ Z_4; the product over x ∈ G of the images of θ(x)x^{−1} in Z_4 is the product of all elements of Z_4, each taken p times, which is the involution; but it is also the product of the images of the θ(x) divided by the product of the images of the x, which is 1.) So G is Z_p × Z_2², the dihedral group of order 4p, or A_4 (p = 3). Theorem CT1 covers Z_p × Z_2² (E = Z_2²) and A_4 (E the Klein four-group); the dihedral groups have no normal subgroup of index p.

## 3. Abelian groups: characters and degrees

Let G = Z_p × E be abelian, written additively, with p ∤ m = |E|, and s_i = (a_i, e_i) with a_i : G → Z_p = F and e_i : G → E. Extend the scalars to a finite field F' ⊃ F containing the values of the characters χ : E → F'^*; this does not change dimensions.

The line of row i through the point (x, y), y = (z, e), is y − s_i(x) = (z − a_i(x), e − e_i(x)). The functions f on G with f(g + e) = χ(e) f(g) for all e ∈ E are the functions f(z, e) = χ(e) φ(z), φ : Z_p → F'. The group E acts on N_K and p ∤ |E|, so N_K ⊗ F' is the direct sum over the characters χ of the spaces

Λ_χ(K) = { (φ_i)_{i∈K} : Σ_{i∈K} χ(e_i(x))^{−1} φ_i(z − a_i(x)) = 0 for all x ∈ G, z ∈ Z_p }.

Every function Z_p → F' is a unique polynomial of degree ≤ p − 1; "degree" always refers to it. Let P_d be the space of polynomials of degree ≤ d. Λ_χ(K) is invariant under the shift z ↦ z + 1, hence under Δφ(z) = φ(z + 1) − φ(z), which for 1 ≤ d ≤ p − 1 maps a polynomial of degree exactly d to one of degree exactly d − 1 and multiplies the leading coefficient by d. For a shift-invariant space Λ of tuples and 0 ≤ d ≤ p − 1 let V_d(Λ) ⊂ F'^K be the space of vectors of coefficients of z^d of the elements of Λ ∩ P_d^K. Then

dim Λ = Σ_d dim V_d(Λ), V_0 ⊇ V_1 ⊇ … ⊇ V_{p−1}.

(The first statement is the filtration by degree; the inclusions come from Δ.) Let

Aff(K) = { c ∈ F^K : Σ_i c_i = 0 and Σ_i c_i a_i is constant on G },

the space of affine dependencies of the rows a_i. (For difference matrices over Z_p this is the space Γ of [`difference-matrix-nets.md`](difference-matrix-nets.md), Lemma 2.6.)

**Lemma CT3.1.** (a) V_0(Λ_χ(K)) = { c ∈ F'^K : Σ_i c_i χ(e_i(x))^{−1} = 0 for all x }. So Λ_χ(K) = 0 if and only if the rows (χ(e_i(x))^{−1})_{x∈G}, i ∈ K, are linearly independent over F'.
(b) V_0(Λ_1(K)) = { c : Σ c_i = 0 }, and V_1(Λ_1(K)) = Aff(K) ⊗ F'.
(c) dim N_K = Σ_χ dim Λ_χ(K), and dim N_{K∪∞} = Σ_{χ≠1} dim Λ_χ(K) + |K| + dim(Λ_1(K) ∩ P_{p−2}^K).

*Proof.* (a) is the case of constant φ_i; if V_0 = 0 then all V_d = 0. (b) For φ_i = c_i z + c'_i the condition reads Σ c_i = 0 and Σ_i c_i a_i(x) = Σ c'_i for all x. (c) The first formula is the decomposition above. In a relation of K ∪ ∞ the function f_∞ is E-invariant, so the components for χ ≠ 1 of N_{K∪∞} are those of N_K. The component for χ = 1 is the space of tuples (φ_i) for which Σ_i φ_i(z − a_i(x)) does not depend on z (then f_∞ is determined). The map (φ_i) ↦ (Δφ_i) sends it into Λ_1(K) ∩ P_{p−2}^K, its kernel is the |K|-dimensional space of constant tuples, and it is onto because Δ : P_{p−1} → P_{p−2} is onto. ∎

For every pair of rows i ≠ l the difference a_i − a_l is *balanced* (takes every value of F exactly m times), since s_i − s_l is a bijection of G; and for χ ≠ 1 the function χ(e_i − e_l) takes every value of χ equally often. So a_i − a_l is never constant, every non-zero c ∈ Aff(K) has at least 3 non-zero coordinates, and dim N_{{i,l}∪∞} = 3 for two rows by (c) (the 3-net {∞, i, l} is the Cayley net of G). Three rows are *collinear* if Aff ≠ 0 for them; then Aff is spanned by one vector, without zero coordinate.

For φ : F → F put S(φ) = Σ_{t∈F} ζ^{φ(t)}, ζ = e^{2π√−1/p}. S(φ) = 0 if φ has degree 1, and |S(φ)| = √p if φ has degree 2 (a quadratic Gauss sum; p is odd). If i ≠ l, the pair (z − a_i(x), z − a_l(x)) takes every value of F² exactly m times when (x, z) runs over G × F, because a_i − a_l is balanced. Hence, for any functions φ, ψ : F → F,

Σ_{x,z} ζ^{φ(z − a_i(x)) + ψ(z − a_l(x))} = m S(φ) S(ψ).   (3.1)

**Lemma CT3.2 (three rows).** For three rows K, V_d(Λ_1(K)) = 0 for d ≥ 2 over F; so dim Λ_1(K) = 2 + dim Aff(K) ≤ 3.

*Proof.* The spaces V_d(Λ_1(K)) are defined over F. If V_2 ≠ 0 there is a relation (φ_1, φ_2, φ_3) over F whose vector of z²-coefficients is a non-zero element of V_2 ⊂ V_1 = Aff(K); it has no zero coordinate, so all φ_i have degree 2. By (3.1) and φ_1 + φ_2 = −φ_3 along the points, m S(φ_1) S(φ_2) = Σ_{x,z} ζ^{−φ_3(z − a_3(x))} = mp · conj S(φ_3). The absolute values are mp and mp√p. ∎

This is the case of [M91a, Theorem 4.2] ([M91b, Theorem 5]) needed here: a 3-net of order n with p ∥ n has dim N ≤ 3.

**Lemma CT3.3 (rows on an affine line).** Let K be a set of k ≥ 2 rows with a_i = a_0 + λ_i a + b_i for functions a_0, a : G → F and constants λ_i, b_i ∈ F. Then the λ_i are pairwise distinct (so k ≤ p), a is balanced, and for 0 ≤ d ≤ p − 1

V_d(Λ_1(K)) = { c : Σ_i c_i λ_i^j = 0 for j = 0, …, d }, of dimension max(k − 1 − d, 0).

So dim Λ_1(K) = k(k − 1)/2, and dim Aff(K) = k − 2.

*Proof.* (λ_i − λ_l) a + const is balanced, so λ_i ≠ λ_l and a takes every value. Replacing z by z + a_0(x), a tuple (φ_i) lies in Λ_1(K) iff Σ_i φ_i(z − λ_i w − b_i) = 0 for all z, w ∈ F. Replacing φ_i by φ_i(· − b_i) does not change degrees or leading coefficients, so let b = 0. If the φ_i have degree ≤ d with z^d-coefficients c_i, then Σ_i φ_i(Z − λ_i W) is a polynomial of total degree ≤ d ≤ p − 1 vanishing on F², hence zero; its part of degree d is Σ_i c_i (Z − λ_i W)^d, so Σ_i c_i λ_i^j = 0 for j ≤ d (the binomial coefficients are non-zero). Conversely such a c gives the relation (c_i z^d). The dimension is given by the Vandermonde matrix of the λ_i. ∎

(For G = Z_p this is the relation space of k parallel classes of AG(2, p); compare [M91b, Theorem 8].)

## 4. Order 4p, G = Z_p × Z_2²

Now m = 4 and E = Z_2², so the characters take the values ±1 ∈ F and F' = F.

**Lemma CT4.1.** Let χ ≠ 1.
(a) If |K| ≤ 4, then Λ_χ(K) = 0. So for at most 4 rows N_K = Λ_1(K): every relation is E-invariant.
(b) If |K| = 5 and p ∈ {3, 5, 7}, then Λ_χ(K) = 0.

*Proof.* By Lemma CT3.1(a) we must show that the ±1 rows r_i = χ(e_i) of length 4p are linearly independent over F. For i ≠ l the product r_i r_l is balanced (2p entries of each sign): the rows are pairwise orthogonal over ℤ. Both properties are kept if rows or columns are multiplied by signs.

(a) Multiplying columns by signs we may take r_1 = 1. For three rows, r_2, r_3 and r_2 r_3 are balanced, so each of the four sign patterns (ε_2, ε_3) occurs in exactly p columns; a dependency c_1 + c_2 ε_2 + c_3 ε_3 = 0 for all four patterns gives c = 0 (p is odd). For four rows, the number of columns with pattern (ε_2, ε_3, ε_4) is (4p + t ε_2 ε_3 ε_4)/8 for an integer t, because all one- and two-dimensional marginals are uniform. If |t| < 4p, all eight patterns occur and c = 0. If t = ±4p, the patterns are those with ε_4 = ±ε_2 ε_3, and c_1 + c_2 ε_2 + c_3 ε_3 ± c_4 ε_2 ε_3 = 0 for all (ε_2, ε_3) gives c = 0, the four characters of Z_2² being independent over F.

(b) Let Σ_i c_i r_i ≡ 0 (mod p) with integers c_i, not all divisible by p. By (a) no c_i is divisible by p. Write Σ_i c_i r_i = p w with w ∈ ℤ^{4p}. Taking the squared length, 4p Σ_i c_i² = p² Σ_x w_x², so p divides Σ_i c_i².
p = 3: c_i² ≡ 1, and Σ c_i² ≡ 5 ≢ 0.
p = 5: c_i² ≡ ±1, and a sum of five signs is divisible by 5 only if they are equal; so after scaling c_i = ±1, and after changing signs of rows c_i = 1. Each column sum is odd, of absolute value ≤ 5 and divisible by 5, so each column is constant and r_1 = r_2, which is not orthogonal to r_2.
p = 7: c_i² ∈ {1, 4, 2} for c_i ≡ ±1, ±2, ±3. If the three values occur a, b, c times (a + b + c = 5), then a + 4b + 2c ≡ 10 − a + 2b ≡ 0 (mod 7) has the solutions (a, b, c) = (3, 0, 2), (2, 3, 0), (0, 2, 3) only, and these are multiples of each other. So after scaling, permuting and changing signs of rows, c = (1, 1, 1, 3, 3). In a column with entries ε_i, the sum ε_1 + ε_2 + ε_3 ∈ {±1, ±3} and 3(ε_4 + ε_5) ∈ {0, ±6} add up to a multiple of 7 only if ε_4 = ε_5. So r_4 = r_5, a contradiction. ∎

**Lemma CT4.2.** For three rows K: dim N_K = 2 + s with s = dim Aff(K) ∈ {0, 1}; V_0 has dimension 2, V_1 = Aff(K), and V_d = 0 for d ≥ 2.

*Proof.* Lemma CT4.1(a), Lemma CT3.1(b) and Lemma CT3.2. ∎

**Theorem CT2.** Let 𝒩 be the net of a difference matrix over Z_p × Z_2², p an odd prime.
(a) For three rows K: dim N_{K∪∞} = 5 + s, where s = 1 if the rows are collinear and s = 0 otherwise. The 4-net K ∪ ∞ satisfies stage 4 for each of its classes: the increment of dim N is 3 for ∞ and 2 + s for a row.
(b) For four rows K, the 5-net K ∪ ∞ satisfies stage 5 for each of its classes.

*Proof.* (a) By Lemmas CT3.1(c), CT4.1 and CT4.2, dim N_{K∪∞} = 3 + 2 + s (degree 1 is ≤ p − 2). For two rows dim N_{{i,l}∪∞} = 3. The increments are (5 + s) − (2 + s) = 3 and (5 + s) − 3 = 2 + s ≤ 3.
(b) Let α = dim Aff(K), and β = dim V_2(Λ_1(K)) if p ≥ 5, β = 0 if p = 3. By Lemma CT3.1(c), Lemma CT4.1 and, for p ≥ 5, Theorem CT3(i) below (all relations of K have degree ≤ 2 ≤ p − 2), dim N_{K∪∞} = 4 + 3 + α + β. For a row i, dim N_{(K∖i)∪∞} = 5 + s_i by (a), where s_i = 1 if the three other rows are collinear. The increment is 2 + α + β − s_i. By Theorem CT3(ii), either α + β ≤ 2, or α = 2, β = 1 and s_i = 1; in both cases the increment is ≤ 4. For the class ∞ use Theorem CT1. ∎

### 4.1 Arrays with four rows

In this subsection m ≥ 1 is arbitrary: X is a set with mp elements and a_1, …, a_4 : X → F are functions all of whose differences a_i − a_l (i ≠ l) are balanced. Relations, V_d and Aff are defined as in §3 for χ = 1: a relation is a tuple (φ_i) with Σ_i φ_i(z − a_i(x)) = 0 for all x ∈ X, z ∈ F. The statements V_0 ⊇ V_1 = Aff ⊇ V_2 ⊇ …, (3.1) and Lemma CT3.2 hold with the same proofs. Adding a constant b_i to a_i replaces φ_i by φ_i(· + b_i) and changes neither Aff nor the degrees and leading coefficients.

Put 1 = (1, 1, 1, 1) and Y = { (z − a_i(x))_i : x ∈ X, z ∈ F } ⊂ F^4; Y is invariant under y ↦ y + t·1. For c ∈ F^4 with Σ c_i = 0 and all c_i ≠ 0 let

L(y) = Σ c_i y_i, q(y) = Σ c_i y_i², H = ker L, H̄ = H/F·1.

A pair {i, l} is *zero-sum* if c_i + c_l = 0; its complement is then zero-sum too.

**Lemma CT4.3.** Let c ∈ (F^*)^4 with Σ c_i = 0.
(a) The symmetric bilinear form Σ c_i y_i y'_i is non-degenerate on F^4, H is the orthogonal space of the isotropic vector 1, and q induces a non-degenerate quadratic form q̄ on the plane H̄.
(b) Let v ∈ F̄^4 (F̄ an algebraic closure) with Σ_i c_i v_i^j = 0 for j = 1, 2, 3. Then either v is a multiple of 1, or v = a·1 + b·1_A with b ≠ 0 for a zero-sum pair A (1_A its indicator vector).
(c) There are 0, 1 or 2 complementary couples of zero-sum pairs; if there are 2, then c is, up to a permutation of the coordinates, a multiple of (1, −1, −1, 1).
(d) The forms f_il = y_i − y_l (i ≠ l) are non-zero on H̄. Two of them, belonging to different pairs, are proportional on H̄ if and only if the two pairs are complementary zero-sum pairs. So the six forms define 6, 5 or 4 parallel classes of lines of H̄ when there are 0, 1 or 2 couples.

*Proof.* (a) The form is non-degenerate because all c_i ≠ 0; H = 1^⊥ and Σ c_i = 0 give H^⊥ = F·1 ⊂ H, so the radical of the form on H is F·1.
(b) Let w_1, …, w_r be the distinct values of v and C_k the sum of the c_i with v_i = w_k. Then Σ_k C_k w_k^j = 0 for j = 0, …, r − 1 ≤ 3, so all C_k = 0 (Vandermonde). As c_i ≠ 0, every value is taken at least twice; so r ≤ 2, and for r = 2 the two blocks are zero-sum pairs.
(c) Three couples would give c_1 = −c_2 = −c_3 = −c_4 and Σ c_i = −2c_1 ≠ 0. Two couples, say {1,2}, {3,4} and {1,3}, {2,4}, give c = c_1(1, −1, −1, 1).
(d) A linear form on F^4 vanishes on H iff it is a multiple of L, which has four non-zero coefficients. So f_il ≠ 0 on H, and f_il − μ f_jk (μ ≠ 0) can vanish on H only if {i, l} and {j, k} are disjoint and c is proportional to the coefficient vector of f_il − μ f_jk, which means c_i + c_l = 0. Conversely, if c_i + c_l = 0 then L = c_i f_il + c_j f_jk. ∎

**The multiset of an array.** Suppose that c ∈ Aff has no zero coordinate and that Σ_i c_i a_i = 0 (this can be arranged by adding a constant to one row; it holds automatically in the situations below). Then Y ⊂ H; let ȳ(x) ∈ H̄ be the class of (−a_i(x))_i. The points ȳ(x), x ∈ X, form a multiset 𝒴 of mp points of the affine plane H̄ ≅ F², with the following properties.

(M1) Every line {f_il = δ} (i ≠ l, δ ∈ F) carries exactly m points of 𝒴. So every point has multiplicity ≤ m and the support of 𝒴 has at least p points.
(M2) If the support of 𝒴 lies on one line, then dim Aff ≥ 2. (If ȳ(x) ∈ P_0 + F v̄ for all x, then every c' with Σ c'_i = 0 and Σ c'_i v_i = 0 lies in Aff.)
(M3) If c is a multiple of (1, −1, −1, 1), then in the coordinates s = f_13, t = f_12 of H̄ we have q̄ = 2c_1 st, and the support of 𝒴 lies on no conic {q̄ = k}, k ∈ F. (The class of (s + t, s, t, 0) has these coordinates, and q = c_1((s + t)² − s² − t²). If k ≠ 0, the conic does not meet the line {f_13 = 0}, which carries m ≥ 1 points. If k = 0, the conic is the union of the lines {f_13 = 0} and {f_12 = 0}, which carry 2m < mp points together.)

**Lemma CT4.4.** Suppose Aff is spanned by a vector c with c_4 = 0. Then V_2 = 0.

*Proof.* c_1, c_2, c_3 ≠ 0. Suppose V_2 ≠ 0; as V_2 ⊂ Aff there is a relation with φ_i(t) = c_i t² + c'_i t + c''_i, so φ_4(t) = et + c''_4. If e = 0, then (φ_1, φ_2, φ_3 + c''_4) is a relation of degree 2 of the rows 1, 2, 3, contradicting Lemma CT3.2. Let e ≠ 0. By (3.1), applied to the pairs (1, 2) and (3, 4), and φ_1 + φ_2 = −φ_3 − φ_4 along the points,

m S(φ_1) S(φ_2) = m · conj S(φ_3) · conj S(φ_4) = 0,

since φ_4 has degree 1. But |S(φ_1)| = |S(φ_2)| = √p. ∎

**Lemma CT4.5′ (p = 5).** Let p = 5, let Aff be spanned by a vector c without zero coordinate, and Σ c_i a_i = 0. Then the support of 𝒴 lies on no conic {q̄ = k}, k ∈ F.

*Proof.* The plane H̄ has 25 points and 6 parallel classes of lines. Let w(P) be the multiplicity of P in 𝒴 and, for a line ℓ, w(ℓ) the sum over its points. By Lemma CT4.3(c), (d) the lines of (M1) fill 6, 5 or 4 of the parallel classes; call these classes *good*.

*Six good classes.* The six lines through a point P have weight m each, and their weights add up to the total weight plus 5w(P): 6m = 5m + 5w(P). So w(P) = m/5 for all 25 points (impossible already if 5 ∤ m), and the support is H̄. But q̄ is not constant on H̄.

*Five good classes.* Let D be the sixth class and ℓ the line of D through P. The five other lines through P give 5m = 5w(P) + (5m − w(ℓ)), so w(P) = w(ℓ)/5: the weight is constant on every line of D, and the support is a union of lines of D. A conic {q̄ = k} with q̄ non-degenerate contains a line only if k = 0 and q̄ is split, and then it is the union of two lines through 0. A non-empty union of parallel lines contained in it is one line. So the support is one line, and dim Aff ≥ 2 by (M2), a contradiction.

*Four good classes.* Then c is a multiple of (1, −1, −1, 1) up to a permutation of the rows, and (M3) applies. ∎

**Proposition CT4.5 (no cubic relations).** Let p ≥ 5, m ≥ 1, and let a_1, …, a_4 : X → F (|X| = mp) have all differences balanced. Suppose that Aff is spanned by a vector c without zero coordinate. Then V_3 = 0: there is no relation whose maximal degree is 3, and hence none of maximal degree ≥ 3.

*Proof.* Suppose there is a relation of maximal degree 3. Applying Δ twice gives a relation of degree ≤ 1 whose coefficients of t are 6 times the coefficients of t³; so the vector of t³-coefficients lies in Aff, and we may scale it to c. Adding suitable constants to the rows removes the terms in t² (3c_i ≠ 0). So there are e ∈ F^4, κ ∈ F with

Φ(y) := Σ_i (c_i y_i³ + e_i y_i) = κ on Y.

Since Σ c_i = 0, Φ(y + t·1) = Φ(y) + t(3q(y) + ε) + 3t² L(y) with ε = Σ e_i. As Y is invariant under translation by 1 (take t = 1 and t = −1), on Y we have

L = 0, 3q + ε = 0, Φ = κ.

So we are in the situation of the multiset 𝒴, its support W lies on the conic C = {q̄ = −ε/3} of H̄, and Φ is well defined on the preimage of C in H.

*p = 5.* This contradicts Lemma CT4.5′.

*p ≥ 7, ε = 0.* C is one point, and then |W| ≤ 1 < p, or the union of two lines F v̄, F v̄' through 0. On F v̄, Φ(sv) = s³ Σ c_i v_i³ + s Σ e_i v_i. Either this equals κ for at most 3 values of s, or it is the constant polynomial κ; then Σ c_i v_i³ = 0, and with L(v) = q(v) = 0 Lemma CT4.3(b) gives a pair i ≠ l with v_i = v_l, so the line F v̄ is the line {f_il = 0} and carries exactly m points of 𝒴. In both cases the line carries at most 3m points (M1), so mp ≤ 6m, contradicting p ≥ 7.

*p ≥ 7, ε ≠ 0.* C is an absolutely irreducible conic. Choose a linear section H̄ → H and let g be the restriction of Φ to it, a polynomial of degree ≤ 3 on H̄; W ⊂ C ∩ {g = κ}. If the equation 3q̄ + ε of C does not divide g − κ, then |W| ≤ 6 by Bézout's theorem, contradicting |W| ≥ p ≥ 7. So g − κ = (3q̄ + ε)λ with λ of degree ≤ 1. Comparing the parts of degree 3: Σ c_i v_i³ = 0 for every v in the section, over F̄, with q̄(v̄) = 0. By Lemma CT4.3(b) each of the two isotropic lines of q̄ over F̄ is spanned by the class of 1_A for a zero-sum pair A. A pair and its complement give the same line, so the two isotropic lines belong to two different couples. By Lemma CT4.3(c), c is a multiple of (1, −1, −1, 1) up to a permutation, and (M3) gives a contradiction. ∎

For m = 1 and p ≥ 7 this is the case of full support in Theorem A of [`difference-matrix-nets.md`](difference-matrix-nets.md).

**Proposition CT4.6 (quadratic relations).** Let Aff be spanned by a vector c without zero coordinate, as in Proposition CT4.5.
(a) If p = 5, then V_2 = 0.
(b) If c is a multiple of (1, −1, −1, 1) up to a permutation of the rows, then V_2 = 0 (any p).
(c) For every prime p ≥ 7 there are four rows of a difference matrix over Z_p × Z_2² with Aff spanned by a vector without zero coordinate and dim V_2 = 1.

*Proof.* (a), (b). Suppose V_2 ≠ 0. As V_2 ⊂ Aff there is a relation with φ_i = c_i t² + c'_i t + c''_i; adding constants to the rows removes the terms in t. So Σ_i c_i y_i² = κ on Y for some κ. Translating by t·1 gives 2t L(y) = 0, so L = 0 on Y, and the support of 𝒴 lies on the conic {q̄ = κ}. This contradicts Lemma CT4.5′ if p = 5 and (M3) in case (b).

(c) Choose β, γ ∈ F such that ±1, ±β, ±γ are six distinct elements (for instance β = 2, γ = 3), and put

U = (0, β + γ, 1 + γ, 1 + β), V = (0, β + γ, β(1 + γ), γ(1 + β)).

The coordinates of U are pairwise distinct, and (V_i − V_l)/(U_i − U_l) equals 1, β, γ, −γ, −β, −1 for (i, l) = (1,2), (1,3), (1,4), (2,3), (2,4), (3,4). So the coordinates of V are pairwise distinct too, and the product of these ratios over l ≠ i is βγ for each i. Hence c_i := Π_{l≠i} (U_i − U_l)^{−1} is proportional to Π_{l≠i} (V_i − V_l)^{−1}, and by Lagrange interpolation Σ c_i U_i^j = Σ c_i V_i^j = 0 for j = 0, 1, 2. The vectors 1, U, V are linearly independent (the determinant of their first three coordinates is (β + γ)(1 + γ)(β − 1)).

Let μ_1, …, μ_4 be the four elements of the field F_4 = Z_2², let λ : Z_2² → {U, V} be any map taking both values, and

s_i(z, e) = (λ(e)_i z, μ_i e), i = 1, …, 4.

Then s_i − s_l = ((λ(e)_i − λ(e)_l) z, (μ_i − μ_l) e) is a bijection of G: the second component determines e, and then the first determines z. So this is a difference matrix, with a_i(z, e) = λ(e)_i z. A vector c' lies in Aff iff Σ c'_i = 0 and c' is orthogonal to U and V; so Aff is spanned by c, which has no zero coordinate. Finally Σ_i c_i (z' − λ(e)_i z)² = 0 for all z', z, e, so (c_i t²) is a relation and V_2 ≠ 0. ∎

**Theorem CT3.** Let K be four rows of a difference matrix over Z_p × Z_2², p an odd prime, α = dim Aff(K), and V_d = V_d(Λ_1(K)).
(i) V_3 = 0 if p ≥ 5: all relations of K have degree ≤ 2.
(ii) α ≤ 2, and exactly one of the following holds:
 (a) α = 0 and dim N_K = 3;
 (b) α = 1, Aff(K) is spanned by a vector with a zero coordinate (exactly one triple of rows is collinear), and dim N_K = 4;
 (c) α = 1, Aff(K) is spanned by a vector without zero coordinate (no triple is collinear), and dim N_K ∈ {4, 5}; dim N_K = 4 if p = 5;
 (d) α = 2, p ≥ 5, a_i = a_1 + λ_i a + b_i with pairwise distinct λ_i ∈ F and a balanced function a (all triples are collinear), dim V_2 = 1 and dim N_K = 6.
For p = 3 only (a) occurs. For p ≥ 7 both values in (c) occur (the value 5 for every p ≥ 7 by Proposition CT4.6(c); the value 4 in computed examples for p = 7 and 13, §6).
(iii) dim N_K − dim N_{K∖i} ≤ 3 for every row i: stage 4 holds.

*Proof.* N_K = Λ_1(K) by Lemma CT4.1(a), dim V_0 = 3, V_1 = Aff(K), and the V_d decrease. Aff(K) lies in the 3-dimensional space {Σ c_i = 0}, and α = 3 would make a_1 − a_2 constant; so α ≤ 2.
(a) All V_d = 0 for d ≥ 1.
(b) A non-zero vector of Aff(K) has at least three non-zero coordinates, and a triple is collinear iff Aff(K) contains a non-zero vector supported on it. V_2 = 0 by Lemma CT4.4, so dim N_K = 3 + 1.
(c) dim V_2 ≤ 1, and V_3 = 0: for p = 3 there is no degree 3, for p ≥ 5 this is Proposition CT4.5. For p = 5, V_2 = 0 by Proposition CT4.6(a).
(d) If α = 2, the map c ↦ Σ c_i a_i modulo constants, defined on {Σ c_i = 0}, has a one-dimensional image; so a_i − a_1 = λ_i a + b_i for a function a. By Lemma CT3.3 (k = 4) the λ_i are pairwise distinct, which needs p ≥ 5, a is balanced, and dim V_0, V_1, V_2, V_3 = 3, 2, 1, 0.
This proves (i) and (ii); for p = 3, α = 0 by Lemma CT5.1(a) below.
(iii) By Lemma CT4.2, dim N_{K∖i} = 2 + s_i. In (a): 3 − 2. In (b), (c): at most 5 − 2. In (d): s_i = 1 and 6 − 3. ∎

Together with Theorem CT1 and Theorem CT2: **for every odd prime p, every 4-subnet of the net of a difference matrix over Z_p × Z_2² satisfies stage 4, and every 5-subnet containing the centre class satisfies stage 5.**

Remarks. 1. Stage 4 is attained with equality: for every three rows, removing ∞ from K ∪ ∞ gives the increment 3. 2. Propositions CT4.5 and CT4.6(a), (b) and Lemma CT4.4 do not use m = 4. 3. For five or more rows and p ≥ 5 we have no general statement: the relations in Λ_1(K) for five rows are not controlled, and for χ ≠ 1 we can show Λ_χ(K) = 0 for five rows only when p ≤ 7 (Lemma CT4.1(b)).

## 5. Order 12

**Lemma CT5.1 (p = 3).** For rows of a difference matrix over Z_3 × Z_2²:
(a) if Aff(K) ≠ 0, then 3 divides |K| and Aff(K) is spanned by (1, …, 1); in particular Aff(K) = 0 for |K| = 4, 5, and no three rows of a difference matrix with at least 4 rows are collinear;
(b) Λ_χ(K) = 0 for χ ≠ 1 and |K| ≤ 5.

*Proof.* (a) Let K = {1, …, r} and v_i = a_i − a_1 for i ≥ 2. A balanced function v on 12 points has Σ v = 0 and Σ v² = 4(0 + 1 + 1) = −1 in F_3. So, for the standard inner product on F^G, ⟨v_i, v_i⟩ = −1, ⟨v_i, 1⟩ = 0, and from ⟨v_i − v_l, v_i − v_l⟩ = −1 we get ⟨v_i, v_l⟩ = 1 for i ≠ l. Let c ∈ Aff(K), so Σ_{i≥2} c_i v_i is constant and c_1 = −Σ_{i≥2} c_i. The inner product with v_l gives −c_l + Σ_{i≥2, i≠l} c_i = 0, i.e. c_l = −Σ_{i≥2} c_i = c_1 for all l ≥ 2. So c is a constant vector, and Σ c_i = 0 gives c = 0 or 3 | r. If three rows of a larger matrix were collinear, a set K of four rows containing them would have Aff(K) ≠ 0.
(b) Lemma CT4.1. ∎

**Theorem CT4.** Let 𝒩 be the net of a difference matrix over a group G of order 12. Then every subnet of 𝒩 satisfies every stage of the conjecture for p = 3. Moreover, for G = Z_3 × Z_2² and a set K of r ≥ 1 rows,

dim N_K = r − 1 + s and dim N_{K∪∞} = 2r − 1 + s,

where s = 1 if r = 3 and the three rows are collinear, and s = 0 otherwise.

*Proof.* G = Z_3 × Z_2², r ≤ 5: by Lemma CT5.1, Lemma CT3.1 and Lemma CT3.2, N_K consists of the constants and, for three collinear rows, one relation of degree 1 modulo constants; this gives the two formulas (degree 1 is ≤ p − 2 = 1). All increments follow: for a row removed from K, at most 2 ≤ r − 1 if r ≥ 3, and r − 1 if r ≤ 2; for a row removed from K ∪ ∞, at most 3 ≤ r if r ≥ 3, and r if r ≤ 2; for ∞ removed, r.
r = 6: there is no hand proof here. A complete enumeration (§6) of the normalised difference matrices over Z_3 × Z_2² (16512 orthomorphisms; 32256, 7680, 1440, 0 sets of 2, 3, 4, 5 pairwise orthogonal ones, so at most 6 rows) confirms the formulas for every set of rows of every matrix, in particular for the 1440 matrices with 6 rows.
G = A_4 (3840 orthomorphisms, no orthogonal pair) and G = D_6, the dihedral group of order 12 (6336 orthomorphisms, 3456 orthogonal pairs, no triple): dim N was computed for every subnet of every such net (§6), and every increment is within the bound. G = Z_12 and the dicyclic group Dic_3 have a cyclic Sylow 2-subgroup, hence no orthomorphism (confirmed by the enumeration); their nets are 3-nets, for which the stages are known [M91a]. ∎

The formulas agree with the rank sequences that Moorhouse computed for the two nets of order 12 in [M91a, Table 1] (a 6-net N12a and the 7-net N12b of Johnson, Dulmage and Mendelsohn, both described there as constructible from difference matrices). By the formulas, the first row raises the rank by 12 if it comes before ∞ and by 11 otherwise; a later row by 11 before ∞ and by 10 after ∞; and ∞ by 12 − r if r ≥ 1 rows come before it. These are exactly the sequences of that table, with their multiplicities.

Observations from the enumeration (not used above). For G = Z_3 × Z_2², 128 of the 16512 matrices with three rows are collinear (dim N_K = 3, dim N_{K∪∞} = 6). For G = A_4, 128 of the 3840 matrices with three rows have dim N_K = 3 and dim N_{K∪∞} = 6; the others have 2 and 5. For G = D_6, 576 of the 6336 matrices with three rows have dim N_K = 3 and dim N_{K∪∞} = 5, although the three 3-subnets containing ∞ are not special; the others have 2 and 3. These 576 attain stage 4 with equality (5 − 2 = 3 for a row removed from K ∪ ∞), and none of them is part of a difference matrix with four rows.

## 6. Computations

The programs described here are in `code/independent/central-translations/`; they were written without reading the programs of the first derivation (`code/author/central-translations/`), and reproduce its numbers. None of them is needed for a proof except the enumeration for Theorem CT4. Each run takes at most a few minutes on one core.

- `order12.c` (logs `order12_*.log`). For each of the five groups of order 12: all normalised orthomorphisms, all sets of pairwise orthogonal ones, and for every resulting difference matrix the dimension of the relation space of **every** non-empty set of classes, by Gaussian elimination over F_3 on the incidence matrix. Z_3 × Z_2²: 16512 orthomorphisms, 57889 matrices (1, 16512, 32256, 7680, 1440 with 2, …, 6 rows), 1914343 sets of classes, no violation of any stage, dimensions as in Theorem CT4. A_4: 3840 orthomorphisms, 3841 matrices, 57607 sets, no violation. D_6: 6336 orthomorphisms, 3456 orthogonal pairs, 9793 matrices, 202183 sets, no violation. Z_12, Dic_3: no orthomorphism.
- `nets4p.c`, `run_random.cmd` (log `run_random.log`). Random normalised difference matrices over the two groups of order 20 and of order 28 that have orthomorphisms, every set of classes, ranks over F_p by elimination. Z_5 × Z_2²: 200 matrices with 3 rows, 300 with 4 rows. Dihedral group of order 20: 200 with 3 rows, 24 with 4 rows. Z_7 × Z_2²: 100 with 3 rows, 12 with 4 rows. Dihedral group of order 28: 100 with 3 rows. No violation of any stage. The random search found no matrix with 5 rows over Z_5 × Z_2² and none with 4 rows over the dihedral group of order 28 within its time limit.
- `compare_theory.py p` (logs for p = 3, 5, 7, 13). Random, linear, semi-linear and piecewise linear difference matrices over Z_p × Z_2² (16, 49, 43 and 9 matrices), among them all four cases of Theorem CT3 and case (c) with both dimensions. For every set K of rows it compares the ranks of the incidence matrices with Lemma CT3.1(c) (the spaces Λ_χ(K) are computed separately), Lemma CT4.1(a), Theorem CT1, Theorem CT2(a) and Theorem CT3. No mismatch. The matrices of Proposition CT4.6(c) have dim N_K = 5 for p = 7 and 13.
- `check_cubic.py p` (logs for p = 5, 7). The situation of Proposition CT4.5 for m = 4: for every c with c_1 = 1 (13 vectors for p = 5, 31 for p = 7), every e and κ, the set of points of H̄ satisfying the equations, and a search for multiplicities with all line sums 4. p = 5: 40625 cases, 40610 with a line that misses the set, 15 searched, no solution. p = 7: 521017 cases, 21 searched, no solution. The numbers of parallel classes are 6, 5, 4 as in Lemma CT4.3(d).
- `check_quadratic.py p` (logs for p = 5, 7). The situation of Proposition CT4.6 for m = 4: multisets on a conic with all line sums 4. p = 5: 6 multisets, all with support on a line. p = 7: 32 multisets, 12 with support not on a line.
- `explore_five_rows.py` (exploration only, floating-point linear programming, not a proof): for p ≤ 23 it finds no vector c for which five pairwise orthogonal ±1 rows could satisfy Σ c_i r_i ≡ 0 (mod p), even with rational multiplicities of the columns.

## 7. What is not proved, and the literature

Not proved: stages for subnets with five or more rows when p ≥ 5; the dihedral groups of order 4p for p ≥ 5 (sampled only, see §6); any statement about nets without central translations; anything about planes.

What is known, from the sources we read:

- [M91a]: stages k ≤ 3 for all nets (Theorem 4.2 gives the p-rank of every 3-net). Its Table 1 lists computed rank sequences for nets of difference matrices, among them two of order 12.
- [M91b] (read in full). Theorem 2: the conjecture for 4-nets of prime order p with a central translation of order p. Theorem 3 and Corollary 4: the conjecture for translation nets with abelian translation group. The method of §2–§3 here (the group algebra of the translation group, the nilpotent operator τ − 1) is that of [M91b].
- [M93] (read in full). Theorem 5: if the conjecture holds for a k-net of order n with p ∥ n, it holds for its direct product with any k-net of order n', p ∤ n'. It also says about [M91b, Theorem 2]: "we used the uniseriality of F_p[G] for |G| = p; hence a generalization to |G| = n for p ∥ n is not immediately apparent."
- [Msl]: the list of known cases is k ≤ 3, translation nets with abelian translation group, 4-nets of prime order with a central translation, and direct products of smaller nets that satisfy the conjecture.
- [M06], [M10] (read for this purpose: introductions and all passages on translations): they treat nets of prime order only.

How the results here sit. The nets of this note have a group of central translations of order n = 4p, but the rows need not be homomorphisms, so they are in general not translation nets; where a net here is a translation net with abelian translation group, [M91b, Corollary 4] gives all stages, and where it is a direct product of a net of order p and a net of order 4, [M93, Theorem 5] reduces its stages to those of the factor of order p. The linear matrices s_i(z, e) = (λ_i z, μ_i e) are of both kinds; the matrices of Proposition CT4.6(c) are of neither kind in general. For m = 1 the statements of §4.1 are in [`difference-matrix-nets.md`](difference-matrix-nets.md).

We did not find Theorems CT1 to CT4 in these sources. We could not read S. T. Dougherty, *Nets and their codes*, Des. Codes Cryptogr. 3 (1993) 315–331, D. Gluck, *A note on permutation polynomials and finite geometries*, Discrete Math. 80 (1990) 97–100 (the source of the exponential-sum method according to [M10]), or R. Peeters, *On the p-ranks of net graphs* (1995), and we did not obtain a list of the papers citing [M91b]. So this is a statement about what we read, not a claim that the results are new.

- [M91a] G. E. Moorhouse, Bruck nets, codes, and characters of loops, Des. Codes Cryptogr. 1 (1991) 7–29; author's version https://ericmoorhouse.org/pub/loop1.pdf. Read in part: §1–§3 and the statement of Theorem 4.2.
- [M91b] G. E. Moorhouse, Codes of nets with translations, in: Advances in Finite Geometries and Designs, Oxford Univ. Press, 1991, 327–336; author's version https://ericmoorhouse.org/pub/james.pdf.
- [M93] G. E. Moorhouse, On codes of Bruck nets and projective planes, in: Coding Theory, Design Theory, Group Theory (Marshall Hall Conference), Wiley, 1993, 237–242; author's version https://ericmoorhouse.org/pub/dp.pdf.
- [M06] G. E. Moorhouse, Ranks of nets, Quasigroups Related Systems 14 (2006) 61–72; https://ericmoorhouse.org/pub/qrs.pdf.
- [M10] G. E. Moorhouse, Codes of nets and projective planes, Contemp. Math. 523 (2010); https://ericmoorhouse.org/pub/4nets.pdf.
- [Msl] G. E. Moorhouse, p-Ranks of nets (slides); https://ericmoorhouse.org/slides/quasigp.pdf.

**Addendum.** [`sign-rows-and-five-rows.md`](sign-rows-and-five-rows.md) extends Lemma CT4.1(b) to every odd prime and Theorem CT3 (1)–(3) to five rows for p ≥ 5, six rows for p ≥ 7 and seven rows for p ≥ 11, so the statements above marked as open for five or more rows are settled except when Aff(K) ≠ 0. For the dihedral groups with p ≥ 5 see the repository [moorhouse-rank-conjecture-counterexamples-odd-primes](https://github.com/yudaikobayashi/moorhouse-rank-conjecture-counterexamples-odd-primes), where stage 5 fails.
