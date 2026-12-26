# (C, ℓ)-transitive planes of order 20: the possible elation groups, and what the 5-ranks say

> **Status.** Not peer reviewed, not formalised. The derivations and the programs were made by AI (Claude, Anthropic); every statement was derived a second time, independently, and the finite parts were recomputed by a separate program (§6). No claim of novelty is made (§7).

**Result.** Let Π be a projective plane of order 20 that is (C, ℓ)-transitive for a flag (C, ℓ), with elation group G of order 20.

1. G is Z₂² × Z₅ (= Z₂ × Z₁₀) or D₂₀, the dihedral group of order 20. The other three groups of order 20 are excluded by a theorem of Drake (1979).
2. In both cases Π gives a generalized Hadamard matrix GH(20; EA(4)), i.e. three Hadamard matrices of order 20 whose entrywise product is the all-ones matrix. The existence of a GH(20; EA(4)) is open in the sources we read (§2).
3. For G = Z_p × Z₂^s (n = 2^s p) we determine the F_p-dimension of every character component of the code of the plane, a duality for each character, and all relation spaces of the subnets of at least n − 3 classes ≠ C (n = 20).

**This does not prove that no such plane exists.** Every rank computed here is forced by the identities of difference matrices, and each character component has models (§5).

Notation: F = F_p. Z_m is the cyclic group of order m; 𝒪_p is the ring of p-adic integers. For a set K of parallel classes of an affine plane, N_K is the space of F-linear relations between (the indicator functions of) the lines of the classes in K, and d(K) = dim N_K. *Stage* (K, i) is the inequality d(K) − d(K ∖ i) ≤ |K| − 1 of Moorhouse's rank conjecture. A 3-net is *special* if d = 3.

## 1. The correspondence

Let Π be a projective plane of order n ≥ 3, (C, ℓ) a flag, and G the group of all elations with centre C and axis ℓ. G is semiregular on the n affine points of each line ≠ ℓ through C; Π is **(C, ℓ)-transitive** if |G| = n.

**Proposition 1.1** (Jungnickel 1979, Proposition 1.6). (a) Let Π be (C, ℓ)-transitive. Let J be the set of the n lines ≠ ℓ through C and X₀, …, X_{n−1} the points of ℓ other than C. There are maps u_i : J → G, u₀ ≡ 1, such that

> (DM) for all i ≠ l the map j ↦ u_i(j) u_l(j)⁻¹ is a bijection J → G,

and the affine plane Π ∖ ℓ is: points J × G; lines {j} × G (the class ∞ of C) and g·s_i := {(j, g u_i(j)) : j ∈ J}, g ∈ G (the class of X_i); h ∈ G acts by (j, g) ↦ (j, hg).

(b) Conversely, a group G of order n and n maps u_i : J → G, |J| = n, with (DM) define in this way an affine plane whose projective closure is (C, ℓ)-transitive with elation group G.

*Proof.* (a) G is regular on the affine points of every j ∈ J. An element of G that fixes an affine line m ∌ C fixes the points m ∩ j, so it is 1; hence G is regular on the n affine lines through X_i. Choose a line s_i through each X_i, write s_i ∩ j = u_i(j)·(s₀ ∩ j), and call the point g·(s₀ ∩ j) (j, g). Then g·s_i = {(j, g u_i(j))}. For i ≠ l the lines g·s_i and h·s_l meet in exactly one point, i.e. there is exactly one j with u_i(j)u_l(j)⁻¹ = g⁻¹h. This is (DM).
(b) By the same computation two lines of different classes meet in one point; lines of one class are disjoint. So the n + 1 classes of n lines on n² points form an affine plane. Left multiplication by h fixes every class and every line {j} × G, so it is an elation with centre C and axis ℓ; G has order n, the maximum. ∎

So Π is the same thing as an n × n difference matrix over G with λ = 1, equivalently a GH(n; G).

*Remark 1.2 (relative difference sets).* If a plane of order n has an (n, n, n, 1) relative difference set in an abelian group and n is even, then n is a power of 2 (Ganley 1976; for all n, n is a prime power: Blokhuis, Jungnickel, Schmidt 2002; we know both through Zhou, arXiv:1211.2942, Theorem 1.1). The hypothesis is an abelian group of order **n²** acting regularly on the affine points. Such a plane is (C, ℓ)-transitive, but a (C, ℓ)-transitive plane is only given a group of order n. So these theorems do not exclude Z₂ × Z₁₀ as an elation group here.

## 2. The groups of order 20

**Theorem 2.1** (Drake 1979, Theorem 1.10). Let G be a finite group of even order s with a cyclic Sylow 2-subgroup, and t odd. Then there is no 3 × st matrix (h_ij) over G such that for any two rows i ≠ l the sequence h_ij h_lj⁻¹ contains every element of G equally often.

*Proof.* By Burnside's transfer theorem G has a quotient Z_e, e = 2^f > 1 the order of a Sylow 2-subgroup. The image is a 3 × ev matrix over Z_e with the same property, v odd. Subtract row 1 from all rows. Now row 2, row 3 and row 3 − row 2 each contain every element of Z_e exactly v times, so each has sum ve(e − 1)/2 ≢ 0 (mod e). But the sum of row 3 − row 2 is the difference of two equal sums, 0. ∎

**Corollary 2.2.** A group of order 20 is Z₅ ⋊ K with |K| = 4. For K ≅ Z₄ the action has kernel of order 4, 2 or 1: Z₂₀, Dic₅, F₂₀. For K ≅ Z₂² it is trivial or has kernel of order 2: Z₂² × Z₅, and D₂₀ ≅ D₁₀ × Z₂. In the first three groups the Sylow 2-subgroup is Z₄, so there is not even a 3-row difference matrix with λ = 1. Hence G is **Z₂² × Z₅** or **D₂₀**. ∎

In both groups P = Z₅ is normal (and characteristic) with G/P ≅ Z₂².

**Proposition 2.3.** Let G be Z₂² × Z₅ or D₂₀, (u_i) an n × n difference matrix over G, n = 20, and q_i(j) the image of u_i(j) in Q = G/P ≅ Z₂². Then (q_i(j)) is a GH(20; EA(4)): the quotient of any two rows, and of any two columns, contains every element of Q 5 times. For the three characters χ ≠ 1 of Q the matrices H_χ = (χ(q_i(j))) are Hadamard matrices of order 20 with H_{χ₁} ∘ H_{χ₂} ∘ H_{χ₃} = J. Conversely, three Hadamard matrices of order 20 with entrywise product J give a GH(20; EA(4)).

*Proof.* For i ≠ l the elements u_i(j)u_l(j)⁻¹ run through G, so their images run through Q five times each (this is Drake's Proposition 1.8). So Σ_j χ(q_i(j))χ(q_l(j)) = 0 for χ ≠ 1, H_χH_χᵀ = 20I = H_χᵀH_χ, and Fourier inversion on Q gives the statement for columns. The product of the three characters χ ≠ 1 is 1. Conversely, two of the matrices define q_i(j) ∈ Q, the third is the product character, and Fourier inversion gives the balance. ∎

**The status of GH(20; EA(4)).** Three sources, all read:

- Akiyama, Suetake and Tanaka (RIMS Kôkyûroku 1687 (2010) 131–138, in Japanese) write that almost nothing is known about generalized Hadamard matrices over elementary abelian groups of order 2^t, t ≥ 2, and that the smallest such case is GH(20; EA(4)), referring to de Launey's chapter V.5 of the *Handbook of Combinatorial Designs* (not read by us). (Orders 4, 8, 12, 16 exist, so we read this as "the smallest unsettled case"; the paper does not use the word "open".) They announce, with sketched proofs and one computer step, that the full automorphism group of a class regular STD₅[20; 4] has order 2^α or 2^α·3 with α ≥ 2, conjecture that the order is always 4, and give a (4, 12; 5) difference matrix (12 rows instead of 20; the previous record was 9).
- P. Lampio's dissertation (Aalto University, 177/2015), Table 3.1, marks GH(20; EA(4)) with "?", the sign for open cases. It is the smallest order with an open case in the table.
- An online index of existence results (Hadamard Existence Atlas, version of December 2026) lists it as open in 2015, with no later resolution found.

We found no later construction or non-existence proof. So: *a (C, ℓ)-transitive plane of order 20 gives an object whose existence is, as far as we know, open.*

*Remark 2.4 (the full group).* Let A be the stabiliser of (C, ℓ) in Aut Π. A normalises G and P, so it acts on the design of Proposition 2.3 (points: the 80 P-orbits of affine points; blocks: the 80 P-orbits of lines not through C). An element acting trivially there fixes every line through C and every point of ℓ, so it is in G, and then in P. Hence A/P embeds in the automorphism group of a class regular STD₅[20; 4], and *if* the announced theorem above is right, |A| = 5·2^α or 5·2^α·3. A stronger statement follows from the (also not peer reviewed, partly computational) results of the companion repository `projective-plane-order-20-solvable-collineation-group`: there |Aut Π| ≤ 27 unless Aut Π ≅ Z₁₉, so here **Aut Π = G** has order exactly 20.

## 3. G = Z_p × Z₂^s: the rank of every character component

Let p be an odd prime, Q = Z₂^s with s ≥ 2 (s = 1 is excluded by Theorem 2.1), P = ⟨τ⟩ ≅ Z_p, G = P × Q, n = 2^s p, and let (u_i)_{i∈I}, |I| = n, be an n × n difference matrix over G with u₀ ≡ 1. Write u_i(j) = τ^{a_i(j)} q_i(j), a_i(j) ∈ F, q_i(j) ∈ Q. For n = 20: p = 5, s = 2.

Let R = F[P] = F[Δ]/(Δ^p), Δ = τ − 1, with the involution * : τ ↦ τ⁻¹; Δ* = −τ⁻¹Δ and Σ_a τ^a = Δ^{p−1}. For a character χ of Q put

v_i^χ = (χ(q_i(j)) τ^{a_i(j)})_{j∈J} ∈ R^J,  M_χ = the n × n matrix with rows v_i^χ,  H_χ = (χ(q_i(j))) = M_χ mod Δ.

On R^J let ⟨x, y⟩ = Σ_j x_j y_j* ∈ R. The coefficient of τ⁰ in ⟨x, y⟩ is the dot product for the F-basis τ^b e_j, so for an R-submodule W the dot-product orthogonal space is W^⊥ = {y : ⟨x, y⟩ = 0 for all x ∈ W}, and dim W + dim W^⊥ = np.

The functions on the affine points form F[G]^J, the line g·s_i is g·Σ_j u_i(j)e_j, and with the idempotents e_χ of F[Q] we have e_χF[G] ≅ R; the χ-component of s_i is v_i^χ. The line {j} × G has component 0 for χ ≠ 1 and a non-zero multiple of Δ^{p−1}e_j for χ = 1. So for K ⊆ I

N_K = ⊕_χ N_K^χ,  N_K^χ = {c ∈ R^K : Σ c_i v_i^χ = 0},  d_χ(K) := dim_F N_K^χ,

and adding the class ∞ changes only the component χ = 1: N¹_{K∪∞} ≅ {c ∈ R^K : Σ c_i v_i¹ ∈ Δ^{p−1}R^J}.

For an R-submodule W of R^J and 0 ≤ k ≤ p − 1 let A_k(W) ⊆ F^J be the set of the x̄ for which W contains an element ≡ Δ^k x̄ mod Δ^{k+1}. Then A₀ ⊆ A₁ ⊆ … ⊆ A_{p−1} and dim W = Σ_k dim A_k(W).

**Theorem 3.1.**

(a) (χ ≠ 1) The module C_χ generated by the rows of M_χ is free of rank n/2 over R and is its own orthogonal space. C_χ/ΔC_χ is the row space of the Hadamard matrix H_χ modulo p, a self-dual code of dimension n/2; and A_k(C_χ) is equal to this code for every k. In particular dim_F C_χ = np/2 (50 for n = 20).

(b) (χ ≠ 1) For K ⊆ I, |K| = k, K^c = I ∖ K: d_χ(K) − d_χ(K^c) = p(k − n/2).

(c) (χ ≠ 1) If the rows of H_χ with index in K are linearly independent modulo p, then d_χ(K) = 0. This is so for |K| ≤ 4, and for |K| = 5 if p ≥ 5. Hence for p ≥ 5: d_χ(K) = 0 for k ≤ 5 and d_χ(K) = p(k − n/2) for k ≥ n − 5.

(d) (χ = 1) Let W₁ be the module generated by the rows of M₁. It contains Δ^{p−1}R^J, so it is the component χ = 1 of the code of the affine plane; dim W₁ = n(p + 1)/2, and

A_{p−2−k}(W₁) = A_k(W₁)^⊥ (0 ≤ k ≤ p − 2), A_{p−1}(W₁) = F^J, A₀(W₁) = ⟨1⟩, A₁(W₁) = 𝒜 := ⟨1, a₁, …, a_{n−1}⟩.

For K ⊆ I, |K| = k: d₁(K^c ∪ ∞) − d₁(K) = n(p + 1)/2 − kp. We have dim 𝒜 ≥ 4; for p ≥ 5 also 𝒜 ⊆ 𝒜^⊥, so dim 𝒜 ≤ n/2 (for p = 3, 𝒜 = 1^⊥). For p = 5 the chain is ⟨1⟩ ⊆ 𝒜 ⊆ 𝒜^⊥ ⊆ 1^⊥ ⊆ F^J.

(e) (three rows) Let x, y, z be three rows. d({x, y, z}) = 3 if 1, a_y − a_x, a_z − a_x are linearly dependent in F^J ("collinear rows"), and 2 otherwise; d({∞, x, y, z}) = 3 + d({x, y, z}). So the 3-net of three rows is special if and only if the P-parts of the rows are collinear in F^J/⟨1⟩. At most min(p, 2^s) rows lie on one line of F^J/⟨1⟩.

(f) (n = 20) d = 190, 171, 153 for 20, 19, 18 rows. For 17 rows with complement {a, b, c}, d = 136 if a, b, c are collinear and 135 otherwise. So for a set K of 18 rows with complement {a, b}, stage (K, i) holds with equality if a, b, i are collinear and **fails by exactly 1 otherwise**; for every pair {a, b} it fails for at least 16 of the 18 rows i.

*Proof of (a).* Let M̃ be the matrix over Z[P] with the same entries ±τ^a. For i ≠ l, Σ_j χ(q_i(j)q_l(j)) τ^{a_i(j)−a_l(j)} = Σ_{(a,q)∈G} χ(q)τ^a = 0, so M̃M̃* = nI = M̃*M̃. Modulo p: ⟨v_i^χ, v_l^χ⟩ = 0 for all i, l, i.e. C_χ ⊆ C_χ^⊥.
*Dimension.* As a Z-linear map of Z[P]^n, M̃* is the transpose of M̃, so det(M̃)² = n^{np} and v_p(det M̃) = np/2, since p ∥ n. Let L = 𝒪_p[P]^n (row vectors). L/LM̃ has order p^{np/2}, and it is killed by n, since nx = (xM̃*)M̃, hence by p. So it is an F-space of dimension np/2 and pL ⊆ LM̃; the image of LM̃ in L/pL, which is C_χ, has dimension np − np/2. So C_χ = C_χ^⊥. The same argument with P trivial shows rank_p H_χ = n/2.
*Freeness.* Let x, y ∈ C_χ, x ≡ Δ^a x̄, y ≡ Δ^b ȳ to lowest order. Then 0 = ⟨x, y⟩ ≡ (−1)^b(x̄·ȳ)Δ^{a+b} mod Δ^{a+b+1}, so A_a ⊥ A_b for a + b ≤ p − 1. Pairing k with p − 1 − k, Σ_k dim A_k ≤ n(p − 1)/2 + n/2 = np/2. Equality holds, so A_{p−1} = A₀^⊥ has dimension n − n/2 = dim A₀ (A₀ is the row space of H_χ mod p), and A₀ ⊆ A_{p−1} gives A₀ = A₁ = … = A_{p−1}. Take x₁, …, x_{n/2} ∈ C_χ whose reductions are a basis of A₀. They are R-independent (divide a relation by the largest possible power of Δ and reduce), so they span a free module of dimension np/2, which is C_χ.

*Proof of (b).* M_χ*M_χ = 0 over R, so the space {xM_χ* : x ∈ R^J} is contained in {c ∈ R^I : cM_χ = 0}, and both have dimension np/2. So they are equal. The i-th coordinate of xM_χ* is ⟨x, v_i^χ⟩. Let W be the module generated by the v_i^χ, i ∈ K^c. Then N_K^χ = {xM_χ* : x ∈ W^⊥}, and the kernel of x ↦ xM_χ* is C_χ^⊥ = C_χ ⊆ W^⊥. So d_χ(K) = np − dim W − np/2 = np/2 − (p(n − k) − d_χ(K^c)).

*Proof of (c).* If 0 ≠ c ∈ N_K^χ, let Δ^d be the largest power dividing all c_i, c_i = Δ^d c_i′. Then Σ c̄_i′ (v_i^χ mod Δ) = 0 with not all c̄_i′ = 0. This proves the first claim. For the second: r pairwise orthogonal ±1 rows have a non-zero r × r minor, which is ±2^{r−1} times the determinant of a 0/1 matrix of size r − 1; for r − 1 ≤ 2, = 3, = 4 this determinant has absolute value at most 1, 2, 3. So for r ≤ 4, and for r = 5 if p ≥ 5, the minor is prime to p. The last claim follows with (b).

*Proof of (d).* Only the following is used, except for dim 𝒜 ≥ 4: (a_i(j)) is a GH(n; Z_p), i.e. a_i − a_l takes every value λ := n/p = 2^s times (i ≠ l), and p ∤ λ. Let N = Σ_a τ^a ∈ Z[P] and M̃ = (τ^{a_i(j)}). Then M̃M̃* = nI + λN(J − I). Applying the characters of P (for the trivial one both sides are nJ; for the others M̃M̃* = nI) we see that also M̃*M̃ = nI + λN(J − I). Modulo p,

(1) M₁M₁* = M₁*M₁ = λΔ^{p−1}(J − I).

*The socle.* The rows of M₁*M₁, i.e. λΔ^{p−1}(1 − e_j), lie in the row module W₁, and so does Δ^{p−1}v₀ = Δ^{p−1}1. So Δ^{p−1}R^J ⊆ W₁.
*Dimension.* Let ζ be a primitive p-th root of unity, 𝒪 = 𝒪_p[ζ], π = ζ − 1, and M_ζ the image of M̃. M_ζM_ζ* = nI and v_π(n) = p − 1, so v_π(det M_ζ) = n(p − 1)/2. 𝒪ⁿ/𝒪ⁿM_ζ has length n(p − 1)/2 and is killed by p. Since 𝒪/p ≅ F[Δ]/(Δ^{p−1}) = R/Δ^{p−1}R, the image of W₁ in (R/Δ^{p−1}R)^J has dimension n(p − 1) − n(p − 1)/2, and dim W₁ = n(p − 1)/2 + n.
*The chain.* By (1), ⟨x, y⟩ ∈ Δ^{p−1}R for x, y ∈ W₁, so as in (a) A_a ⊥ A_b for a + b ≤ p − 2. Pairing k with p − 2 − k for k ≤ p − 2, Σ_k dim A_k ≤ n(p − 1)/2 + n, with equality; so A_{p−2−k} = A_k^⊥ and A_{p−1} = F^J. A₀ = ⟨1⟩, since v_i ≡ 1 mod Δ. An element Σc_iv_i lies in ΔR^J iff Σc̄_i = 0; then it is Σc_i(v_i − v₀) + (Σc_i)v₀ ≡ Δ(Σc̄_ia_i + κ1) mod Δ², with arbitrary c̄_i (i ≠ 0) and κ. So A₁ = 𝒜.
*Duality.* By (1), xM₁* ∈ N¹_{I∪∞} for every x ∈ R^J. The dimension of {xM₁*} is dim W₁ = n(p + 1)/2, and dim N¹_{I∪∞} = np − (dim W₁ − n) = n(p + 1)/2. So N¹_{I∪∞} = {xM₁*}, and N¹_{K^c∪∞} consists of the xM₁* with ⟨x, v_i⟩ = 0 for i ∈ K. The kernel of x ↦ xM₁* is W₁^⊥, of dimension np − n(p + 1)/2, so d₁(K^c ∪ ∞) = np − (kp − d₁(K)) − np + n(p + 1)/2.
*dim 𝒜.* If p ≥ 5 then 1 ≤ p − 3 and 𝒜 = A₁ ⊆ A_{p−3} = 𝒜^⊥; if p = 3 then 𝒜 = A₁ = A₀^⊥. The a_i are pairwise different modulo constants, so they give n points of 𝒜/⟨1⟩. If dim 𝒜/⟨1⟩ ≤ 2, at most p + 1 lines pass through one of these points, and by the last statement of (e) each contains at most m − 1 others, m = min(p, 2^s). So n ≤ 1 + (m − 1)(p + 1). For m = 2^s < p the right side is n + 2^s − p < n, and for m = p < 2^s it is p² < n. Contradiction.

*Proof of (e).* By (c) only χ = 1 contributes. Multiplying column j by τ^{−a_x(j)} we may take a_x = 0, b = a_y, c = a_z; the functions b, c, b − c take every value of F 2^s times. An element of N¹_{xyz} is a triple of functions f₀, f₁, f₂ : F → F with

(2) f₀(g) + f₁(g + b_j) + f₂(g + c_j) = 0 for all g ∈ F, j ∈ J.

Write the f_i as polynomials of degree ≤ p − 1 and let D be the largest degree. The operator f(g) ↦ f(g + 1) − f(g) preserves (2) and lowers D ≥ 1 by exactly 1.
*D ≤ 1.* Otherwise there is a solution with D = 2, f_i = κ_ig² + μ_ig + ν_i. The coefficients of g² and g in (2) give κ₀ + κ₁ + κ₂ = 0 and 2(κ₁b_j + κ₂c_j) = const. None of κ₀, κ₁, κ₂ is 0, since none of b, c, b − c is constant. So c = αb + β with α = −κ₁/κ₂; replacing f₂(g) by f₂(g + β) we may take β = 0. The coefficient of g⁰ is a quadratic polynomial in b_j that vanishes for all values b_j ∈ F, so κ₁ + κ₂α² = 0. Hence κ₁(κ₂ + κ₁) = 0, and κ₀ = 0 or κ₁ = 0, a contradiction.
*Count.* For f_i = κ_ig + ν_i, (2) says κ₀ + κ₁ + κ₂ = 0 and κ₁b_j + κ₂c_j + Σν_i = 0 for all j. The solutions with κ = 0 have dimension 2. Since 1, b are independent, the space of the relations between 1, b, c has dimension 1 if they are dependent and 0 otherwise; κ = 0 in the second case.
*With ∞.* N_{∞xyz} is the space of the triples for which the left side of (2) is λ_j, independent of g. The difference operator maps it to N_{xyz} with kernel the 3-dimensional space of constant triples. It is onto: an element of N_{xyz} has degree ≤ 1 ≤ p − 2, so its components are differences, g_i = f_i(· + 1) − f_i, and the left side of (2) for (f_i) has difference 0. So d({∞, x, y, z}) = 3 + d({x, y, z}).
*Rows on a line.* Let rows with P-parts a₀ + λw + const, λ ∈ Λ, be given, |Λ| ≥ 2. The λ are distinct and w takes every value 2^s times. On the 2^s columns with a fixed value of w the quotient of two of these rows has constant P-part, so by (DM) its Q-parts are pairwise different. So the q-parts restricted to these columns are a |Λ| × 2^s difference matrix over Q with λ = 1, and it has at most 2^s rows.

*Proof of (f).* Let |K| = k ≥ 15. By (c) and (d), d(K) = 3·5(k − 10) + d₁(K^c ∪ ∞) + 5k − 60, and d₁(K^c ∪ ∞) = d(K^c ∪ ∞). For the small nets: d(∞) = 0; d(∞, a) = 1 (only the constants); d(∞, a, b) = 3, by the argument of (e), or by (3) below; d(∞, a, b, c) = 6 or 5 by (e). This gives 190, 171, 153, and 136 or 135. The increment from 17 to 18 rows is 17 or 18, against the bound 17. By (e) at most 2 rows i are collinear with a, b. ∎

**Remarks.** 1. By (f), in a (C, ℓ)-transitive plane of order 20 with abelian elation group Moorhouse's inequality fails for at least 190·16 = 3040 of the 3420 pairs (K, i) with K a set of 18 rows. In terms of triples of points of ℓ: the 190 triples containing C are special, and of the 1140 others at most 190·2/3, i.e. at most 126, are. So at least 1014 of the 1330 triples on ℓ are not special. That non-special triples exist in every plane of order 4p is Theorem C of this repository; here one sees which ones they are.

2. *The dihedral group.* For any G, two rows and the class ∞ form the 3-net of G itself, and

(3) d(∞, a, b) = 2 + dim Hom(G, F).

(A relation is f₀(g) + f₁(gh) = λ(h) for all g, h ∈ G; putting g = 1 and h = 1 shows that g ↦ f₁(g) − f₁(1) is a homomorphism to F, and f₀(1), f₁(1) are free.) So d(∞, a, b) = 3 for Z₂² × Z₅ and 2 for D₂₀. The duality d(K^c) − d(K) = n(n + 1 − 2|K|)/2 for sets of classes of a plane (`codes.md`, Theorem 1.3) then gives for D₂₀: d = 190, 171, 152 for 20, 19, 18 rows and d = 171 for 18 rows and ∞. So there the stage that removes ∞ from 18 rows and ∞ fails by 1 for all 190 pairs {a, b}. None of the triples of ℓ that contain C is special.

3. *The components without difference matrices.* Let p ∥ n and let C be the F_p-code of a projective plane of order n = 20, p = 5; dim C = (n² + n + 2)/2 = 211 and C^⊥ ⊂ C (`codes.md`, Proposition 1.1). Let Q ≅ Z₂² be a group of elations with common axis ℓ. The components e_χV of V = F^{421} are pairwise orthogonal of dimension 121 for χ = 1 and 100 for χ ≠ 1, and e_χC contains its orthogonal space in e_χV. So dim e_χC ≥ 61 and 50, 50, 50, and the sum is 211. So equality holds for *every* plane of order 20 with such a group Q, in particular also for G = D₂₀.

4. For the Paley type Hadamard matrix of order 20 every 7 rows are independent modulo 5, and there are 570 dependent sets of 8 rows (computed). So for this type d_χ(K) = 0 for k ≤ 7 and d_χ(K) = 5(k − 10) for k ≥ 13. The other two classes of Hadamard matrices of order 20 were not examined.

## 4. What is determined and what is not (n = 20, G = Z₂² × Z₅)

| net | d | source |
|---|---|---|
| all 21 classes | 210 | rank of the plane |
| 20, 19, 18 rows | 190, 171, 153 | 3.1(f) |
| 17 rows | 136 (complement collinear) or 135 | 3.1(f) |
| k ≥ 15 rows, each χ ≠ 1 | 5(k − 10) | 3.1(c) |
| k ≤ 5 rows, each χ ≠ 1 | 0 | 3.1(c) |
| 6 ≤ k ≤ 14 rows, each χ ≠ 1 | between max(0, 5(k − 10)) and 5(k − rank₅ of the k rows of H_χ) | not determined |
| χ = 1, any K ⊆ I | d₁(K^c ∪ ∞) − d₁(K) = 60 − 5k | 3.1(d) |
| 3 rows; 3 rows and ∞ | 3 or 2; 6 or 5 | 3.1(e) |

The stages with 6 to 14 rows are not determined by these methods.

## 5. Why no contradiction comes out

**Proposition 5.1.** (i) Theorem 3.1(a), (b) hold for every n × n matrix M̃ over 𝒪_p[P] with M̃M̃* = nI and p ∥ n (with H_χ replaced by the reduction of M̃ modulo (p, Δ)). (ii) Theorem 3.1(d), except for dim 𝒜 ≥ 4, holds for every GH(n; Z_p) with p ∥ n.

*Proof.* The proofs use nothing else. (In (i) n is even: v_p(det M̃) = np/2 is an integer.) ∎

Both kinds of matrices exist for n = 20, p = 5. A GH(20; Z₅) is found by a short search (§6); there dim 𝒜 = 9. For (i), start from a Hadamard matrix of order 20, take a pair of rows h, h′ and multiply both by the same τ^c in the columns where they agree. This keeps all inner products: on these two rows it is the matrix ½[[1 + τ^c, τ^c − 1], [τ^c − 1, 1 + τ^c]], whose product with its * is the identity. Doing this for several disjoint pairs gives matrices with entries ±τ^a that are not of the form D₁HD₂ with D₁, D₂ diagonal. So **each character component by itself has a model**, and the dimensions of the components cannot give a contradiction. A contradiction has to use the coupling of the components: the same a_i(j) in all four, and H_{χ₁} ∘ H_{χ₂} ∘ H_{χ₃} = J.

Other attempts that give nothing: the total rank 211 (Remark 3: forced by self-orthogonality); the self-orthogonality of 𝒜 (automatic for balanced differences: Σ_j(a_i(j) − a_l(j))² = 4·30 ≡ 0 mod 5); Bruck–Ryser (20 passes); the theorems on relative difference sets (Remark 1.2).

**What remains.** A proof that there is no GH(20; EA(4)) would exclude both groups at once, so that no plane of order 20 would be (C, ℓ)-transitive for a flag. We did not attempt it.

## 6. Checks

`check_cl20.py` (numpy, one thread, about half a minute; output in `check_cl20.out`):

1. Theorem 3.1(a)–(c) for matrices M̃ of the kind described in §5 with (n, p) = (12, 3), (20, 5), (28, 7), none of the form D₁HD₂: M̃M̃* = nI over Z[P], dimension np/2, self-duality, all A_k equal to the row space of H, the duality (b) for random K of every size, d_χ(K) = 0 for small K.
2. Theorem 3.1(d) for GH(n; Z_p) with (n, p) = (5, 5), (7, 7), (6, 3), (10, 5), (14, 7), (12, 3), (20, 5): dimension, socle, chain, duality for random K of every size.
3. Theorem 3.1(e) by the rank of the full incidence matrix of the 3-net, with and without ∞, for 3-row difference matrices over Z₃ × Z₂², Z₅ × Z₂², Z₇ × Z₂², Z₃ × Z₂³ (random ones, and collinear ones built from multiplications); d(∞, a) = 1 and d(∞, a, b) = 3; d(∞, a, b) = 2 for the dihedral groups.
4. The weight distribution of the left kernel modulo 5 of the Paley matrix of order 20: minimum weight 8, 2280 = 4·570 words of weight 8.

All checks pass. What cannot be tested on an example: the four components together, i.e. the statements about a full n × n difference matrix over Z_p × Z₂^s, since an example would be a plane of non-prime-power order. In particular the bound dim 𝒜 ≥ 4 and (f) rest on the proofs.

## 7. Literature

- D. A. Drake, *Partial λ-geometries and generalized Hadamard matrices over groups*, Canad. J. Math. 31 (1979) 617–627. Read: Section 1 (Definition 1.1, Proposition 1.8, Theorem 1.10, Corollary 1.11). Theorem 1.10 generalises a theorem of Hall and Paige on complete mappings.
- D. Jungnickel, *On difference matrices, resolvable transversal designs and generalized Hadamard matrices*, Math. Z. 167 (1979) 49–60. Read: pp. 49–54 (Proposition 1.6: the correspondence of §1; Theorem 2.2: a difference matrix with as many rows as columns is a generalized Hadamard matrix; Theorem 2.4: GH(2q; EA(q)), used in §6).
- K. Akiyama, C. Suetake, M. Tanaka, *クラス正則対称横断デザイン STD₅[20; 4] についてと直交配列 OA(80, 12, 4, 2) の存在*, RIMS Kôkyûroku 1687 (2010) 131–138. Read. An announcement.
- P. Lampio, *Classification of difference matrices and complex Hadamard matrices*, Aalto University publication series, Doctoral Dissertations 177/2015. Read: Chapter 3 (Table 3.1) and the beginning of Chapter 6.
- Y. Zhou, *(2ⁿ, 2ⁿ, 2ⁿ, 1)-relative difference sets and their representations*, arXiv:1211.2942. Read: Introduction.
- Not read: M. J. Ganley, *On a paper of P. Dembowski and T. G. Ostrom*, Arch. Math. 27 (1976) 93–98; A. Blokhuis, D. Jungnickel, B. Schmidt, *Proof of the prime power conjecture for projective planes of order n with abelian collineation groups of order n²*, Proc. Amer. Math. Soc. 130 (2002) 1473–1476; W. de Launey, *Handbook of Combinatorial Designs*, 2nd ed., Chapter V.5.

Sections 1 and 2 are known or immediate from known results. We did not find Theorem 3.1 in a short search, but its parts use standard methods, and we do not claim that it is new.
