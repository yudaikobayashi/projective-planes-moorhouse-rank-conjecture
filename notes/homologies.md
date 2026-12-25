# 11. Homology groups of order n − 1 give non-special 3-nets

**Proposition 11.1.** Let Π be a projective plane of order n > 2, let p be a prime with p ∥ n, and let H be a group of homologies with centre C and axis a, |H| = n − 1, such that every homomorphism H → F_p^* is trivial (for example gcd(n − 1, p − 1) = 1). Let 𝒜 = Π ∖ a. Then for any three points y_1, y_2, y_3 of a, the 3-net of 𝒜 with these parallel classes is not special: its F_p-relation space is 2-dimensional (only the constant relations).

*Proof.* Let R be the relation space and T ⊂ R the constant relations (constant c_i on class i, c_1 + c_2 + c_3 = 0), dim T = 2. H fixes every point of a, so it acts on the 3-net and on R, and it fixes T pointwise. By Lemma 11.0 below dim R ≤ 3, so H acts on R/T by a homomorphism H → F_p^*, which is trivial. Since p ∤ n − 1 = |H|, R = T ⊕ R' with R' an H-submodule isomorphic to R/T, so H fixes every element of R.

A homology ≠ 1 fixes only the lines through C and the line a. So on the lines through y_i other than a, H has two orbits: {y_iC} and the other n − 1 lines. An H-invariant relation takes a value α_i on y_iC and β_i on the other lines of class i. The point C gives α_1 + α_2 + α_3 = 0. A point P ≠ C on y_jC gives α_j + Σ_{i≠j} β_i = 0. A point P with CP ∩ a ∉ {y_1, y_2, y_3} (there is one, as n + 1 > 3) gives β_1 + β_2 + β_3 = 0. Hence α_j = β_j for all j and the relation is constant on each class. So R = T. ∎

**Lemma 11.0** (Moorhouse 1991, Theorem 4.2; proof included for completeness). Let p ∥ n. The F_p-relation space R of a 3-net of order n has dim R = 2 + dim Hom(L, F_p) ≤ 3, where L is a loop coordinatising the net.

*Proof.* Coordinatise the net by a loop L (identity e) so that the lines of the three classes are indexed by L and the point (x, y) lies on the lines x, y, xy. A relation is (f, g, h) with f(x) + g(y) + h(xy) = 0 for all x, y. With y = e and x = e: h(x) = −f(x) − g(e) and h(y) = −g(y) − f(e). Substituting, φ := h − h(e) satisfies φ(xy) = φ(x) + φ(y), i.e. φ ∈ Hom(L, F_p), and (f, g, h) is determined by φ and the constants (f(e), g(e)) subject to one linear condition: dim R = 2 + dim Hom(L, F_p). If φ_1, φ_2 were linearly independent, (φ_1, φ_2) : L → F_p² would be onto (its image is a subgroup not contained in a line), and its fibres, the cosets of its kernel, all have the same size, so p² | n. ∎

The proof of 11.1 needs dim R ≤ 3: otherwise H could act on R/T through a non-trivial irreducible F_p-representation (of dimension ord_{n−1}(p) when n − 1 is prime).

An earlier result of the same kind is Moorhouse 1991, Corollary 4.3: a 3-net of order n ≡ 2 (mod 4) that extends to a 4-net has 2-rank 3n − 2, i.e. it is not special for p = 2. We did not find Proposition 11.1 in the literature we searched.

**Check** ([`code/author/homology_3net_check.py`](../code/author/homology_3net_check.py), log next to it). In PG(2, p), p = 3, 5, 7, 11 (where Hom(H, F_p^*) ≠ 1, so 11.1 does not apply): dim R = 3, and the H-invariant relations are exactly the constant ones (dimension 2), as the orbit computation in the proof says; the non-constant relation is the linear one, on which H acts by a non-trivial character. dim R = 2 + dim Hom(L, F_p) for Z_n (n ≤ 18, p | n) and Z_3 × Z_3 (dim R = 4, allowed since 9 | n).

**Lean.** Lemma 11.0 (`ThreeNet.finrank_relations_le_three`, for p² ∤ n) and Proposition 11.1 (`prop_11_1`, for n > 2; for n = 2 it fails, AG(2, 2) has the relation x + y + (x + y) = 0) are formalised in [`lean/`](../lean/README.md).

**Corollary 11.2.** If the assumption of Theorem C (all 3-subnets special, the case k = n − 1) holds for n and p, then no plane of order n with p ∥ n has a homology group of order n − 1 with all homomorphisms to F_p^* trivial. In particular, for (n, p) = (24, 3): **a projective plane of order 24 with a homology of order 23 would be a counterexample to the case k = n − 1 of Moorhouse's revised conjecture ([`codes.md`](codes.md), §1.4) for p = 3.**

For n = 12, 20, 28, … (n = 4p) Theorem C already excludes the whole plane under the same assumption, so the corollary is new only for other orders, such as n = 24 (p = 3, m = 8, outside Theorems B and D). It does not say anything unconditionally. The desarguesian planes PG(2, p) are not affected: there H → F_p^* is an isomorphism, and its non-trivial character carries the non-constant relation.

For n = 24 the plane, if it exists, has Aut Π = ⟨ψ⟩ ≅ Z_23 ([projective-plane-order-24-collineation-group](https://github.com/yudaikobayashi/projective-plane-order-24-collineation-group)).

Confidence: Proposition 11.1 with Lemma 11.0: machine-checked (Lean). Corollary 11.2 in the form "some 3-subnet is not special": 99%. In the form "the rank inequality fails for some |K| = n − 1" it uses Proposition 6.7 and Theorem 1.3 (duality, checked by computer on PG(2, p)): 98%.
