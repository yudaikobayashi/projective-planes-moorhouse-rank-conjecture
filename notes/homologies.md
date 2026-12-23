# 11. Homology groups of order n − 1 give non-special 3-nets

**Proposition 11.1.** Let Π be a projective plane of order n, let p be a prime with p ∥ n, and let H be a group of homologies with centre C and axis a, |H| = n − 1, such that every homomorphism H → F_p^* is trivial (for example gcd(n − 1, p − 1) = 1). Let 𝒜 = Π ∖ a. Then for any three points y_1, y_2, y_3 of a, the 3-net of 𝒜 with these parallel classes is not special: its F_p-relation space is 2-dimensional (only the constant relations).

*Proof.* Let R be the relation space and T ⊂ R the constant relations (constant c_i on class i, c_1 + c_2 + c_3 = 0), dim T = 2. H fixes every point of a, so it acts on the 3-net and on R, and it fixes T pointwise. By the case |K| = 3 (Moorhouse; [`codes.md`](codes.md), (E) and the remark after it) dim R ≤ 3, so H acts on R/T by a homomorphism H → F_p^*, which is trivial. Since p ∤ n − 1 = |H|, R = T ⊕ R' with R' an H-submodule isomorphic to R/T, so H fixes every element of R.

A homology ≠ 1 fixes only the lines through C and the line a. So on the lines through y_i other than a, H has two orbits: {y_iC} and the other n − 1 lines. An H-invariant relation takes a value α_i on y_iC and β_i on the other lines of class i. The point C gives α_1 + α_2 + α_3 = 0. A point P ≠ C on y_jC gives α_j + Σ_{i≠j} β_i = 0. A point P with CP ∩ a ∉ {y_1, y_2, y_3} (there is one, as n + 1 > 3) gives β_1 + β_2 + β_3 = 0. Hence α_j = β_j for all j and the relation is constant on each class. So R = T. ∎

The proof uses dim R ≤ 3. Without it the argument fails: H can act on R/T through a non-trivial irreducible F_p-representation (of dimension ord_{n−1}(p) when n − 1 is prime).

**Corollary 11.2.** If the assumption of Theorem C (all 3-subnets special, the case k = n − 1) holds for n and p, then no plane of order n with p ∥ n has a homology group of order n − 1 with all homomorphisms to F_p^* trivial. In particular, for (n, p) = (24, 3): **a projective plane of order 24 with a homology of order 23 would be a counterexample to the case k = n − 1 of Moorhouse's conjecture for p = 3.**

For n = 12, 20, 28, … (n = 4p) Theorem C already excludes the whole plane under the same assumption, so the corollary is new only for other orders, such as n = 24 (p = 3, m = 8, outside Theorems B and D). It does not say anything unconditionally. The desarguesian planes PG(2, p) are not affected: there H → F_p^* is an isomorphism, and its non-trivial character carries the non-constant relation.

For n = 24 the plane, if it exists, has Aut Π = ⟨ψ⟩ ≅ Z_23 ([projective-plane-order-24-collineation-group](https://github.com/yudaikobayashi/projective-plane-order-24-collineation-group)).

Confidence: 95% (by hand; it depends on the bound dim R ≤ 3, as used elsewhere in these notes).
