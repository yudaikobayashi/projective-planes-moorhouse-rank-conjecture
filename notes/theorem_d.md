# 7. Theorem D: Theorem U for every m when p is large

Theorem U ([`theorem_u.md`](theorem_u.md), Theorem 6.5) was proved only for n = 12, 20, 28. Here we prove it for every m ≥ 2 and every prime p > max(m⁵, 8m⁴, 7^{m−1}) (with 6^{m−1} in place of 7^{m−1} when m ≤ 6). The new part is the independent type (dim V = 4): for these p we reduce it to the structure (*) of [`lemma_x.md`](lemma_x.md), which Theorem G' ([`order_4p.md`](order_4p.md), Theorem 5.3) excludes. As for Theorem C, it follows that in this range only the case |K| = n − 1 of the hypothesis is needed (Theorem D, §7.6).

The argument uses neither the support patterns of Proposition 6.2 nor flatness: it does not assume that Φ is constant on the lines of T (Lemma 6.4 gives that only when ⟨H, −1⟩ = F_p^*). Everything in this note is by hand; the programs listed in §7.7 only check intermediate statements on small p.

Thresholds: m = 2: p > 128; m = 3: p > 648; **m = 4: p > 2048**; m = 5: p > 5000; m = 6: p > 10368; m ≥ 7: p > 7^{m−1}.

**These thresholds are lowered in [`thresholds.md`](thresholds.md) (§9)** to p > max(5m³/4, W(m)), for example m = 8: p > 3845.9 and m = 9: p > 11602.4. There the independent type is reduced to (*) for p > 5m³/4 (Theorem 9.4, replacing Propositions 7.4–7.6), and (*) is excluded for p > W(m) by a lattice argument (Theorem 9.5, replacing Theorem G'). The final form of Theorem D is stated in §9.5. This note is kept as it was proved.

For orders 4p this gives Theorem U only for p > 2048. The remaining primes 11 ≤ p ≤ 2048 are done in [`theorem_u_4p.md`](theorem_u_4p.md) (§8) by a different control of h_s mod p that does not need p > 8m⁴; so for m = 4 the weaker hypothesis is enough for every odd p (Theorem C), and Theorem D adds nothing there.

## 7.1 Setting

A 4-net with classes 1, 2, 3, 4 of order n = pm, p an odd prime, p ∤ m, m ≥ 2, whose four 3-subnets are special over F_p, of independent type (dim V = 4). Notation as in [`theorem_u.md`](theorem_u.md), §6.2: the relations t_j normalised to sum exactly 0 at every point, their components a_{ij} : X_i → F_p (balanced), the functions Φ_i, the rule (R) and the set T. §6.1, §6.2 and Lemma 6.4 do not use m = 4.

Work in the coordinate plane δ_4 = 0. As in §6.5, A_3^{12} = aH, A_2^{13} = bH, A_1^{23} = (b/a)H for a subgroup H ⊂ F_p^* of order k, and T ∩ {δ_4 = 0} = {(1, s, t, 0) : s ∈ aH, t ∈ bH}. Since A_3^{12} and A_4^{12} are disjoint and nonempty, H ≠ F_p^*, so d := (p − 1)/k ≥ 2. The subgroup belonging to the coordinate plane δ_l = 0 is written H_l and its order k_l; here H = H_4, k = k_4.

To avoid a clash with the rule (R), we write the common value of Lemma 6.4 as r² and do not give the set A_1^{23} a separate letter.

Let N : F_p² → Z_{≥0} be the distribution of the pair (a_31, a_32) (sum pm). For s ∈ F_p let ℓ_s(x) = x_1 + s x_2 and let h_s be the distribution of a_31 + s a_32 on F_p (sum pm). Write ĥ(c) = Σ_y h(y) ζ^{cy}.

**Facts.**
- (N1) N̂(c, cs) = ĥ_s(c) = N̂_3(c(1, s, 0)). So N̂ is supported on the origin and the k lines ⟨(1, s)⟩, s ∈ aH. For s ∈ F_p ∖ aH (p − k values, including s = 0) and for the direction s = ∞, h_s is uniform (= m): for s ∉ aH ∪ {0} by the definition of A_3^{12} and (F3), for s = 0 and ∞ because a_31, a_32 are balanced.
- (N2) N ≤ m, because a_31 takes each value m times.
- (N3) Fourier inversion: N(x) = [m + Σ_{s∈aH} (h_s(ℓ_s(x)) − m)] / p.
- (N4) For s ∈ aH and c ≠ 0, |ĥ_s(c)|² = Φ_3(c(1, s, 0)) = σ_c(r²) by Lemma 6.4 and (F3). So r² is fixed by G := ⟨H, −1⟩ and lies in the fixed field K ⊂ Q(ζ) of G, of degree d' := [F_p^* : G] ∈ {d, d/2} over Q. All conjugates of r² are positive (they are values |ĥ_s(c)|², nonzero by (F3) since r² ≠ 0).
- (N5) Let E := Σ_y (h_s(y) − m)². Parseval for h_s gives pE = Σ_{c≠0} σ_c(r²), so E does not depend on s ∈ aH. Parseval for N gives p²ΣN² = p²m² + k·pE, so by (N2)

  kE = pΣN² − pm² ≤ p²m² − pm² < p²m².

## 7.2 An upper bound for k

**Lemma 7.1 (moments).** For s ∈ aH and 0 ≤ j ≤ p − k − 1, Σ_y h_s(y) y^j ≡ 0 (mod p).

*Proof.* Let π_j(S) = Σ_{x∈X_3} (a_31(x) + S a_32(x))^j ∈ F_p[S], of degree ≤ j. For each of the p − k values s ∈ F_p ∖ aH, h_s is uniform, so π_j(s) = m Σ_{y∈F_p} y^j = 0 (j ≤ p − 2; for j = 0 the sum is p). Since j < p − k, π_j has more roots than its degree, so π_j = 0, and π_j(s) = Σ_y h_s(y) y^j for s ∈ aH. ∎

**Lemma 7.2 (valuation).** Let π = ζ − 1 and let v_π be the π-adic valuation of Z[ζ] (v_π(p) = p − 1). For s ∈ aH, v_π(ĥ_s(1)) ≥ p − k.

*Proof.* ĥ_s(1) = Σ_{y=0}^{p−1} h_s(y)(1 + π)^y = Σ_j π^j c_j with c_j = Σ_y h_s(y) C(y, j). For j ≤ p − k − 1, C(y, j) is a polynomial in y of degree j with coefficients in Z localised at p (j! is prime to p), so p | c_j by Lemma 7.1 and v_π(π^j c_j) ≥ p − 1 + j. The terms with j ≥ p − k have v_π ≥ j ≥ p − k. ∎

**Lemma 7.3.** E ≥ (p − 1) p^{1 − 1/d}.

*Proof.* The ideal (π) is fixed by complex conjugation, so v_π(r²) = 2 v_π(ĥ_s(1)) ≥ 2(p − k). The prime p is totally ramified in Q(ζ), hence in K: (p) = 𝔓^{d'}, and (π) lies over 𝔓 with ramification index (p − 1)/d'. So

v_𝔓(r²) ≥ 2d'(p − k)/(p − 1) = 2d'(1 − 1/d + 1/(p − 1)) > 2d' − 2d'/d.

If d' = d this gives v_𝔓(r²) ≥ 2d − 1; if d' = d/2 it gives v_𝔓(r²) ≥ 2d'. In both cases v_𝔓(r²)/d' ≥ 2 − 1/d. The norm N_{K/Q}(r²) is a positive integer (all conjugates are positive) divisible by p^{v_𝔓(r²)} (𝔓 has norm p). By the inequality of arithmetic and geometric means, the average of the d' conjugates of r² is at least p^{2 − 1/d}. Each conjugate occurs (p − 1)/d' times among the σ_c(r²), c ≠ 0, so pE = Σ_{c≠0} σ_c(r²) ≥ (p − 1) p^{2 − 1/d}. ∎

**Proposition 7.4.** p^{1 − 1/d} < d m² (p/(p − 1))². In particular, if p > 8m⁴, then d > ln p and **k < e·m²·p/(p − 1) < 2.74 m²**.

*Proof.* By (N5) and Lemma 7.3, k(p − 1)p^{1 − 1/d} ≤ kE < p²m²; substitute k = (p − 1)/d. Now let p > 8m⁴ (so p ≥ 131). If d = 2: p < 4m⁴(p/(p − 1))⁴ < 4.2m⁴, false. If 3 ≤ d ≤ ln p: p^{2/3} ≤ p^{1−1/d} < (ln p) m² (p/(p−1))², so p/(ln p)^{3/2} < 1.024 m³. The left side increases with p, and at p = 8m⁴ it is already larger: 8m > 1.024 (ln 8 + 4 ln m)^{3/2} holds for m = 2 (16 > 10.9), m = 3 (24 > 16.5), and the difference increases with m. So d > ln p, p^{1/d} < e, and from p/d < m² p^{1/d} (p/(p−1))² we get k = (p − 1)/d < e m² p/(p − 1) ≤ e m²·131/130 < 2.74 m². ∎

(When d' = 1, i.e. the flat case, Lemma 7.3 gives r² ≥ p². A subgroup H of index 2 can only occur for p < 4.2 m⁴. Both agree with the patterns found for small p in §6.3.)

## 7.3 The sum-of-lines shape

**Proposition 7.5.** Let p > 8m⁴. Then for each s ∈ aH, h_s = μ_s + pF_s with μ_s ∈ Z_{≥0}, F_s : F_p → Z_{≥0}, min F_s = 0, m_s := Σ F_s ≥ 1, and

Σ_{s∈aH} m_s = m (so k ≤ m), N(x) = Σ_{s∈aH} F_s(ℓ_s(x)).

So the points (a_31(x), a_32(x)), x ∈ X_3, lie on at most m lines {ℓ_s = u} (s ∈ aH, F_s(u) > 0; parallel lines are allowed), and every point of each of these lines is occupied. The same holds for the pairs (a_21, a_23) of class 2 and (a_12, a_13) of class 1, and in the other three coordinate planes.

*Proof.* N is an integer, so by (N3) Σ_{s∈aH} h_s(ℓ_s(x)) ≡ (k − 1)m (mod p) for all x ∈ F_p².

If k = 1, then h_s ≡ 0 (mod p), h_s = pF_s, and N = F_s∘ℓ_s.

If k ≥ 2, fix s ∈ aH. For s' ∈ aH ∖ {s}, the difference operator along v = (−s', 1) kills h_{s'}∘ℓ_{s'} (ℓ_{s'}(v) = 0) and acts on h_s∘ℓ_s as a difference with step s − s' ≠ 0. Applying the k − 1 operators kills the constant too, so the (k − 1)-fold difference of h_s mod p (with nonzero steps) vanishes. A difference with nonzero step lowers the degree of a polynomial function F_p → F_p (degree ≤ p − 1) by exactly 1, so h_s mod p is a polynomial of degree ≤ k − 2.

Suppose h_s mod p is non-constant, of degree j ≤ k − 2. It takes each value at most j times, so Σ_y h_s(y) ≥ j·q(q − 1)/2 with q = ⌊p/j⌋. By Proposition 7.4, j < 2.74m² ≤ 3m², and 3m²(4m + 2) ≤ 8m⁴ < p for m ≥ 2, so q ≥ 4m + 2 and

Σ_y h_s(y) ≥ (p − j)(4m + 1)/2 ≥ p(4m + 1)²/(2(4m + 2)) > pm,

a contradiction. So h_s ≡ μ_s (mod p). Let μ_s = min h_s ≤ m < p and F_s = (h_s − μ_s)/p. Then m_s = m − μ_s ≤ m, and m_s ≥ 1, since m_s = 0 would make h_s uniform, contrary to s ∈ aH. By (N3),

N(x) = (m − Σ_s m_s)/p + Σ_s F_s(ℓ_s(x)).

The lines {ℓ_s = u} with F_s(u) > 0 number at most Σ m_s ≤ km < 3m³ < p, so they do not cover F_p². At an uncovered point N = (m − Σ m_s)/p is a non-negative integer with 0 ≤ m − Σ m_s < p, so Σ m_s = m. The other classes and planes are the same argument with the roles of the classes exchanged (Proposition 7.4 holds in each coordinate plane). ∎

*Remark.* Since ĥ_s(c) = pF̂_s(c) for c ≠ 0, the F_s are homometric by (N4); by Parseval the m_s² are congruent mod p, and p > 2m gives m_s = m/k for all s, so k | m. This is not used below. For example, for k = 2 both the "cross" (F = 2δ) and the "parallel pair" (F = δ_u + δ_{u'}) of §6.5 have this shape.

## 7.4 Excluding k ≥ 2

**Proposition 7.6.** Let p > max(m⁵, 8m⁴). Then k_l = 1 for every coordinate plane δ_l = 0.

*Proof.* By symmetry suppose k = k_4 ≥ 2. By Proposition 7.5 the sum-of-lines shape holds in all four coordinate planes. Let (A, B, C) := (a_41, a_42, a_43) : X_4 → F_p³.

(1) *The lines of class 4 lie on few lines of F_p³.* In the plane δ_3 = 0, class 4 sees the pair (a_41, a_42), so by Proposition 7.5 each (A, B, C)(x_4) lies on one of at most m planes A + s'B = u' with s' ∈ A_4^{12} ⊂ F_p^*. In the plane δ_1 = 0, class 4 sees (a_42, a_43), giving at most m planes B + r'C = u'' with r' ∈ A_4^{23} ⊂ F_p^*. The normals (1, s', 0) and (0, 1, r') are independent, so (A, B, C) takes values in the union of at most m² lines Λ of F_p³, with directions (s'r', −r', 1). Each point of F_p³ is the value of at most m lines x_4 (A is balanced), and |X_4| = pm, so at least p points are occupied. Hence some line Λ contains more than p/m² occupied points (p/m² is not an integer).

(2) *Each line of class 4 lies on a plane with normal (1, s, t) for every s ∈ aH.* Write the lines of Proposition 7.5 for classes 3, 2, 1 as
(s, u): a_31 + s a_32 = u (s ∈ aH), (t, v): a_21 + t a_23 = v (t ∈ bH), (ρ, w): a_12 + ρ a_13 = w (ρ ∈ (b/a)H);
each class has at most m of them. Fix x_4 and s ∈ aH, and a line (s, u) (it exists since m_s ≥ 1). Let x_3 be a line of class 3 with (a_31, a_32)(x_3) on (s, u), put X := a_32(x_3), let P = x_3 ∩ x_4, and let x_1, x_2 be the lines of classes 1, 2 through P, lying on (ρ, w) and (t, v). The relations t_1, t_2, t_3 at P give

a_21(x_2) + a_31(x_3) + A = 0, a_12(x_1) + a_32(x_3) + B = 0, a_13(x_1) + a_23(x_2) + C = 0,

and substituting the three line equations gives

(t/ρ − s)·X = −[A + (t/ρ)B + tC + u + v + (t/ρ)w].

If t ≠ sρ, this fixes X for the pair ((t, v), (ρ, w)); there are at most m² such pairs. The p points of the line (s, u) are indexed by X, and all are occupied. Since p > m², choose x_3 with X outside these ≤ m² values. Then t = sρ ∈ bH and

A + sB + tC = −(u + v + sw).

So for every s ∈ aH, (A, B, C)(x_4) lies on a plane of the family 𝔓 of planes with normal (1, s, t), (s, t) ∈ aH × bH, and constant −(u + v + sw) for a triple of lines with t = sρ. There are at most m³ planes in 𝔓.

(3) *Contradiction.* A plane of 𝔓 not containing Λ meets Λ in at most one point. Since p/m² > m³ (p > m⁵), there is an occupied point v ∈ Λ such that every plane of 𝔓 through v contains Λ. Apply (2) to a line x_4 with (A, B, C)(x_4) = v: for every s ∈ aH there is t ∈ bH with (1, s, t)·(s'r', −r', 1) = 0, i.e. t = r'(s − s'). The map s ↦ r'(s − s') is injective and |aH| = |bH| = k, so r'(aH − s') = bH. The elements of a coset of a subgroup of order k ≥ 2 of F_p^* sum to 0. Summing, −k r' s' = 0, which is false since p ∤ k and r', s' ≠ 0. ∎

The sum of a coset is used only in the last line; for k = 1 the equation r'(a − s') = b can hold, and that case is treated in §7.5. A coherent 4-net has k = 1 in the relevant plane (N is one line with multiplicity m), so this argument does not exclude coherent nets.

## 7.5 Reduction of the independent type to (*)

**Lemma 7.7.** Let h : F_p → Z with Σ h = pm, and suppose p² divides ĥ(c)·conj(ĥ(c)) in Z[ζ] for some c ≠ 0. Then h is constant mod p: h = μ + pg with μ = min h, g ≥ 0 integer valued, min g = 0, and ĥ(c) = pĝ(c) for all c ≠ 0.

*Proof.* In Z[ζ], (p) = (π)^{p−1}, and (π) is fixed by complex conjugation, so v_π(ĥ(c)) = v_π(conj ĥ(c)) ≥ p − 1, i.e. ĥ(c) = pβ with β ∈ Z[ζ]. Applying Galois automorphisms, ĥ(c') = p σ_{c'/c}(β) for all c' ≠ 0. Let β_1 := σ_{1/c}(β) = Σ_j b_j ζ^j (b_j ∈ Z). Fourier inversion gives h(y) = m + Tr_{Q(ζ)/Q}(β_1 ζ^{−y}) = m − Σ_j b_j + p b_y. ∎

**Theorem 7.8.** Let m ≥ 2 and let p be a prime with p > max(m⁵, 8m⁴). A 4-net of order pm whose four 3-subnets are special over F_p and which is of independent type has the structure (*) of Proposition 3.2: there is a relation (ψ_1, …, ψ_4) with Σ_i ψ_i(L_i P) = 0 at every point, ψ_i non-constant, #{x ∈ X_i : ψ_i(x) = c} = p g_i(c) with Σ_c g_i(c) = m.

*Proof.* (p > m⁵ gives p ∤ m.) By Proposition 7.6, k_4 = 1: aH = {a}, bH = {b}. Take the word w = t_1 + a t_2 + b t_3 ∈ T. Its components ψ_3 = a_31 + a a_32, ψ_2 = a_21 + b a_23, ψ_1 = a a_12 + b a_13 = a(a_12 + (b/a)a_13) have distributions p g_3, p g_2, p g_1 (Proposition 7.5 with k = 1, for classes 3, 2, 1). No ψ_i is constant: otherwise |S(ψ_i)| = n, and by (R) all four components are constant, so w is a constant relation, contrary to dim V = 4.

Let h_4 be the distribution of ψ_4 (sum pm). By (R) applied to cw (also in T), |ĥ_4(c)| = |ĥ_1(c)| = p|ĝ_1(c)| for all c ≠ 0, so p² divides |ĥ_4(c)|² in Z[ζ]. By Lemma 7.7, h_4 = μ + pg_4 with m' := Σ g_4 = m − μ and |ĝ_4(c)| = |ĝ_1(c)| (c ≠ 0). Parseval gives pΣg_4² − m'² = pΣg_1² − m², so p | (m − m')(m + m'). Since 0 ≤ m − m' ≤ m < p and 0 < m + m' ≤ 2m < p, m' = m, μ = 0 and h_4 = p g_4. The sum is 0 at every point because each t_j is normalised to sum 0. ∎

The relation of Theorem 7.8 has exactly the properties used in [`order_4p.md`](order_4p.md), §5.1–§5.2: pairwise independence (points ↔ X_i × X_j), P(ψ_i = c) = g_i(c)/m, sum 0, non-constant components, p ∤ m. So Lemma 5.1, Lemma B and Theorem G' apply to it.

## 7.6 Theorem U for every m, and Theorem D

Put p_0(m) := max(m⁵, 8m⁴, 7^{m−1}), and p_0(m) := max(m⁵, 8m⁴, 6^{m−1}) for m ≤ 6.

**Theorem 7.9 (Theorem U for every m).** Let m ≥ 2 and let p be a prime with p > p_0(m). A 4-net of order pm whose four 3-subnets are special over F_p is of coherent type. No assumption on dim N is needed.

*Proof.* By §6.1, dim V ∈ {2, 3, 4}. If dim V = 3, the proof of Lemma 6.1 (Proposition 3.2 read with V in place of N/const; it does not use m = 4) gives (*). If dim V = 4, Theorem 7.8 gives (*). In both cases Theorem G' (Theorem 5.3) excludes (*), since p > 7^{m−1} (or 6^{m−1} when m ≤ 6). So dim V = 2, the coherent type. ∎

**Corollary 7.10 (a statement about nets, unconditional).** Let m ≥ 2 and p > p_0(m) prime. There is no net of order pm with classes 1, 2 and m further classes in which all C(m + 2, 3) − C(m, 3) of the 3-subnets that contain class 1 or class 2 are special over F_p.

*Proof.* As Corollary 6.6: the further classes are pairwise coherent with respect to 1, 2 by Theorem 7.9 and Proposition 2.5(b), and Lemma 2.3 allows at most min(p, m) − 1 = m − 1 of them. ∎

**Theorem D (first form).** Let m ≥ 2 and let p be a prime with p > p_0(m), that is, p > max(m⁵, 8m⁴, 7^{m−1}), or p > max(m⁵, 8m⁴, 6^{m−1}) if m ≤ 6 (m = 4: p > 2048; m = 5: p > 5000; m = 6: p > 10368; m ≥ 7: p > 7^{m−1}). If M_{n−1}(𝒜) holds for every affine plane 𝒜 of order n = pm — that is, only the case |K| = n − 1 of Hypothesis M(n, p) — then there is no projective plane of order pm.

*Proof.* p > m, so p ∥ n. Remove a line from a plane of order n. By Proposition 6.7 every 3-subnet of the affine plane is special, and any m + 2 of its n + 1 classes contradict Corollary 7.10. ∎

[`thresholds.md`](thresholds.md), §9.5, extends this to p > max(5m³/4, W(m)). In the form above, Theorem D weakens the hypothesis of Theorem B to the case |K| = n − 1, in a smaller range of p (Theorem B needs only p > 7^{m−1}, or 6^{m−1} for m ≤ 6). For m ≥ 7 the ranges coincide. For the orders 4p, the weaker hypothesis is enough for every odd p (Theorem C, [`theorem_u_4p.md`](theorem_u_4p.md), §8.5), which contains the case m = 4 of Theorem D.

## 7.7 Checks and confidence

| step | statement | method |
|---|---|---|
| §7.1 | (N1)–(N5) | by hand |
| Lemmas 7.1–7.3, Prop. 7.4 | moments, valuation, E ≥ (p − 1)p^{1−1/d}, k < 2.74m² | by hand; Lemmas 7.2, 7.3 checked by computer for small p |
| Prop. 7.5 | sum-of-lines shape | by hand; checked by computer for small p (where p > 8m⁴ fails) |
| Prop. 7.6 | k ≥ 2 impossible | by hand |
| Lemma 7.7, Thm. 7.8 | reduction to (*) | by hand |
| Thm. 7.9, Cor. 7.10, Theorem D | Theorem U for every m; net statement; Theorem D | by hand, from Lemma 6.1, Theorem 5.3, Lemma 2.3, Proposition 6.7 |

Independent checks ([`code/independent/`](../code/independent/)):

- [`valuation_check.py`](../code/independent/valuation_check.py): enumerates all h : F_p → Z_{≥0} with Σh = pm such that h mod p has degree ≤ k − 1 (equivalent to Lemma 7.1), ĥ(c) ≠ 0 for c ≠ 0, and |ĥ(c)|² invariant under G. It computes v_π(ĥ(1)) exactly in the basis 1, π, …, π^{p−2} of Z[ζ], and E. For p = 7, 11 (m = 2, 3, 4), p = 13 (m = 2, 4) and p = 17 (m = 2), all k | p − 1 with p^k ≤ 10⁵, there are no violations of Lemma 7.2 or Lemma 7.3. The valuation bound is attained (p = 7, k = 2: v_π = 5 = p − k), so Lemma 7.2 cannot be improved in general.

  | p | m | k | h found | min v_π(ĥ(1)) / bound p − k | min E / bound (p − 1)p^{1−1/d} |
  |---|---|---|---|---|---|
  | 7 | 4 | 1 / 2 / 3 | 329 / 623 / 56 | 6/6, 5/5, 6/4 | 42/30.4, 28/22.0, 42/15.9 |
  | 11 | 4 | 1 / 2 / 5 | 1364 / 1364 / 44 | 10/10, 10/9, 10/6 | 110/86.6, 110/68.1, 110/33.2 |
  | 13 | 4 | 1 / 2 / 3 / 4 | 2379 / 2379 / 156 / 221 | 12/12, 12/11, 12/10, 10/9 | 156/126, 156/102, 156/82, 104/66 |
  | 17 | 2 | 1 / 2 / 4 | 170 / 170 / 34 | 16/16, 16/15, 16/13 | 272/228, 272/191, 272/134 |

- [`linesum_check.py`](../code/independent/linesum_check.py): builds N from tuples (h_s)_{s∈H} (h_s mod p of degree ≤ k − 2, ĥ_s ≠ 0, |ĥ_s|² common to all s and G-invariant) and keeps those with N integer and 0 ≤ N ≤ m, up to translation. These small p do not satisfy p > 8m⁴, but in every case found the conclusion of Proposition 7.5 holds: h_s ≡ const (mod p), N = Σ F_s∘ℓ_s, Σ m_s = m.

  | (p, m, k) | N found | shape |
  |---|---|---|
  | (7, 4, 2) | 4 | 1 cross, 3 parallel pairs (agrees with the 196 = 4 × 49 candidates of §6.5) |
  | (7, 4, 3), (13, 4, 3), (11, 4, 5), (7, 3, 2) | 0 | — (k ∤ m) |
  | (11, 4, 2), (13, 4, 2) | 6, 7 | sums of lines, m_s = (2, 2) |
  | (13, 4, 4) | 169 | sums of lines, m_s = (1, 1, 1, 1) |
  | (7, 3, 3), (13, 3, 3) | 7, 13 | sums of lines, m_s = (1, 1, 1) |
  | (7, 2, 2), (13, 2, 2) | 1, 1 | cross |
  | (13, 6, 2), (13, 6, 3) | 63, 13 | sums of lines, m_s = (3, 3), (2, 2, 2) |

  For (13, 4, 4) the one-direction conditions of `valuation_check.py` still allow h that are non-constant mod p; none of them occurs in an admissible N.

**Confidence.** Theorem 7.8: **95%**. Theorem 7.9 (Theorem U for every m), Corollary 7.10 and Theorem D: **90%**, including what they use from Lemma 6.1, Proposition 3.2, Lemma B, Theorem G', Lemma 2.3 and Proposition 6.7. These are our own estimates after independent re-derivation and re-computation; not peer reviewed. Theorem D states its hypothesis explicitly, so the question about the wording of the 1991 conjecture (README) does not affect it beyond what is said there.

During the re-check no gap was found. Three small points were adjusted in this write-up: the bound k ≤ 3m² was sharpened to k < 2.74m² (Proposition 7.4); in the remark after Proposition 7.5, p > 2m suffices (the working notes had p > m²); and the letter R, which the working notes used for the rule (R), for the values r² and for the set A_1^{23}, is now used only for the rule.
