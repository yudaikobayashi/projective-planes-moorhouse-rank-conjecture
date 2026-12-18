# 9. Lower thresholds for Theorem D

[`theorem_d.md`](theorem_d.md) (§7) proves Theorem U, and hence Theorem D, for every m ≥ 2 and p > max(m⁵, 8m⁴, 7^{m−1}) (6^{m−1} for m ≤ 6). Both parts of that threshold come down here:

- **the independent type** (dim V = 4) reduces to (*) for **p > 5m³/4** (Theorem 9.4), in place of p > max(m⁵, 8m⁴). The new ingredients are that h_s is constant mod p for every m (Lemma 9.1, from §8), a sharper count for the sum-of-lines shape (Proposition 9.2, p > m²), and a count with exact multiplicities that excludes k ≥ 2 (Proposition 9.3);
- **(*) itself** is impossible for **p > W(m)** (Theorem 9.5), in place of p > 7^{m−1}. The pigeonhole argument of Theorem G' (a box) is replaced by a shortest vector of a lattice (a ball).

The result is Theorem D for p > max(5m³/4, W(m)) (§9.5), for example **p > 3845.9 for order 8p** and **p > 11602.4 for order 9p** (previously 7⁷ = 823543 and 7⁸ = 5764801). For m = 5 a scan closes the gap below W(5): (*) is impossible for every prime p ≥ 7 (Proposition 9.9).

Thresholds in this note are real numbers and the conditions are strict: "p > 174.5" means p ≥ 179.

Everything in §9.1–§9.3 is by hand. The values of W(m) (m ≤ 20; the independent program also for 21 ≤ m ≤ 30) and the scan for m = 5 are computed, each by two independent programs (§9.7).

## 9.1 Setting, and h_s constant mod p for every m

Setting and notation as in [`theorem_d.md`](theorem_d.md), §7.1: a 4-net of order n = pm, p an odd prime, p ∤ m, m ≥ 2, whose four 3-subnets are special over F_p, of independent type; the coordinate plane δ_4 = 0, H = H_4 of order k = k_4, the cosets aH, bH, the distribution N of (a_31, a_32) on F_p², the distributions h_s (s ∈ aH) of a_31 + s a_32, and facts (N1)–(N5).

**Lemma 9.1.** For every s ∈ aH, h_s is constant mod p.

*Proof.* For k = 1, (N3) reads N = h_s∘ℓ_s / p, so h_s ≡ 0. For k ≥ 2 this is Lemma 8.1 and Proposition 8.2 of [`theorem_u_4p.md`](theorem_u_4p.md), read with m in place of 4. Their proofs use only: deg(h_s mod p) ≤ k − 2 (from the integrality of N, §8.1, which does not use m = 4), Σ_y h_s(y) = pm ≡ 0 (mod p) (in place of c_0 = 4p), r² ∈ K with all conjugates positive, and k < p. None of these depends on m or on the size of p. ∎

## 9.2 The sum-of-lines shape for p > m²

**Proposition 9.2.** Let p > m². For s ∈ aH write h_s = μ_s + pF_s with 0 ≤ μ_s < p and F_s ≥ 0 integer valued, and m_s := Σ_u F_s(u). Then min F_s = 0, μ_s = m − m_s, and

m_s = M := m/k for every s ∈ aH (so k | m), N(x) = Σ_{s∈aH} F_s(ℓ_s(x)).

So the points (a_31, a_32)(x), x ∈ X_3, lie on at most m lines {ℓ_s = u} (at most M in each direction s ∈ aH, counted with multiplicity F_s(u)), and every point of each of these lines is occupied. The same holds for the pairs of class 2 and class 1, and in the other three coordinate planes (with their own k_l; for k_l = 1 it is one line of multiplicity m).

This replaces Proposition 7.5, which needed p > 8m⁴.

*Proof.* By Lemma 9.1, h_s = μ_s + pF_s as stated. Σ h_s = pm < p², so some value of h_s is below p; there F_s = 0, so min F_s = 0 and pm = pμ_s + p m_s, i.e. m_s = m − μ_s ∈ [0, m]. If m_s = 0, h_s would be uniform, contrary to s ∈ aH ((N4): ĥ_s(c) ≠ 0). So 1 ≤ m_s ≤ m. By (N3),

N(x) = (m − L)/p + c(x), with L := Σ_{s∈aH} m_s and c(x) := Σ_{s∈aH} F_s(ℓ_s(x)).

N and c are integers, so L = m + jp with j ∈ Z, and j ≥ 0 since L ≥ 1 > m − p. Each fibre of ℓ_s has p points, so Σ_x c(x) = pL. For s ≠ s' the map x ↦ (ℓ_s(x), ℓ_{s'}(x)) is a bijection of F_p², so

Σ_x c(x)² = p Σ_s Σ_u F_s(u)² + Σ_{s≠s'} m_s m_{s'} ≥ pL + L² − Σ_s m_s² ≥ pL + L² − mL,

using F² ≥ F and m_s ≤ m. Since N = c − j,

ΣN² = Σc² − 2jpL + j²p² ≥ (p − m)L + (L − jp)² = (p − m)(m + jp) + m².

On the other hand N ≤ m (N2) and ΣN = pm, so ΣN² ≤ pm². If j ≥ 1, then (p − m)(m + p) + m² ≤ pm², i.e. p² ≤ pm², contradicting p > m². So j = 0, L = m and N = c.

E = Σ_y (h_s(y) − m)² = Σ_y (pF_s(y) − m_s)² = p²ΣF_s² − p m_s² does not depend on s (N5), so p | (m_s − m_{s'})(m_s + m_{s'}). Both factors have absolute value less than 2m < p, and the second is positive, so m_s = m_{s'}. With Σ m_s = m this gives m_s = m/k.

The other classes and planes are the same argument with the roles of the classes exchanged. For k_l = 1 the same computation gives m − m_s ≡ 0 (mod p) with 1 ≤ m_s ≤ m, so m_s = m. ∎

## 9.3 Excluding k ≥ 2 for p > 5m³/4

**Proposition 9.3.** Let p > m² and k = k_4 ≥ 2, M = m/k. Then

- p ≤ mM(m − M) ≤ m³/4 if k is even;
- p ≤ m³ + mM(m − M) ≤ 11m³/9 if k is odd.

*Proof.* By Proposition 9.2 the sum-of-lines shape holds in all four coordinate planes. Write the lines for classes 3, 2, 1 as in the proof of Proposition 7.6: (s, u): a_31 + s a_32 = u (s ∈ aH, F_s(u) > 0), (t, v): a_21 + t a_23 = v (t ∈ bH), (ρ, w): a_12 + ρ a_13 = w (ρ ∈ (b/a)H). Each class has m lines counted with multiplicity, at most M in each direction. Let (A, B, C) := (a_41, a_42, a_43) : X_4 → F_p³.

(a) *The class-4 component of a word of T.* For (s, t) ∈ aH × bH let ν = (1, s, t). The word t_1 + s t_2 + t t_3 ∈ T has class-3 component a_31 + s a_32 (distribution h_s) and class-4 component ψ_ν := A + sB + tC; let h_ν be the distribution of ψ_ν. By (R) for the words c(t_1 + s t_2 + t t_3), |ĥ_ν(c)|² = |ĥ_s(c)|² = p²|F̂_s(c)|² for c ≠ 0. As in step (4) of the proof of Proposition 8.3, Lemma 7.7 gives h_ν = μ' + pF'_ν with m' := ΣF'_ν, and Parseval gives p | m'² − M². Here m' ≥ 1 (otherwise p | M² with 0 < M < p) and 0 < m' + M ≤ 2m < p, so m' = M:

h_ν = (m − M) + pF'_ν, ΣF'_ν = M.

(b) *Each line of class 4 lies on a plane of a small family, for each s, each t and each ratio.* This is step (2) of the proof of Proposition 7.6. Fix x_4 and s ∈ aH, and a line (s, u). For a line x_3 of class 3 with (a_31, a_32)(x_3) on (s, u), put X := a_32(x_3); the lines x_2, x_1 of classes 2, 1 through x_3 ∩ x_4 lie on lines (t, v), (ρ, w), and

(t/ρ − s)·X = −[A + (t/ρ)B + tC + u + v + (t/ρ)w].

For each line (ρ, w) of class 1, the lines of class 2 with t ≠ sρ lie in k − 1 directions, so there are at most m(k − 1)M = m² − mM < m² < p pairs with t ≠ sρ, each fixing X. All p points of (s, u) are occupied, so some x_3 avoids these values, and then t = sρ and

A + sB + tC = −(u + v + sw).

Starting instead from a line of class 2 (solving for a_23) or of class 1 (solving for a_13) gives the same kind of equation with a prescribed t ∈ bH or a prescribed ratio t/s ∈ (b/a)H. Let 𝔓 be the family of planes {ψ_ν = −(u + v + sw)} with ν = (1, s, t), t = sρ, and (s, u), (t, v), (ρ, w) lines of classes 3, 2, 1. For a given ν there are at most M³ such constants; call this set C_ν. Let G(x_4) ⊂ aH × bH be the set of ν such that x_4 lies on a plane of 𝔓 with normal ν (that is, ψ_ν(x_4) ∈ C_ν). Then G(x_4) contains a pair with each s ∈ aH, a pair with each t ∈ bH, and a pair with each ratio in (b/a)H.

(c) *A count over normals.* For each ν,

#{x_4 : ψ_ν(x_4) ∈ C_ν} = Σ_{κ∈C_ν} h_ν(κ) ≤ |C_ν|(m − M) + pΣ_κ F'_ν(κ) ≤ M³(m − M) + pM.

The x_4 lying on a plane of 𝔓 with F'_ν(κ) = 0 (a *light* plane) number at most k²M³(m − M) = m²M(m − M) in all.

(d) *k even.* If |G(x_4)| = k, then G(x_4) is the graph of a bijection σ : aH → bH such that s ↦ σ(s)/s is a bijection onto (b/a)H. Multiplying the ratios gives (b/a)^k on one side and (b/a)^k Π_{h∈H} h = −(b/a)^k on the other (the product of the elements of a cyclic group of even order is its element of order 2), as in step (5) of the proof of Proposition 8.3. So |G(x_4)| ≥ k + 1, and summing (c) over the k² normals,

(k + 1)pm ≤ Σ_{x_4} |G(x_4)| ≤ k²(M³(m − M) + pM) = kpm + m²M(m − M).

Hence p ≤ mM(m − M) ≤ m·m²/4.

(e) *k odd (k ≥ 3).* As in step (1) of the proof of Proposition 7.6, now with Proposition 9.2 in the planes δ_3 = 0 and δ_1 = 0: every value (A, B, C)(x_4) lies on one of at most m² lines Λ of F_p³, the intersections of a plane A + s'B = u' with a plane B + r'C = u'' (s', r' ≠ 0), with direction (s'r', −r', 1). A plane with normal (1, s, t) contains the direction of Λ iff t = r'(s − s'). If this held with t ∈ bH for every s ∈ aH, then r'(aH − s') = bH, and summing the elements gives −kr's' = 0, which is false (k ≥ 2, p ∤ k, r', s' ≠ 0). So for each Λ there is s_Λ ∈ aH such that every plane with normal (1, s_Λ, t), t ∈ bH, meets Λ in exactly one point.

Now count the lines x_4. Leave out those on a light plane of 𝔓 (at most m²M(m − M), by (c)). A remaining x_4 with value on Λ lies, by (b) with s = s_Λ, on a plane of 𝔓 with normal (1, s_Λ, t) and F'_ν(κ) ≥ 1. There are at most Σ_t ΣF'_ν = kM = m such planes, each meets Λ in one point, and each point of F_p³ is the value of at most m lines x_4 (A takes each value m times). So at most m² remaining x_4 have value on Λ, and at most m⁴ in all. Hence

pm ≤ m⁴ + m²M(m − M), i.e. p ≤ m³ + mM(m − M).

For k odd, M ≤ m/3, so M(m − M) ≤ 2m²/9 and p ≤ 11m³/9. ∎

The count (e) also works for k even, but (d) is better. For m = 4, the counts of step (6) of Proposition 8.3 are the special case of (c)–(d) with the actual numbers of planes in place of M³.

**Theorem 9.4 (the independent type reduces to (*)).** Let m ≥ 2 and let p be a prime with p > 5m³/4. A 4-net of order pm whose four 3-subnets are special over F_p and which is of independent type has the structure (*) of Proposition 3.2.

More precisely, it suffices that p > p_ind(m) := max(m², max_{k | m, k ≥ 2} b_k), with b_k = mM(m − M) for k even and b_k = m³ + mM(m − M) for k odd (M = m/k). If m is a power of 2, p_ind(m) = max(m², m³/4).

*Proof.* 5m³/4 ≥ m² (m ≥ 2), 5m³/4 > 11m³/9 > m³/4, so p > p_ind(m). In particular p > m², so p ∤ m and Proposition 9.2 applies. If some k_l ≥ 2, Proposition 9.3 (applied to that coordinate plane) contradicts p > p_ind(m), since k_l | m by Proposition 9.2. So k_l = 1 for every l. The proof of Theorem 7.8 uses Proposition 7.6 only to get k_4 = 1, and otherwise needs only p > 2m (§8.1). So (*) holds. ∎

| m | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 12 | 16 |
|---|---|---|---|---|---|---|---|---|---|---|
| p_ind(m) | 4 | 33 | 16 | 145 | 264 | 385 | 128 | 891 | 2112 | 1024 |
| 5m³/4 | 10 | 33.75 | 80 | 156.25 | 270 | 428.75 | 640 | 911.25 | 2160 | 5120 |
| §7 (max(m⁵, 8m⁴)) | 128 | 648 | 2048 | 5000 | 10368 | 19208 | 32768 | 59049 | 248832 | 1048576 |

For m = 4 the general count gives p ≥ 17; §8 already covers every p ≥ 11 there, by the exact shapes X, Π, IV.

## 9.4 (*) is impossible for p > W(m)

Let g = g_1 be a multiplicity function of (*): g : F_p → Z_{≥0}, Σ g = m, not concentrated at one point, p ∤ m. Its support is {y_0, …, y_r} with r ≥ 1. **Choose y_0 with the largest multiplicity**, and put g_j := g(y_j) for j = 0, …, r. Let

Q(x) := Σ_{j=1}^r g_j x_j² (x ∈ R^r), R_m² := m(1 − 1/√3)/(2π²) ≈ 0.021411·m.

Let γ_r be the Hermite constant: every lattice of rank r whose Gram matrix has determinant D has a nonzero vector of squared length ≤ γ_r D^{1/r}. Let ω_r = π^{r/2}/Γ(r/2 + 1) be the volume of the unit ball in R^r.

**Theorem 9.5.** Let 2 ≤ m ≤ 46 and let g be as above. If

(H) p > √(g_1⋯g_r)·(γ_r/R_m²)^{r/2}, or (Mk) p > 2^r √(g_1⋯g_r) / (ω_r R_m^r),

then |ĝ(ζ^t)|² > m²/3 for some t ≢ 0 (mod p), so (*) with this g_1 contradicts Lemma B (Lemma 5.2).

*Proof.* Let θ := ((y_j − y_0)/p)_{j=1..r} ∈ R^r and L := Z^r + Zθ. Since y_1 ≢ y_0, θ has order exactly p modulo Z^r, so [L : Z^r] = p and L has covolume 1/p. With respect to the positive definite form Q, the Gram determinant of L is g_1⋯g_r/p².

Suppose L has a vector x ≠ 0 with Q(x) < R_m². Write x = tθ + z with 0 ≤ t < p and z ∈ Z^r. If t = 0, then x ∈ Z^r ∖ {0} and Q(x) ≥ min_j g_j ≥ 1 > R_m², because m ≤ 46 < 2π²/(1 − 1/√3) ≈ 46.7. So t ≢ 0 (mod p), and x_j ≡ t(y_j − y_0)/p (mod 1). With cos 2πx ≥ 1 − 2π²x²,

|ĝ(ζ^t)| ≥ Re(ζ^{−ty_0} ĝ(ζ^t)) = g_0 + Σ_{j≥1} g_j cos(2πx_j) ≥ m − 2π²Q(x) > m − 2π²R_m² = m/√3.

(H): by the definition of γ_r, L has x ≠ 0 with Q(x) ≤ γ_r (g_1⋯g_r/p²)^{1/r}, and this is < R_m² exactly when (H) holds.
(Mk): the open ellipsoid {Q < R_m²} is convex and symmetric, with volume ω_r R_m^r / √(g_1⋯g_r). By Minkowski's convex body theorem it contains a nonzero point of L if its volume exceeds 2^r·(1/p), which is (Mk). ∎

The bound depends only on the multiplicity type, i.e. the partition λ of m given by the multiplicities (with at least two parts); the base point takes the largest part. Taking y_0 with a smaller multiplicity would only make the bound larger. Define

- W_H(m) := the maximum over λ of the right-hand side of (H), for 2 ≤ m ≤ 9 (then r ≤ 8);
- W_M(m) := the maximum over λ of the right-hand side of (Mk), for 2 ≤ m ≤ 46.

By Theorem 9.5, (*) is impossible for p > W_H(m) (m ≤ 9) and for p > W_M(m) (m ≤ 46). Minkowski's theorem gives γ_r ≤ 4/ω_r^{2/r}, so W_H(m) ≤ W_M(m).

**The constants.** W_M uses no constant beyond ω_r. W_H uses the exact values γ_r^r = 1, 4/3, 2, 4, 8, 64/3, 64, 256 for r = 1, …, 8. These are the classical values (Lagrange and Gauss for r = 2, 3; Korkine–Zolotareff for r = 4, 5; Blichfeldt for r = 6, 7, 8). We use them as they are commonly quoted; **we have not checked a primary source for them this time.** For m ≥ 10 one needs γ_r with r ≥ 9, which is not known exactly; Blichfeldt's upper bound γ_r ≤ (2/π)Γ(2 + r/2)^{2/r} gives smaller values than W_M, but **we have not checked this bound in a primary source either**, and we do not use it in any statement.

**Computed values** ([`thresholds.py`](../code/author/thresholds.py), m ≤ 20; [`wm.py`](../code/independent/wm.py), m ≤ 30). Both programs run over all partitions λ of m. For every m ≤ 30 the maximum, both in (H) and in (Mk), is attained by λ = (1, …, 1), i.e. g is a set and r = m − 1. (This is a computation for m ≤ 30, not a proof for all m; the definitions of W_H and W_M as maxima do not depend on it.)

| m | W_H(m) (Hermite, r ≤ 8) | W_M(m) (Minkowski only) | Theorem G' (§5.2) |
|---|---|---|---|
| 2 | 4.8 | 4.8 | 6 |
| 3 | 18.0 | 19.8 | 36 |
| 4 | 56.4 | 76.2 | 216 |
| 5 | 174.5 | 282.9 | 1296 |
| 6 | 478.1 | 1027.7 | 7776 |
| 7 | 1371.8 | 3678.2 | 117649 |
| 8 | **3845.9** | 13023.8 | 823543 |
| 9 | **11602.4** | 45738.1 | 5764801 |
| 12 | (2.75×10⁵ with Blichfeldt's bound, not checked) | 1.91×10⁶ | 1.98×10⁹ |
| 16 | (1.24×10⁷ with Blichfeldt's bound, not checked) | 2.65×10⁸ | 4.75×10¹² |

The Minkowski column is a conservative version that does not depend on the values of the Hermite constants. Put

**W(m) := W_H(m) for 2 ≤ m ≤ 9, W(m) := W_M(m) for 10 ≤ m ≤ 30, W(m) := 7^{m−1} for m ≥ 31** (Theorem G').

For m ≤ 30, W(m) is the computed value above; in every case (*) is impossible for p > W(m).

*Remarks.* (1) W_M(m) grows roughly like 3.3^m, so the threshold is still exponential in m, with a smaller base than 7. A better constant than 1/3 in Lemma B would help little. The exponential growth seems to come from Lemma B itself: for a random m-subset of F_p, |ĝ(ζ^t)|² is roughly exponentially distributed with mean m, so all of them stay below m²/3 with probability about exp(−(p/2)e^{−m/3}); for p up to a constant times e^{m/3} there are sets that pass Lemma B (a heuristic, not used).
(2) The true range is smaller than W(m): for m = 5 no multiset passes Lemma B for any prime 37 ≤ p ≤ 179 (§9.6), about 1/5 of W(5).

## 9.5 Theorem U and Theorem D in the new range

**Theorem 9.7 (Theorem U for every m, new range).** Let m ≥ 2 and let p be a prime with p > max(5m³/4, W(m)). A 4-net of order pm whose four 3-subnets are special over F_p is of coherent type. No assumption on dim N is needed. (5m³/4 may be replaced by p_ind(m) of Theorem 9.4.)

*Proof.* p > m, so p ∤ m. By §6.1, dim V ∈ {2, 3, 4}. If dim V = 3, Lemma 6.1 gives (*); if dim V = 4, Theorem 9.4 gives (*). In both cases p > W(m) and Theorem 9.5 (Theorem 5.3 for m ≥ 31) exclude (*). So dim V = 2. ∎

**Corollary 9.8 (a statement about nets, unconditional).** For m ≥ 2 and p > max(5m³/4, W(m)) prime, there is no net of order pm with classes 1, 2 and m further classes in which all 3-subnets containing class 1 or class 2 are special over F_p.

*Proof.* As Corollary 7.10, with Theorem 9.7 in place of Theorem 7.9. ∎

**Theorem D.** Let m ≥ 2 and let p be a prime with **p > max(5m³/4, W(m))**. If, for every affine plane of order n = pm, every set K of n − 1 parallel classes and every i ∈ K, rank_p(K) − rank_p(K ∖ {i}) ≥ 2 (only the case |K| = n − 1 of Hypothesis M(n, p)), then there is no projective plane of order pm.

*Proof.* As in §7.6, with Corollary 9.8 in place of Corollary 7.10. ∎

| m | Theorem D: p > | smallest prime | previous (§7) |
|---|---|---|---|
| 2 | 10 | 11 | 128 |
| 3 | 33.75 | 37 | 648 |
| 4 | 80 (Theorem C covers every odd p) | 83 | 2048 |
| 5 | 174.5 | 179 | 5000 |
| 6 | 478.1 | 479 | 10368 |
| 7 | 1371.8 | 1373 | 117649 |
| **8** | **3845.9** | **3847** | 823543 |
| **9** | **11602.4** | **11617** | 5764801 |
| 12 | 1.91×10⁶ (Minkowski) | | 1.98×10⁹ |
| 16 | 2.65×10⁸ (Minkowski) | | 4.75×10¹² |

For m ≥ 5, W(m) > 5m³/4, so the threshold is W(m). For m = 12 and 16, the unchecked Blichfeldt bound would give 2.75×10⁵ and 1.24×10⁷. The orders 8p and 9p are outside Moorhouse's own consequence (m not squarefree, m ≢ 2 mod 4).

*Remark (Theorem B).* Theorem 9.5 also replaces Theorem 5.3 in the proof of Theorem B: Lemma X holds for (p, m) whenever p > W(m), so Theorem B holds for every prime p > W(m). For m ≥ 5 this range is the same as that of Theorem D, whose hypothesis is weaker.

## 9.6 m = 5: (*) for every p ≥ 7

**Proposition 9.9.** For m = 5 and every prime p ≥ 7, (*) is impossible.

*Proof.* For p > W(5) = 174.5 this is Theorem 9.5. For 7 ≤ p ≤ 173 we scan as in §5.3 ([`order_4p.md`](order_4p.md)), with m = 5: g_1 up to AGL(1, p), Lemma B, homometry (Lemma 5.1), the three convolution identities, and the LP "q ≥ 0 with the six marginals". Each is a necessary condition for (*).

| p | AGL orbits passing Lemma B | quadruples tested | solvable | certificates |
|---|---|---|---|---|
| 7 | 4 | 490 | 0 | all exact |
| 11 | 6 | 1936 | 0 | all exact |
| 13 | 7 | 3211 | 0 | all exact |
| 17 | 7 | 6069 | 0 | all exact |
| 19 | 6 | 6498 | 0 | all exact |
| 23 | 4 | 6348 | 0 | all exact |
| 29 | 1 | 2523 | 0 | all exact |
| 31 | 1 | 2883 | 0 | all exact |
| 37 ≤ p ≤ 179 | 0 | — | — | Lemma B alone |

In all, 29,958 quadruples for p ≤ 31, each with a rational Farkas certificate checked in exact arithmetic. ∎

So for m = 5 Lemma X holds for every prime p ≥ 7, and Theorem B holds for every such p. These orders 5p are squarefree, so Moorhouse's own consequence already covers them; the point is that here the computed range and the range of Theorem 9.5 meet. For Theorem D with m = 5 the threshold then comes only from the independent type: by Theorem 9.4 with p_ind(5) = 145, Theorem D holds for m = 5 and every prime p > 145 (p ≥ 149).

What is left for m = 8 is 11 ≤ p ≤ 3845 (and p = 3, 5, 7), and similarly for m = 9. A scan as above has about p⁶/8! orbits for m = 8 and does not reach far; Lemma B is not inherited by subsets, so it does not prune a search. Closing this gap would need a necessary condition stronger than Lemma B that can be tested on partial configurations.

## 9.7 Checks and confidence

| step | statement | method |
|---|---|---|
| Lemma 9.1 | h_s constant mod p, every m | by hand (Lemma 8.1, Prop. 8.2 read for general m) |
| Prop. 9.2 | sum-of-lines shape for p > m², m_s = m/k | by hand |
| Prop. 9.3, Thm. 9.4 | k ≥ 2 excluded: p ≤ m³/4 (k even), p ≤ 11m³/9 (k odd); the independent type gives (*) for p > 5m³/4 | by hand; p_ind(m) recomputed by hand |
| Thm. 9.5 | (*) impossible for p > W(m) | by hand; Hermite constants classical (primary source not checked) |
| W(m) | values, and "the maximum is attained by sets" | computer, over all partitions: two independent programs for m ≤ 20, the independent one for 21 ≤ m ≤ 30 |
| Prop. 9.9 | m = 5, 7 ≤ p ≤ 179 | computer, two independent programs; exact Farkas certificates |
| Thm. 9.7, Cor. 9.8, Theorem D | | by hand, from Lemma 6.1, Theorem 7.8, Lemma 2.3, Proposition 6.7 |

Programs:

- Author: [`thresholds.py`](../code/author/thresholds.py) → `thresholds.txt` (W_H, W_M over all partitions, m ≤ 20; the column `indep` is p_ind(m)). [`mscan.py`](../code/author/mscan.py) `5 7 179` → `mscan_5.txt` (the scan of §5.3 for m = 5).
- Independent, written without reading the author's programs: [`wm.py`](../code/independent/wm.py) → `wm.log` (W_H, W_M over all partitions for m ≤ 30, with the base point at the largest and also at the smallest multiplicity; the maximum is the set in every case). [`scan5.py`](../code/independent/scan5.py) `7 31` → `scan5_7_31.log` (Lemma B, homometric classes without normalisation of g_2..g_4, convolution identities, LP; every infeasible LP has an exact rational Farkas certificate from [`cert.py`](../code/independent/cert.py); 0 unverified). [`stage1only.py`](../code/independent/stage1only.py) `37 179` → `stage1_37_179.log` (no multiset passes Lemma B). The AGL orbit counts after Lemma B agree with the author's (4, 6, 7, 7, 6, 4, 1, 1, then 0).

**Confidence.** Proposition 9.2 and Proposition 9.3 (a)–(d): 95%; (e): 94%; Theorem 9.4: **94%**. Theorem 9.5 with the values of W(m) for m ≤ 9: **95%**. Proposition 9.9: **97%**. Theorem 9.7, Corollary 9.8 and Theorem D in the new range: **90%**, including what they use from Lemma 6.1, Proposition 3.2, Lemma B, Theorem 7.8, Lemma 7.7, Lemma 8.1, Proposition 8.2, Lemma 2.3 and Proposition 6.7, and the question about the wording of the 1991 conjecture (README). These are our own estimates after independent re-derivation and re-computation; not peer reviewed.

The re-check found no gap. It made three small points, all adopted above: (a) the base point y_0 of Theorem 9.5 is taken with the largest multiplicity (with the worst choice the maximum over types is the same); (b) "the worst type is a set" was only computed (m ≤ 20 by the author, m ≤ 30 by the re-check), so W_H and W_M are defined as maxima over all types and the statements use only m ≤ 30 for the computed values; (c) a threshold such as 174.5 means p > 174.5.
