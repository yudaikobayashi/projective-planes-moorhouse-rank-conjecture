# 8. Theorem U for every order 4p, and Theorem C for every odd p

Theorem U ([`theorem_u.md`](theorem_u.md), Theorem 6.5) was proved for n = 12, 20, 28, and [`theorem_d.md`](theorem_d.md) (Theorem 7.9) proves it for m = 4 only when p > 2048. Here we prove it for **m = 4 and every prime p ≥ 11**. Together with Theorem 6.5 this gives Theorem U for every order 4p, and hence Theorem C for every odd prime p: only the case |K| = n − 1 of the hypothesis is needed to exclude a projective plane of order 4p (§8.5).

As in §7, the new part is the independent type (dim V = 4), and the argument assumes neither the support patterns of Proposition 6.2 nor flatness. The difference from §7 is how the pair distributions h_s are controlled. §7 uses the size of p (p > 8m⁴) to show that h_s is constant mod p. Here this follows for every p ≥ 11 from two arithmetic facts: the degree of h_s mod p is 0 or k/2 (Lemma 8.1, from the ramification of p), and degree k/2 contradicts the integrality of N (Proposition 8.2, by a discrete Fourier transform on H). The constant case then leaves three explicit shapes, which a count excludes (Proposition 8.3). Everything in this note is by hand; the programs in §8.7 only check intermediate statements for small p.

## 8.1 Setting

Notation and facts (N1)–(N5) as in [`theorem_d.md`](theorem_d.md), §7.1, with **m = 4** and **p ≥ 11** (so p ∤ m and p > 2m). A 4-net of order 4p whose four 3-subnets are special over F_p, of independent type. In the coordinate plane δ_l = 0 the subgroup H_l ⊂ F_p^* has order k_l, and H_l ≠ F_p^*.

**The case k_l = 1 for some l.** By symmetry l = 4. The proof of Theorem 7.8 uses Proposition 7.6 only to get k_4 = 1; the rest needs only p > 2m. (Proposition 7.5 with k = 1 is integrality alone: N = h_s∘ℓ_s / p.) So the net has the structure (*) of Proposition 3.2. For m = 4, (*) is impossible for every odd p: the proof of Theorem 5.4 ([`order_4p.md`](order_4p.md), §5.3) rules out (*) itself, by the scan for 11 ≤ p ≤ 19, Lemma B for 23 ≤ p ≤ 211 and Theorem G' for p ≥ 223.

**From now on k := k_4 ≥ 2.** Write H = H_4, d = (p − 1)/k ≥ 2, G = ⟨H, −1⟩, K the fixed field of G in Q(ζ), and 𝔓 the prime of K above p. As in §7.1, N is the distribution of (a_31, a_32), h_s (s ∈ aH) the distribution of a_31 + s a_32 (sum 4p), r² = |ĥ_s(1)|² (independent of s, in K, all conjugates positive), E = Σ_y (h_s(y) − 4)², and by (N5)

kE = pΣN² − 16p ≤ 16p(p − 1), so ΣN² ≤ 16p.

By (N3), Σ_{s∈aH} h_s(ℓ_s(x)) ≡ 4(k − 1) (mod p) for all x ∈ F_p², because N is an integer. For s ∈ aH let f_s : F_p → F_p be h_s mod p, written as a polynomial of degree ≤ p − 1. The first part of the proof of Proposition 7.5 (the (k − 1)-fold difference) uses only this congruence, not the size of p, so **deg f_s ≤ k − 2**.

## 8.2 The degree of h_s mod p

**Lemma 8.1.** The degree j of f_s is the same for all s ∈ aH, and j = 0 or j = k/2. If k is odd or k = 2, then j = 0.

*Proof.* Let π = ζ − 1 and x = ĥ_s(1) = Σ_y h_s(y)(1 + π)^y = Σ_i c_i π^i, c_i = Σ_y h_s(y) C(y, i). For i ≤ p − 1, i! is prime to p and c_i ≡ Σ_y f_s(y) C(y, i) (mod p). Since Σ_{y∈F_p} y^e is 0 for 0 ≤ e < p − 1 and −1 for e = p − 1, this is 0 for i < p − 1 − j, and for i_0 = p − 1 − j it is −lc(f_s)/i_0! ≢ 0, where lc is the leading coefficient.

If 1 ≤ j ≤ p − 2, the terms with p | c_i have valuation ≥ p − 1 > i_0 and the terms with i > i_0 have valuation > i_0, so v_π(x) = i_0 = p − 1 − j exactly. If j = 0, all c_i with i ≤ p − 2 are divisible by p (c_0 = 4p, and Σ_y C(y, i) = C(p, i + 1)), so v_π(x) ≥ p − 1. The ideal (π) is fixed by complex conjugation, so v_π(r²) = 2v_π(x). This is < 2(p − 1) when j ≥ 1 and ≥ 2(p − 1) when j = 0, and it determines j when j ≥ 1. Since r² does not depend on s, neither does j.

Now let j ≥ 1. r² lies in K, and 𝔓 is totally ramified in Q(ζ)/K with ramification index [Q(ζ) : K] = |G|, so |G| divides v_π(r²) = 2(p − 1 − j). Since |G| divides p − 1, |G| divides 2j. If k is odd, −1 ∉ H and |G| = 2k, so k | j, impossible for 1 ≤ j ≤ k − 2. If k is even, −1 ∈ H and |G| = k, so k | 2j with 2 ≤ 2j ≤ 2k − 4, hence j = k/2. For k = 2 this would need 1 ≤ j ≤ 0. ∎

## 8.3 Degree k/2 is impossible

**Proposition 8.2.** j ≠ k/2. Hence every h_s (s ∈ aH) is constant mod p.

*Proof.* Suppose k is even and every f_s has degree J := k/2 ≥ 2, with leading coefficient a_s ≠ 0. Put v = p − 1 − J.

(1) *The leading coefficients agree up to sign.* By the proof of Lemma 8.1, x_s := ĥ_s(1) ≡ −(a_s/v!) π^v (mod π^{v+1}), reading a_s/v! as an integer. Complex conjugation maps π to ζ^{−1} − 1 = −ζ^{−1}π ≡ −π (mod π²). So r² = x_s·conj(x_s) ≡ (−1)^v (a_s/v!)² π^{2v} (mod π^{2v+1}). Since r² does not depend on s and the residue field is F_p, a_s² is the same for all s: **a_s = ε_s a with ε_s = ±1**.

(2) *A linear system.* Σ_{s∈aH} f_s(x_1 + s x_2) is constant as a function on F_p² (§8.1). Each variable occurs with degree ≤ J < p, so this holds for the polynomials themselves. Its homogeneous part of degree J is Σ_s a_s (x_1 + s x_2)^J = 0. The coefficient of x_1^{J−i} x_2^i is C(J, i) Σ_s a_s s^i, and C(J, i) ≢ 0 (mod p). Writing s = a_0 h (h ∈ H):

Σ_{h∈H} ε_h h^i = 0 in F_p for i = 0, 1, …, J.

(3) *DFT on H.* H is cyclic of order k, generated by ω ∈ F_p^*. For i ∈ Z/k put ε̂(i) = Σ_{t∈Z/k} ε_{ω^t} ω^{ti} ∈ F_p. By (2), ε̂(i) = 0 for i = 0, …, J. For i ∈ {J + 1, …, k − 1}, −i mod k lies in {1, …, J − 1}, so ε̂(−i) = 0. Hence every term of Σ_{i∈Z/k} ε̂(i) ε̂(−i) vanishes. But this sum equals k Σ_t ε_{ω^t}² = k² (expand and use Σ_i ω^{i(t−u)} = k·[t = u]). So p | k², contradicting k < p. ∎

The argument needs J ≥ k/2: with J = k/2 − 1 the system of (2) has ±1 solutions (see `eps_check.py` in §8.7). This is why Lemma 8.1 and Proposition 8.2 are used together.

## 8.4 The constant case: three shapes, and a count

By Proposition 8.2, h_s = μ_s + pF_s with F_s ≥ 0 integer valued, min F_s = 0, μ_s = min h_s and m_s := Σ F_s = 4 − μ_s ∈ {1, 2, 3, 4} (m_s ≥ 1 because h_s is not uniform). Then E = p²ΣF_s² − p m_s², and by (N3)

N(x) = (4 − Σ_s m_s)/p + Σ_s F_s(ℓ_s(x)).

Since ĥ_s(c) = pF̂_s(c) for c ≠ 0, (N4) says that the F_s, s ∈ aH, are homometric: |F̂_s(c)|² = σ_c(r²)/p².

**Proposition 8.3.** For p ≥ 11 and k ≥ 2 there is no such 4-net.

*Proof.* (1) *m_s is common.* E does not depend on s, so p | m_s² − m_{s'}². The nonzero differences of squares of 1, …, 4 are 3, 5, 7, 8, 12, 15, none divisible by p ≥ 11. Write m_s = ν.

(2) *kν = 4.* N is an integer, so p | 4 − kν. Since kν ≥ 2, 4 − kν ∈ {1, 2} is impossible, so kν = 4 + ep with an integer e ≥ 0. Suppose e ≥ 1. The lines {ℓ_s = u}, counted F_s(u) times, form a multiset of kν = ep + 4 lines, and N(x) = c_x − e, where c_x is the number of these lines through x. Then Σ_x c_x = p(ep + 4) and Σ_x c_x² = p(ep + 4) + 2I, where I counts the intersecting pairs of lines in the multiset (weighted by the size of the intersection). Two lines of different directions meet in one point, so I ≥ C(k, 2)ν² = kν(kν − ν)/2 ≥ (ep + 4)ep/2 (as ν ≤ 4). Hence

ΣN² = Σ_x (c_x − e)² = 2I − (2e − 1)p(ep + 4) + e²p² ≥ p(ep + 4)(1 − e) + e²p².

For e = 1 this is p², and ΣN² ≤ 16p gives p ≤ 16. For e ≥ 2 it is p(ep + 4 − 4e), which gives ep ≤ 12 + 4e, i.e. p ≤ 10. So e = 1, p ∈ {11, 13}, and kν = p + 4 with k | p − 1, k ≤ (p − 1)/2, ν ≤ 4. For p = 13, 17 = kν has no such solution. For p = 11, 15 = kν gives k = 5, ν = 3. Here k is odd, so G = ⟨H, −1⟩ = F_11^* (d' = 1) and r² is rational: |F̂_s(c)|² = γ is the same for all c ≠ 0 (this is the flat case, where flatness is justified by Lemma 6.4). Then the autocorrelation of F_s takes one value λ at all nonzero shifts, and ΣF_s² + 10λ = ν² = 9 with λ a non-negative integer. Since ΣF_s² ≥ 3, λ = 0 and ΣF_s² = 9, so F_s = 3δ. Then E = 9p² − 9p and kE = 4950 > 16p(p − 1) = 1760, contradicting (N5). (With the smallest possible ΣF_s² = 3 one would get kE = 1320 < 1760, so this step is needed.) Hence e = 0 and **kν = 4**.

(3) *The three shapes.* So (k, ν) = (2, 2) or (4, 1). A function F ≥ 0 with sum 2 is 2δ_u or δ_u + δ_{u+Δ} (Δ ≠ 0), and the two have different autocorrelations; with sum 1 it is δ_u. Since the F_s are homometric, all s ∈ aH have the same shape, and in the second case the same Δ up to sign. So N is one of:

- **X** (k = 2): F_s = 2δ_{u_s}; N is twice a cross of two lines (the "cross" of §6.5);
- **Π** (k = 2): F_s = δ_{u_s} + δ_{u_s+Δ_s}, Δ_s = ±Δ; N is two pairs of parallel lines (the "parallel pair" of §6.5);
- **IV** (k = 4, so p ≡ 1 mod 4 and p ≥ 13): F_s = δ_{u_s}; N is four lines, one in each direction s ∈ aH.

The pairs (a_21, a_23) of class 2 and (a_12, a_13) of class 1 have the same shape, by the same argument with the roles of the classes exchanged.

(4) *The components of a word of T.* Let w = t_1 + s t_2 + t t_3 with s ∈ aH, t ∈ bH, so w ∈ T, and let ψ_1, …, ψ_4 be its components: ψ_3 = a_31 + s a_32 (distribution h_s), ψ_2 = a_21 + t a_23, ψ_1 = s(a_12 + ρ a_13) with ρ = t/s, and ψ_4 = a_41 + s a_42 + t a_43. By (R) for the words cw, all four distributions have the same |ĥ(c)|² = R(c) := σ_c(r²) for c ≠ 0. For ψ_1, ψ_2, ψ_3 this says that the atoms of the three F's have the same shape, and in shape Π the same spacing ±Δ. For ψ_4: p² divides R(c) = p²|F̂_s(c)|² in Z[ζ], so by Lemma 7.7 its distribution is h_4 = μ' + pg' with m' := Σg' ∈ {1, …, 4} (m' = 0 would make ĥ_4 = 0 on c ≠ 0). Parseval gives p | m'² − ν², and the possible values 3, 5, 12 (ν = 2) and 3, 8, 15 (ν = 1) are not divisible by p ≥ 11, or by p ≥ 13 in shape IV. So m' = ν, Σg'² = ΣF_s², and g' has the same shape as F_s:

- X: h_4 = 2 + 2pδ_x (maximum 2 + 2p);
- Π: h_4 = 2 + p(δ_x + δ_{x+Δ}) (the value p + 2 at two points, 2 elsewhere);
- IV: h_4 = 3 + pδ_x (maximum p + 3).

(5) *Each line of class 4 lies on planes with many normals.* This is step (2) of the proof of Proposition 7.6, with exact numbers in place of m². Let (A, B, C) := (a_41, a_42, a_43)(x_4) for a line x_4 of class 4. Fix s ∈ aH and a line (s, u) of class 3 (a_31 + s a_32 = u, F_s(u) > 0). As in §7.4, a line x_3 of class 3 on (s, u), with X := a_32(x_3), meets x_4 in a point P, and the lines x_2, x_1 of classes 2, 1 through P lie on lines (t, v), (ρ, w) of their shapes, with

(t/ρ − s)·X = −[A + (t/ρ)B + tC + u + v + (t/ρ)w].

A pair of lines ((t, v), (ρ, w)) with t ≠ sρ fixes X. Class 1 and class 2 have 2 lines each in shape X (one per direction) and 4 lines each in shapes Π and IV; for a line (ρ, w) of class 1, the lines of class 2 with t = sρ are those of one direction (1, 2, 1 lines). So the number of pairs with t ≠ sρ is 2·1 = 2 (X), 4·2 = 8 (Π), 4·3 = 12 (IV). The p points of the line (s, u) are indexed by X, and all of them are occupied (N ≥ F_s(u) ≥ 1 there). Since p ≥ 11 > 8 (and p ≥ 13 > 12 in shape IV), some x_3 has X outside the excluded values, and then every pair of lines through x_2, x_1 has t = sρ, so

A + sB + tC = −(u + v + sw) with t = sρ.

The same holds with a fixed t ∈ bH (start from a line of class 2 and solve for a_23) and with a fixed ratio ρ ∈ (b/a)H (start from class 1 and solve for a_13). Let G(x_4) be the set of normals (s, t) ∈ aH × bH for which (A, B, C)(x_4) satisfies such an equation. Then G(x_4) contains a pair with each s ∈ aH, a pair with each t ∈ bH and a pair with each ratio t/s ∈ (b/a)H.

*|G(x_4)| ≥ 3 for k = 2.* Two pairs that cover both values of s and both values of t are (s, t), (−s, −t) (|aH| = |bH| = 2, H = {±1}), and they have the same ratio.

*|G(x_4)| ≥ 5 for k = 4.* Four pairs that cover all s, all t and all ratios would be a bijection σ : aH → bH with s ↦ σ(s)/s also a bijection onto (b/a)H. Multiplying all ratios gives (b/a)⁴ on one side, and (b/a)⁴ Π_{h∈H} h = −(b/a)⁴ on the other (the product of the elements of a cyclic group of even order is its element of order 2). Contradiction.

(6) *The count.* For a normal (s, t), the x_4 that satisfy an equation of (5) with this normal are those with ψ_4(x_4) in the set of constants −(u + v + sw), where ψ_4 is the class-4 component of the word t_1 + s t_2 + t t_3. Their number is the sum of h_4 over these constants. Summing over the 4p lines x_4 and over normals:

(min |G|)·4p ≤ Σ_{x_4} |G(x_4)| ≤ Σ_{(s,t)} Σ_{constants} h_4.

- X: one line per direction in each class, so one constant per normal, and 4 normals: 3·4p ≤ 4(2p + 2), i.e. p ≤ 2.
- Π: u, v and s·w each run over two values with spacing ±Δ (by (4)), so the constants are four consecutive terms of an arithmetic progression with step Δ. h_4 is p + 2 at two points and 2 elsewhere, so the inner sum is at most 2(p + 2) + 2·2. With 4 normals: 3·4p ≤ 8p + 32, i.e. p ≤ 8. (This bound does not need to know which two of the four constants carry the large values.)
- IV: one constant per normal, 16 normals: 5·4p ≤ 16(p + 3), i.e. p ≤ 12.

Each contradicts p ≥ 11 (p ≥ 13 for IV). ∎

The shape Π is the "parallel pair" that §6.5 needed an LP for at p = 7; there the count gives only p ≤ 8, which does not exclude 7. Without the common spacing ±Δ the constants could take 8 values and the count would give 12p ≤ 8p + 64, i.e. p ≤ 16, which would leave p = 11, 13; so step (4) is used.

**Remark (one coordinate plane, three special 3-subnets).** For the independent type, §8.1–§8.4 stay in the coordinate plane δ_4 = 0. They use t_1, t_2, t_3, their independence modulo constants, and that the three 3-subnets containing class 4 are special; neither t_4 nor the special property of {1, 2, 3} is used. (In step (3), "the roles of the classes exchanged" permutes the classes 1, 2, 3 within this plane. "By symmetry l = 4" in §8.1 only names the plane.) So for p ≥ 11 the proof gives more: three special 3-subnets with a common class have dependent relations. This is Theorem 12.7 ([`theorem_v.md`](theorem_v.md), §12.5, with a table of what each step uses), proved there for every odd p.

## 8.5 Theorem U for every order 4p, and Theorem C

**Theorem 8.4 (Theorem U for all orders 4p).** Let p be an odd prime. A 4-net of order 4p whose four 3-subnets are special over F_p is of coherent type. No assumption on dim N is needed.

*Proof.* For p = 3, 5, 7 this is Theorem 6.5. Let p ≥ 11. By §6.1, dim V ∈ {2, 3, 4}. If dim V = 3, the proof of Lemma 6.1 gives (*), which is impossible for m = 4 (§8.1). If dim V = 4: if some k_l = 1, §8.1 gives (*) again; otherwise k_4 ≥ 2, and Lemma 8.1 with Propositions 8.2 and 8.3 gives a contradiction. So dim V = 2. ∎

**Corollary 8.5 (a statement about nets, unconditional).** Let p ≥ 5 be a prime. There is no net of order 4p with classes 1, 2 and four further classes in which all 16 of the 3-subnets that contain class 1 or class 2 are special over F_p. (For p = 3: three further classes, 9 subnets; this is Corollary 6.6.)

*Proof.* As Corollary 6.6, with Theorem 8.4 in place of Theorem 6.5: the further classes are pairwise coherent with respect to 1, 2, and Lemma 2.3 allows at most min(p, 4) − 1 = 3 of them. ∎

**Theorem C.** Let p be an odd prime and n = 4p. If M_{n−1}(𝒜) holds for every affine plane 𝒜 of order n — that is, only the case |K| = n − 1 of Hypothesis M(n, p) — then there is no projective plane of order n.

*Proof.* p ∥ 4p. Remove a line from a plane of order n. By Proposition 6.7 every 3-subnet of the affine plane is special, and any 6 of its n + 1 classes (5 for p = 3) contradict Corollary 8.5. ∎

For m = 4 this supersedes Theorem D (p > 2048) and contains the earlier Theorem C of §6.6 (n = 12, 20, 28).

## 8.6 A control: what one direction alone allows

The working notes first tried to exclude degree k/2 using one direction s only. These conditions are necessary, but they do not suffice, and the proof above does not use them; we record them because two programs agree on them, and because they show why the top-degree identity of Proposition 8.2 (which uses all k directions together) is needed.

For k even and f_s of degree k/2: the autocorrelation A(u) = Σ_y h_s(y)h_s(y + u) is constant on the cosets of H and divisible by p, A = pα, with α ≡ c_0 + c_1u^k (mod p), c_1 ≠ 0. Putting β_j = α(0) − α(g^j H) ≥ 0 (g a generator of F_p^*), one gets β_j ≡ bθ^j (mod p) (θ = g^k, b ≠ 0), E = pki and Σ_j β_j = ip for an integer i ≥ 1, and r² = −p Σ_j β_j η_j with the Gauss periods η_j. Together with k² ≤ 16(p − 1), "f_s takes each value at most k/2 times", all conjugates of r² positive, and the Bessel bound R(c) ≤ 16p²/3 (Lemma 5.2 applied to a word of T), a sieve over 11 ≤ p ≤ 2048 leaves 32 pairs (p, k) after the first two conditions (all with d ∈ {2, 3, 4}, p ≤ 257) and **17 pairs** after the rest, all with p ≤ 73: (13, 4), (13, 6), (17, 4), (17, 8), (19, 6), (29, 14), (31, 10), (37, 12), (37, 18), (41, 10), (41, 20), (43, 14), (53, 26), (61, 20), (61, 30), (67, 22), (73, 24). One direction alone does not exclude these: for (13, 6) there are 312 functions h of degree 3 satisfying all one-direction conditions, and only the identity of Proposition 8.2 over the six directions excludes them.

The working notes also removed the survivors with M := N_{K/Q}(r²)/p^{2d−1} = 1 by a further lemma (σ_h(x)/x is a root of unity up to sign, which forces h_s(y) ≡ 4 + c_1 y^{k/2} with values 4 + e_j, |e_j| ≤ 4). Two corrections from the re-check, for the record (neither affects the theorems): the symmetry h_s(−y) = 8 − h_s(y) stated there holds only for k ≡ 2 (mod 4); and for (37, 12) the case M = 1 is not excluded by the inequality p ≤ 48 used there, since e_0² − e_0e_1 + e_1² = 37 has the solution (4, −3), but it is excluded because then e_2 ≡ e_1 − e_0 = −7 violates |e_2| ≤ 4.

## 8.7 Checks and confidence

| step | statement | method |
|---|---|---|
| §8.1 | the case k_l = 1 gives (*); (*) impossible for m = 4 | by hand, from Theorem 7.8 and Theorem 5.4 |
| Lemma 8.1 | degree of h_s mod p is 0 or k/2 (0 if k is odd or k = 2) | by hand; checked by computer for p = 11, 13, 17 |
| Prop. 8.2 | degree k/2 impossible | by hand; the ±1 system checked by computer for 11 ≤ p < 400, even 4 ≤ k ≤ 18, and on the actual h for (13, 6) |
| Prop. 8.3 | constant case: shapes X, Π, IV; count | by hand; shapes for k = 2 checked by an enumeration without flatness (p = 11, 13); minimal \|G\| and the three inequalities checked by computer |
| Thm. 8.4, Cor. 8.5, Theorem C | Theorem U, net statement and Theorem C for every 4p | by hand, from §6, §7, Theorem 5.4, Lemma 2.3, Proposition 6.7 |
| §8.6 | one-direction sieve (control, not used) | computer, two implementations |

Independent checks ([`code/independent/`](../code/independent/)), written without reading the author's programs:

- [`hlevel.py`](../code/independent/hlevel.py) `p k…`: all h ≥ 0 on F_p with Σh = 4p, h mod p of degree ≤ k − 2 and not constant, H-invariant autocorrelation, kE ≤ 16p(p − 1), ΣN² ≥ ΣN, and R(c) ≤ 16p²/3. For (11, 2), (11, 5), (13, 2), (13, 3), (13, 4), (17, 2), (17, 4) every h found has degree 0 (286, 11, 195, 130, 78, 153, 34 functions). For (13, 6): 65 of degree 0 and 312 of degree 3 = k/2, none of any other degree (Lemma 8.1). The 312 fall into 12 autocorrelation classes; in each class the squares of the leading coefficients are one value (step (1) of Proposition 8.2), and no choice of one h per direction satisfies the top-degree identity (step (2)). Log [`hlevel.log`](../code/independent/hlevel.log).
- [`eps_check.py`](../code/independent/eps_check.py): for every prime 11 ≤ p < 400 and even 4 ≤ k ≤ 18 with k | p − 1 (148 cases), no ε : H → {±1} satisfies Σ_h ε_h h^i = 0 for i = 0, …, k/2. Control: with i = 0, …, k/2 − 1 there are solutions in all 148 cases. Log [`eps_check.log`](../code/independent/eps_check.log).
- [`plane2d.py`](../code/independent/plane2d.py) `p k`: all N ≥ 0 on F_p² with sum 4p whose push-forwards along x_1 + s x_2 (s ∉ H) and along x_2 are uniform (the case a = 1 of (N1)), filtered by ĥ_s ≠ 0, R common to s ∈ H and H-invariant (CP-SAT; no flatness, no Lemma 7.7). For k = 2: p = 11 gives 1 cross and 5 parallel pairs, p = 13 gives 1 cross and 6 parallel pairs, up to translation; all h_s are constant mod p. Logs [`plane2d_11_2.log`](../code/independent/plane2d_11_2.log), [`plane2d_13_2.log`](../code/independent/plane2d_13_2.log).
- [`gmin.py`](../code/independent/gmin.py): the minimal size of G ⊂ aH × bH covering all s, all t and all ratios (primes p < 60, several a, b): 3 for k = 2, 5 for k = 4; and the primes for which the three inequalities of step (6) hold: X: p = 2; Π: p ≤ 8; IV: p ≤ 12. Log [`gmin.log`](../code/independent/gmin.log).
- [`sieve_b.py`](../code/independent/sieve_b.py): the sieve of §8.6 (32 pairs, then 17; the pairs (i, M) agree with the author's; M is an integer to within 10⁻³⁵ in every case, a consistency check of the formula for r²). Log [`sieve_b.log`](../code/independent/sieve_b.log).

The author's programs [`sieve7.py`](../code/author/sieve7.py), [`cand7.py`](../code/author/cand7.py) and [`cand7b.py`](../code/author/cand7b.py) compute the same sieve (§8.6); they are a control only.

**Confidence.** Lemma 8.1: 97%. Proposition 8.2: 96%. Proposition 8.3: 93%. Theorem 8.4 for p ≥ 11: **92%** (including §8.1, i.e. Theorem 7.8's argument and the scan, Lemma B and Theorem G' of Theorem 5.4). Theorem 8.4 for all odd p and Corollary 8.5, for arbitrary nets: **88%** (including p = 3, 5, 7 from §6, Proposition 3.2, Lemma 2.3 and Proposition 6.7). These are our own estimates after independent re-derivation and re-computation; not peer reviewed.

**Lean.** Theorem U for 4-nets inside a projective plane of order 4p, and Theorem C, are machine-checked (Lean 4, [`lean-orders-4p/`](../lean-orders-4p/README.md)) for every odd prime p. The Lean proof does not follow this section everywhere. Lemma 8.1 and Proposition 8.2 are replaced by a proof without valuations. For p ≥ 17 it works with the words of T, whose components have a common ν: ν = 3 is excluded by step (2) (kν ≡ 4 (mod p) and kν(p − ν) ≤ 16(p − 1), hence kν = 4); ν = 2 by a second-moment inequality instead of the counts for the shapes X and Π; ν = 1 by the count (5)(6) for shape IV, as written; and ν = 4, which is the structure (*) of §8.1, by the argument of [`order_4p.md`](order_4p.md), §5.5, instead of Theorem 5.4. For p = 11, 13 a table replaces steps (2)–(4). So Lemma 8.1, Proposition 8.2, the shapes X and Π, and the reduction in §8.1 as written here are hand proofs, not machine-checked, and no longer needed for Theorem C. The percentages above that refer to Theorem 8.4 and Corollary 8.5 are for arbitrary nets.

The re-check found no gap. It made four small points, all adopted above: (a) k = 2 gives j = 0 directly, since the integrality bound is j ≤ k − 2 (the working notes used j ≤ k − 1); (b) in the case (p, k, ν) = (11, 5, 3), the reason why F_s = 3δ (k odd, so d' = 1 and the distribution is flat, which forces λ = 0) was missing; (c) in the count for Π, the bound per normal follows from "h_4 has only two large values", without identifying which constants carry them; (d) the two corrections to the one-direction lemma recorded in §8.6.
