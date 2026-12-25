# 6. Theorem U: for n = 12, 20, 28 four special 3-subnets force coherent type, without dim N = 6

Lemma X (Theorem 3.7, [`lemma_x.md`](lemma_x.md)) assumes two things about a 4-net: its four 3-subnets are special, and dim N = 6. In the plane both came from (E), i.e. from Hypothesis M. Here we remove the assumption dim N = 6 for n = 12, 20, 28 (§6.1–§6.5). As a consequence, for these three orders the hypothesis is needed only in one case, |K| = n − 1, and inside a plane that case says exactly that every 3-subnet is special (§6.6, Theorem C).

This note treats p = 3, 5, 7. Theorem U for all other orders 4p (p ≥ 11) is proved in [`theorem_u_4p.md`](theorem_u_4p.md) (§8, Theorem 8.4) by a different argument that uses neither the support patterns nor flatness, and Theorem C is extended there to every odd p. [`theorem_d.md`](theorem_d.md) proves Theorem U for every m ≥ 2 and p > max(m⁵, 8m⁴, 7^{m−1}) (6^{m−1} for m ≤ 6). An earlier argument for p ≥ 11 in the working notes assumed flatness; it is replaced by §8.

Setting throughout: a 4-net with classes 1, 2, 3, 4 of order n = pm, p an odd prime, p ∤ m, m ≥ 2, whose four 3-subnets are special over F_p. No assumption on dim N. Notation as in [`nets.md`](nets.md) and [`lemma_x.md`](lemma_x.md). For (n, p): (12, 3), (20, 5), (28, 7), so m = 4.

## 6.1 Three types without the assumption dim N = 6

Let t_i be the nonconstant relation of the 3-subnet without class i, extended by 0 on X_i, and let V be the span of t_1, …, t_4 modulo constant relations. Proposition 2.5(a) holds with the same proof: the t_i are pairwise independent in V. So dim V ∈ {2, 3, 4}.

- dim V = 2: **coherent type**. Proposition 2.5(b) holds with the same proof (it only uses that t_3, t_4 span V).
- dim V = 3: **type I or II_v**. Proposition 2.5(c), (d) hold with the same proof; (d) uses only that the 3-subnet without i is special.
- dim V = 4: **independent type**. Then dim N ≥ 3 + 4 = 7, so this type was excluded by dim N = 6 in Lemma X.

**Lemma 6.1.** Proposition 3.2 and Theorem 3.7 hold with "dim N = 6" replaced by "dim V = 3". So for n = 12, 20, 28, types I and II_v do not occur.

*Proof.* In §3.2 replace N/const by V. The kernel of the restriction π_i : V → F^{X_i}/const consists of the elements of V with constant X_i-component, i.e. of relations of the 3-subnet without i; since that 3-subnet is special, the kernel is ⟨t_i⟩. So P_i = π_i(V) still has dimension 2, and (F1)–(F4) and (R) hold for the elements of V with the same proofs. The rest of §3.2 is unchanged. §3.3–§3.6 use only the structure (*). ∎

It remains to exclude the independent type.

## 6.2 The independent type: Fourier data

Assume dim V = 4. Normalise each t_j so that its sum over the lines through every point is exactly 0. For i ≠ j let a_{ij} : X_i → F_p be the X_i-component of t_j; it is balanced (Lemma 2.1). For δ ∈ F_p⁴ put w_δ = Σ_j δ_j t_j. Its X_i-component is δ^{(i)}·D_i, where δ^{(i)} ∈ F_p³ is δ with the i-th coordinate removed and D_i = (a_{ij})_{j≠i} : X_i → F_p³. For δ ≠ 0, w_δ is not a constant relation.

Let N_i be the multiplicity function of D_i on F_p³ (sum n), and for u ∈ F_p³ (the *coefficient space* of class i)

Φ_i(u) = |N̂_i(u)|² = |S(u·D_i)|², N̂_i(u) = Σ_z N_i(z) ζ^{u·z}.

**Facts.**
- (F1) Φ_i(u) = 0 if u has exactly one nonzero coordinate (a_{ij} is balanced).
- (F2) For every 2-dimensional subspace U ⊂ F_p³, Φ_i is nonzero somewhere on U ∖ 0. Otherwise the push-forward of N_i to F_p³/U^⊥ ≅ F_p² would be uniform, so p² | n.
- (F3) Φ_i(cu) = σ_c(Φ_i(u)) for c ∈ F_p^*, where σ_c is the Galois automorphism ζ ↦ ζ^c. In particular the support of Φ_i is a union of directions; let S_i ⊂ P²(F_p) be its projectivisation.
- (R) (Lemma 3.1) For every δ ≠ 0, the number of i with Φ_i(δ^{(i)}) ≠ 0 is 0, 1 or 4, counting i with δ^{(i)} = 0 (then Φ_i = n²). If it is 4, the four values are equal and S(ψ_1)S(ψ_2)S(ψ_3)S(ψ_4) > 0 for the components ψ_i of w_δ.

So S_i contains none of the three coordinate points (F1) and meets every line of P²(F_p) (F2). Rescaling t_j ↦ λ_j t_j (the *torus* (F_p^*)⁴) moves the S_i by coordinatewise scaling. Let T ⊂ P³(F_p) be the set of δ for which all four Φ_i(δ^{(i)}) are nonzero.

## 6.3 The support patterns (computer)

**Proposition 6.2** (computer). Up to the torus, the quadruples (S_1, …, S_4) satisfying (F1), (F2), (R) are:

| p | patterns | of which |
|---|---|---|
| 3 | 1 | all S_i are lines of P² (4 points) |
| 5 | 3 | all S_i are lines (6 points) |
| 7 | 8 | 5 with all S_i lines (8 points); 2 with \|S_i\| = 14; 1 with \|S_i\| = 18 |

We call a pattern **linear** if all S_i are lines. In the two patterns with |S_i| = 14 the intersection of T with each coordinate plane {δ_l = 0} has 4 points, and in the pattern with |S_i| = 18 it has 9 points (k² points with k = 2 and k = 3 in the notation of §6.5).

| program | method | result |
|---|---|---|
| author [`supp4.py`](../code/author/supp4.py), checked by [`supp4_an.py`](../code/author/supp4_an.py) | CP-SAT, all solutions with the torus fixed by three normalisations; (R) imposed at every point of P³(F_p); each solution re-checked by a plain loop | 1, 3, 8 solutions; sizes as in the table |
| independent [`supp_enum.py`](../code/independent/supp_enum.py) | CP-SAT, all solutions without normalisation, then orbits under the torus | 8, 192, 1142 solutions; 1, 3, 8 torus orbits; sizes and \|T ∩ {δ_l = 0}\| as in the table |

## 6.4 Linear patterns give (*) in every direction

**Proposition 6.3.** Suppose the pattern is linear: S_i = P(L_i) with L_i ⊂ F_p³ a 2-dimensional subspace. Then:

(a) T is a projective line: there is a 2-dimensional Λ ⊂ F_p⁴ with Λ ∖ 0 ⊂ T, and δ ↦ δ^{(i)} maps Λ isomorphically onto L_i for each i.

(b) Let d_i = L_i^⊥ ⊂ F_p³ (a 1-dimensional subspace). There is G_i : F_p³/d_i ≅ F_p² → Z_{≥0} with Σ G_i = m such that for every δ ∈ Λ ∖ 0 the components ψ_i = δ^{(i)}·D_i of w_δ satisfy #{x ∈ X_i : ψ_i(x) = c} = p g_i^δ(c), where g_i^δ is the push-forward of G_i along the linear form δ^{(i)} (well defined on F_p³/d_i). Each ψ_i is non-constant and Σ_i ψ_i(L_i P) = 0 at every point.

(c) Hence for every δ ∈ Λ ∖ 0 the quadruple (g_1^δ, …, g_4^δ) must pass the LP of §3.3. As δ runs over Λ ∖ 0, δ^{(i)} runs over all nonzero linear forms on F_p³/d_i, i.e. over all p + 1 directions of F_p².

*Proof.* (a) Put Π_i = {δ : δ^{(i)} ∈ L_i}, a hyperplane of F_p⁴. It contains e_i and no e_j with j ≠ i, by (F1). If δ ∈ Π_i ∩ Π_j, δ ≠ 0, then two classes count in (R), so all four do and δ ∈ Π_1 ∩ … ∩ Π_4. Hence Λ := Π_1 ∩ Π_2 (2-dimensional, as e_1 ∈ Π_1 ∖ Π_2) lies in every Π_i, and Λ ∖ 0 ⊂ T. Since e_i ∉ Λ, the map δ ↦ δ^{(i)} (kernel ⟨e_i⟩) is injective on Λ, with image in L_i, so it is onto L_i.
(b) N̂_i is supported on L_i = d_i^⊥, so N_i is invariant under translation by d_i and N_i = G_i ∘ quotient with Σ G_i = n/p = m. For δ^{(i)} ∈ L_i the fibres of ψ_i are unions of d_i-cosets, which gives the formula. If some ψ_i were constant, Φ_i = n², and by (R) all four |S(ψ_j)| = n, so all components are constant and w_δ is a constant relation, contradicting dim V = 4. The sum is 0 because each t_j sums to 0.
(c) The pair (ψ_i, ψ_j) is equidistributed as in §3.3 because points correspond to X_i × X_j. ∎

The independent check ([`lin_check.py`](../code/independent/lin_check.py)) confirms (a) on all linear patterns for p = 3, 5, 7: T is one projective line and δ ↦ [δ^{(i)}] maps T onto S_i.

**This is the only place where the independent type differs from the coherent one.** In a coherent 4-net the same computation gives constant ψ_i on all of T (control below), so no condition arises.

## 6.5 Excluding the independent type for n = 20, 12, 28

**n = 20 (p = 5).** By Proposition 6.2 the pattern is linear. By Proposition 3.3, every quadruple passing the LP has g_i = J − x^u, i.e. the push-forward takes four distinct values. So the multiset G_1 of 4 points in F_5² must project injectively in all 6 directions. But two distinct points coincide in the direction that kills their difference, and a repeated point coincides in every direction. Contradiction.

**n = 12 (p = 3).** The pattern is linear. By Proposition 3.3, g_i = J + x^u, i.e. in each of the 4 directions exactly one pair of the 4 points of G_1 coincides. A pair of distinct points coincides in exactly one direction, a pair of equal points in all four. With D pairs of distinct points and E pairs of equal points (D + E = 6), the total number of coinciding pairs over the 4 directions is D + 4E = 6 + 3E ≥ 6 > 4. Contradiction.

Both counts were also checked by enumerating all multisets of 4 points ([`proj_count.py`](../code/independent/proj_count.py): 0 multisets for p = 3 and for p = 5). The same program recomputes the LP for (3, 4): 27 ordered quadruples remain, all of shape (2, 1, 1).

**n = 28 (p = 7), linear patterns.** Proposition 3.3 says no quadruple passes the LP for (7, 4). Contradiction in one direction already.

**n = 28, the patterns with |S_i| = 14 and 18.** Work in the coordinate plane δ_4 = 0. For distinct j, k and i ∉ {j, k}, i ≠ 4, let A_i^{jk} = {s ∈ F_p^* : Φ_i ≠ 0 at the point with δ_j = 1, δ_k = s and the other coordinates 0}. It is nonempty by (F2) applied to a coordinate line. A word e_j + s e_k has nonzero Φ only possibly for the two classes outside {j, k}, so by (R) these two sets are disjoint. For δ = (1, s, t, 0) with s, t ≠ 0: class 3 counts iff s ∈ A_3^{12}, class 2 iff t ∈ A_2^{13}, class 1 iff t/s ∈ A_1^{23}, and two of these force all four. The closure argument of Proposition 3.2 then gives A_3^{12} = aH, A_2^{13} = bH, A_1^{23} = (b/a)H for a subgroup H ⊂ F_p^* of order k, and T ∩ {δ_4 = 0} = {(1, s, t, 0) : s ∈ aH, t ∈ bH} has k² points. For the two non-linear patterns k = 2 and k = 3.

**Lemma 6.4 (the values on T).** At δ = (1, s, t, 0) ∈ T the four equal values Φ_i(δ^{(i)}) are one number r², independent of s ∈ aH, t ∈ bH, and σ_λ(r²) = r² for λ ∈ H and for λ = −1. Hence if ⟨H, −1⟩ = F_p^*, then r² is rational and Φ_3 = r² on the whole of the k lines ⟨(1, s, 0)⟩ ∖ 0, s ∈ aH (a *flat* distribution).

*Proof.* Class 3 sees (1, s, 0) and class 2 sees (1, t, 0), so the common value depends only on s and only on t: it is a constant r². Class 1 sees (s, t, 0), and Φ_1(s, t, 0) = σ_s(Φ_1(1, t/s, 0)) by (F3). Replacing (s, t) by (λs, λt), λ ∈ H, keeps t/s and gives r² = σ_λ(r²). Φ is real, so σ_{−1} fixes it. ∎

For p = 7, k = 3 (H = {1, 2, 4}, −1 ∉ H) the lemma gives flatness. **For k = 2 (H = {±1}) it does not**: r² may lie in the cubic subfield. The working notes assumed flatness for k = 2 as well; the argument below for k = 2 avoids it.

Let N be the distribution of the pair (a_31, a_32) on F_7² (sum n = 28), and for s ∈ aH let h_s be the distribution of a_31 + s a_32 on F_7 (sum 28). The Fourier transform of N is supported on the origin and the k lines ⟨(1, s)⟩, s ∈ aH. Fourier inversion gives

N(x, y) = [Σ_{s∈aH} h_s(x + s y) − (k − 1)m] / p.

So the sum of the k "ridge functions" h_s(x + sy) is ≡ (k − 1)m (mod 7) everywhere, and N ≥ 0.

*k = 3.* Three ridge functions in distinct directions with constant sum mod 7 are each affine mod 7 (take differences along two of the directions). If h_s is non-constant mod 7, it is a permutation of 0, …, 6 with 7 added at one place (sum 28); such h is not flat. If h_s is constant mod 7, write h_s = μ_s + 7F_s with m_s = Σ F_s = 4 − μ_s. Flatness gives |F̂_s(c)|² = γ for all c ≠ 0 and all s, so m_s² ≡ γ (mod 7), and the congruence gives Σ μ_s ≡ (k − 1)m = 8 ≡ 1. The only possibility is (μ_s) = (1, 0, 0) up to order, γ = 2, (m_s) = (3, 4, 4), with F_s the indicators of a (7, 3, 1) and of two (7, 4, 2) difference sets. Then N = −1 + Σ_s F_s(x + sy), and N ≥ 0 requires that there is no point with x + sy in the zero set Z_s of F_s for all three s (|Z_s| = 4, 3, 3). The three linear forms satisfy one relation Σ c_s ℓ_s = 0 with all c_s ≠ 0, and by Cauchy–Davenport, with |Z_1| = 4, |Z_2| = 3, |c_1Z_1 + c_2Z_2| ≥ 6 > 7 − |Z_3|, so c_1v_1 + c_2v_2 + c_3v_3 = 0 has a solution v_s ∈ Z_s, which is a point with N = −1. Contradiction.

*k = 2.* With two independent linear forms, the congruence forces each h_s to be constant mod 7: h_s = c_s + 7F_s. The two h_s (s = ±a) are homometric (by Lemma 6.4 and (F3), |ĥ_a(c)|² = σ_c(r²) = |ĥ_{−a}(c)|²), and N ≥ 0 means min h_a + min h_{−a} ≥ 4. All candidates were enumerated without assuming flatness: there are 196 pairs, of two shapes,

- the **cross**: h = 2 + 14·[y = u] (values (16, 2, 2, 2, 2, 2, 2)), N = twice a cross of two lines: 49 pairs;
- the **parallel pair**: h = 2 + 7·([y = u] + [y = v]), u ≠ v (values (9, 9, 2, 2, 2, 2, 2)), |u − v| = 1, 2, 3: 49 pairs each.

Only the 49 crosses are flat. Now take a word w ∈ T ∩ {δ_4 = 0}. Its four components ψ_1, …, ψ_4 are pairwise equidistributed as in §3.3, sum to 0, and are homometric (by (R) for all multiples cw, as in Lemma 5.1). The distribution of ψ_3 is some h_s, so all four distributions are translates of the cross or of the parallel pair (each homometric class consists of the 7 translates). Translating ψ_1, ψ_2, ψ_3 and compensating in ψ_4 leaves 7 cases per shape; multiplying w by a suitable c ∈ F_7^* (which keeps it in T) reduces the parallel pairs with |u − v| = 2, 3 to |u − v| = 1. In all 14 cases the LP "q ≥ 0 on F_7³ with the six pair marginals h_i(u) h_j(v)" is infeasible, the integer version (CP-SAT) gives a contradiction, and each case has a rational Farkas certificate checked in exact arithmetic (12 cases with denominators ≤ 1000 by rounding the LP solution; for the other 2 the rounded vector failed, and a second LP that minimises the size of the certificate gives one with denominators ≤ 100). Contradiction.

The author's working notes also exclude the cross by hand, with Bessel's inequality as in Lemma 5.2 applied to the indicator of {ψ_1 + ψ_2 = 0}: for p = 7 it would need 70/196 ≥ 73/196. This is reproduced by [`k2_bessel.py`](../code/independent/k2_bessel.py), which also checks the other alignments: for the cross, the other 6 fail a convolution identity of §3.3; for the parallel pair, 6 of the 7 fail a convolution identity and the 7th is not decided by Bessel. The LP settles all of them.

| step | author | independent |
|---|---|---|
| k = 2, 3 planar distributions | [`flat2d.py`](../code/author/flat2d.py) (flat distributions only): k = 3: 0; k = 2: 49, all crosses | [`k23_check.py`](../code/independent/k23_check.py): no flat h is a permutation mod 7 (0 of 378 flat non-constant h); the flat h constant mod 7 as above; Cauchy–Davenport by brute force (0 of 49392 configurations have N ≥ 0); k = 2 without flatness: 196 = 49 crosses + 147 parallel pairs |
| k = 2 LP | (hand argument for the cross only) | [`k2_lp.py`](../code/independent/k2_lp.py): 14 cases, LP infeasible and CP-SAT `INFEASIBLE`; [`k2_farkas.py`](../code/independent/k2_farkas.py), [`k2_farkas2.py`](../code/independent/k2_farkas2.py): exact Farkas certificates |

**Theorem 6.5 (Theorem U).** Let (n, p) ∈ {(12, 3), (20, 5), (28, 7)}. A 4-net of order n whose four 3-subnets are special over F_p is of coherent type. No assumption on dim N is needed.

*Proof.* Types I and II_v are excluded by Lemma 6.1, the independent type by §6.5. ∎

For prime order the corresponding statement is Moorhouse 2010, Theorem 3.8: a 4-net of prime order whose four 3-subnets are cyclic is Desarguesian.

**Control.** The group 4-net of order 12 on G = Z_3 × Z_2² with classes x, y, x + y, x + θ(y) (θ = −1 on Z_3 and an element of order 3 on Z_2²) has four special 3-subnets over F_3, dim N = 6 and dim V = 2 (coherent). Rules (F1), (F2), (R) hold, the supports are lines, T is one projective line, and on T all four components are constant ([`control_coherent.py`](../code/independent/control_coherent.py)). So the argument keeps coherent nets through the "ψ constant" branch of Proposition 6.3(b), and the contradiction arises only for the independent type.

## 6.6 Consequences

**Corollary 6.6 (a statement about nets, unconditional).** Let n = 20 or 28. There is no net of order n with classes 1, 2 and four further classes in which all 16 of the 3-subnets that contain class 1 or class 2 are special over F_p (p = 5, 7). For n = 12: there is no net of order 12 with classes 1, 2 and three further classes in which all 9 of the 3-subnets containing 1 or 2 are special over F_3.

*Proof.* Let J be the set of further classes. For j, j' ∈ J the four 3-subnets of {1, 2, j, j'} all contain 1 or 2, so they are special, and by Theorem U the 4-net is of coherent type. By Proposition 2.5(b) j and j' are coherent with respect to 1, 2. So J is pairwise coherent, and Lemma 2.3 gives |J| ≤ min(p, 4) − 1, which is 3 for n = 20, 28 and 2 for n = 12. Contradiction. (16 = C(6, 3) − C(4, 3), 9 = C(5, 3) − C(3, 3).) ∎

**The case |K| = n − 1 of the hypothesis.** Let 𝒜 be an affine plane of order n with p ∥ n (notation of [`codes.md`](codes.md)). Write M_{n−1}(𝒜) for the statement: for every K ⊂ I with |K| = n − 1 and every i ∈ K, rank_p(K) − rank_p(K ∖ {i}) ≥ 2. This is the case |K| = n − 1 of Hypothesis M(n, p).

**Proposition 6.7.** M_{n−1}(𝒜) holds if and only if every 3-subnet of 𝒜 is special.

*Proof.* Every pair (K', i) with |K'| = n − 1, i ∈ K' is of the form K' = K^c ∪ {i} with K = I ∖ (K' ∖ {i}), a set of 3 classes containing i. K' is the complement of 2 classes, so d(K') = C(n − 1, 2) by Corollary 1.4. Hence

rank_p(K') − rank_p(K^c) = n − d(K') + d(K^c) = n − C(n − 1, 2) + C(n − 2, 2) + δ(K^c) = 2 + δ(K),

using δ(K^c) = δ(K) (Theorem 1.3). For a 3-net d(K) ∈ {2, 3} (the loop has at most a Z_p quotient since p ∥ n, [`codes.md`](codes.md) §1.5), so δ(K) ∈ {−1, 0}, and the increment is ≥ 2 iff δ(K) = 0 iff K is special. ∎

For comparison, the case |K| = 3 of the conjecture, which Moorhouse proved, reads n + 1 − d(K) ≥ n − 2, i.e. d(K) ≤ 3: an upper bound. Specialness is the matching lower bound, and by the duality it is equivalent to the case |K| = n − 1.

**Theorem C (n = 12, 20, 28).** Let (n, p) ∈ {(12, 3), (20, 5), (28, 7)}. If M_{n−1}(𝒜) holds for every affine plane 𝒜 of order n — that is, only the case |K| = n − 1 of Hypothesis M(n, p) — then there is no projective plane of order n.

*Proof.* Otherwise remove a line from such a plane. By Proposition 6.7 every 3-subnet of the affine plane is special, and any 6 of its n + 1 classes (5 for n = 12) contradict Corollary 6.6. ∎

Theorem 8.4 ([`theorem_u_4p.md`](theorem_u_4p.md)) extends Theorem U, and with it this proof, to every n = 4p; that is the form of Theorem C stated in the README.

**Corollary 6.8 (unconditional counts).** Let Π be a projective plane of order n ∈ {12, 20, 28} and ℓ a line of Π. Call a triple of points of ℓ special if the corresponding 3-subnet of Π ∖ ℓ is special. Then at least 78 of the C(13, 3) = 286 triples (n = 12), 374 of the C(21, 3) = 1330 triples (n = 20), 1083 of the C(29, 3) = 3654 triples (n = 28) are not special. Applied to the dual plane, the same holds for the triples of lines through any point.

*Proof.* This is Corollary 10.5 ([`counts.md`](counts.md)): a double count of pairs of classes and 4-sets of classes, using only Theorem U (through Proposition 2.5(b)) and Lemma 2.3. ∎

An earlier version of this corollary had 58, 133 and 366, from the observation that every 6 points of ℓ (5 for n = 12) contain at least 2 non-special triples, by Corollary 6.6. [`counts.md`](counts.md) replaces it by a global count; asymptotically at least one third of the triples are non-special. For n = 20 the bound 374 is improved to 532 in [`theorem_v.md`](theorem_v.md) (Corollary 12.5); whether the bounds for n = 12 and 28 are sharp is open.

## 6.7 What is proved how

| step | statement | method |
|---|---|---|
| Lemma 6.1 | types I, II without dim N = 6 | by hand (§3.2 read with V in place of N/const) |
| §6.2 | (F1)–(F3), (R) for the independent type | by hand |
| Prop. 6.2 | support patterns, p = 3, 5, 7 | computer, two independent implementations |
| Prop. 6.3 | linear patterns ⇒ (*) in every direction | by hand; (a) also by computer |
| §6.5, n = 20, 12 | 4 points cannot project as required | by hand; all multisets enumerated |
| §6.5, n = 28, linear | no quadruple passes the LP | Prop. 3.3 (exact certificates) |
| Lemma 6.4, k = 3 | flatness; Cauchy–Davenport | by hand; brute force by computer |
| §6.5, k = 2 | 196 planar candidates; LP for crosses and parallel pairs | computer: enumeration, LP, CP-SAT, exact Farkas certificates; Bessel for the cross |
| Cor. 6.6, Prop. 6.7 | net statement; the case \|K\| = n − 1 | by hand |
| Cor. 6.8 | counts (= Cor. 10.5) | by hand; numbers by exact computation, two independent programs ([`counts.md`](counts.md), §10.4) |

**Confidence.** Theorem U for 4-nets inside a projective plane, and Theorem C, are machine-checked (Lean 4) for n = 12, 20 and 28; the remaining trust is in the definitions listed in [`lean-orders-4p/README.md`](../lean-orders-4p/README.md). The Lean proof for n = 28 does not follow §6.3–§6.5; it uses no support patterns and no LP. The proof given here, for arbitrary nets: **93%** for n = 12 and 20, **90%** for n = 28. The logic of Corollary 6.6 and Proposition 6.7: 95%; of Corollary 6.8 (§10): 95%. These are our own estimates after independent re-derivation and re-computation; not peer reviewed. We use the inequality for every i ∈ K, i.e. for every (n − 2)-subnet of an (n − 1)-net, as in the revised conjecture ([`codes.md`](codes.md), §1.4).

During the re-check one gap was found and closed: the working notes asserted that Φ is constant on the whole k lines (flatness) in all cases. Lemma 6.4 shows this only when ⟨H, −1⟩ = F_p^*. For k = 2 at p = 7 the argument was redone without flatness, which brought in the 147 parallel pairs; the LP gives a contradiction in every case. The re-check also improved the counts of Corollary 6.8 (the working notes had 67 for n = 20, from one non-special triple per 6 points); they were later replaced by §10.
