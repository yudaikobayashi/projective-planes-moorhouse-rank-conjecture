# 12. Theorem V: three special 3-subnets with a common class

Theorem U ([`theorem_u.md`](theorem_u.md)) describes the 4-nets whose four 3-subnets are all special. Here only three of them, those containing a fixed class, are assumed special. For n = 20 their relations are again dependent (Theorem 12.1); §12.5 proves the same for every order 4p, p an odd prime (Theorem 12.7). It follows that the special triples through a point satisfy a closure rule (Corollary 12.4), and the unconditional count for n = 20 rises from 374 to 532 (Corollary 12.5).

In §12.1–§12.4, notation as in [`nets.md`](nets.md): n = 20, p = 5, m = 4, S(f) = Σ_x ζ^{f(x)}, ζ = e^{2πi/5}. The proof uses Lemma 2.1 (a non-constant relation of a 3-net has balanced components), Lemma 3.1 ([`lemma_x.md`](lemma_x.md): among the four sums S(f_i) of a relation of a 4-net, 0, 1 or 4 are non-zero, and if 4, they have the same absolute value), and a computation.

## 12.1 The theorem

**Theorem 12.1 (Theorem V).** Let a 4-net of order 20 with classes 1, 2, 3, 4 be given, and suppose that {1, 2, 3}, {1, 2, 4}, {1, 3, 4} are special over F_5. Let t_4, t_3, t_2 be their non-constant relations, extended by 0. Then t_2, t_3, t_4 are linearly dependent modulo constant relations.

Nothing is assumed about {2, 3, 4}, and the net need not lie in a plane.

*Proof.* Suppose that they are independent. Normalise each t_j to have sum exactly 0 at every point. For δ = (δ_2, δ_3, δ_4) ∈ F_5³ ∖ 0 put w_δ = Σ δ_j t_j; it is not a constant relation. Write a_{ij} for the X_i-component of t_j. Class 2 sees δ_3 a_{23} + δ_4 a_{24}, class 3 sees δ_2 a_{32} + δ_4 a_{34}, class 4 sees δ_2 a_{42} + δ_3 a_{43}, and class 1 sees δ_2 a_{12} + δ_3 a_{13} + δ_4 a_{14}. Let S_i(δ) be the exponential sum of the X_i-component of w_δ. We use:

- (bal) S_i(δ) = 0 if class i sees exactly one a_{ij} with non-zero coefficient (Lemma 2.1).
- (U) Two functions f, g on X_i cannot satisfy S(αf + βg) = 0 for all (α, β) ≠ 0: then (f, g) would be uniform on F_5², but 25 ∤ 20.
- (R) Lemma 3.1 for w_δ: the number of non-zero S_i(δ) is 0, 1 or 4, and if it is 4, the four absolute values are equal. In that case no component of w_δ is constant: a constant component has |S| = 20, so all four would have |S| = 20, all components would be constant, and w_δ would be a constant relation.

**Step 1 (supports).** Let A_4 = {s ∈ F_5^* : S_4(1, s, ·) ≠ 0}, A_3 = {t : S_3(1, ·, t) ≠ 0}, A_2 = {u : S_2(·, 1, u) ≠ 0}. These sets are non-empty by (bal) and (U), and they are well defined since S(cf) is a Galois conjugate of S(f). For δ = (1, s, t) with s, t ≠ 0, (R) says that if two of s ∈ A_4, t ∈ A_3, t/s ∈ A_2 hold, then all three hold. So sA_2 = A_3 for every s ∈ A_4, and s ↦ t/s is a bijection A_4 → A_2 for every t ∈ A_3; hence |A_2| = |A_3| = |A_4| =: k. The quotients s/s' (s, s' ∈ A_4) stabilise A_2, and the stabiliser of A_2 has at most |A_2| = |A_4| elements. So A_4 is a coset of H := Stab(A_2), and A_2, A_3 are cosets of H as well: A_4 = aH, A_3 = bH, A_2 = (b/a)H, k = |H| ∈ {1, 2, 4}, and after rescaling t_3 and t_4 all three are equal to H. Put T = {(1, s, t) : s, t ∈ H}. On T all four sums are non-zero. Since class 4 sees only s and class 3 only t, |S_i(δ)|² is one number r² for all i and all δ ∈ T, and likewise for each multiple cδ (with σ_c(r²)).

**Step 2 (k = 4 is impossible).** Let δ = (0, 1, u) with u ∈ F_5^*. Classes 3 and 4 have S = 0 by (bal), and S_2 ≠ 0. By (R), S_1 = 0. With (bal), S_1 vanishes on all (0, δ_3, δ_4) ≠ 0, against (U) for (a_{13}, a_{14}).

**Step 3 (k = 2 is impossible).** H = {±1}. Let N_2 be the distribution of (a_{23}, a_{24}) on F_5² and h_± the distribution of a_{23} ± a_{24} (sum 20). By Fourier inversion

N_2(x, y) = [h_+(x + y) + h_−(x − y) − 4]/5.

So h_+(x + y) + h_−(x − y) ≡ 4 (mod 5) for all x, y, and both are constant mod 5: h_± = c_± + 5F_± with 0 ≤ c_± ≤ 4, F_± ≥ 0, and c_+ + c_− = 4 (it is ≡ 4 and at most 8). Hence e_± := ΣF_± = 4 − c_±, e_+ + e_− = 4. By Step 1, |F̂_+(ζ^c)| = |F̂_−(ζ^c)| for all c ≠ 0, so the autocorrelations of F_+ and F_− differ by a constant, and summing over F_5 gives e_+² − e_−² = 8(e_+ − 2) ≡ 0 (mod 5). So e_+ = e_− = 2: F_+ and F_− are multisets {u, u'}, {v, v'} with the same difference up to sign. The same holds for classes 3 and 4, with the same difference (again by Step 1).

Adding constants to the a_{ij} (compensated on X_1) translates N_2, N_3 and N_4 independently of each other by arbitrary vectors of F_5². So we may assume F_+ = F_− = {0, d} for all three classes, with d ∈ {0, 1, 2}: **three cases**. In each case let q(l_2, l_3, l_4) be the number of points whose lines of classes 2, 3, 4 have the labels l_i ∈ F_5² (l_2 = (a_{23}, a_{24}) and so on). The label l_1 = (a_{12}, a_{13}, a_{14}) is a function of these: a_{12} = −(a_{32} + a_{42}), a_{13} = −(a_{23} + a_{43}), a_{14} = −(a_{24} + a_{34}). Two lines of different classes meet exactly once, so

(12.2) #{l_i = x, l_j = y} = N_i(x)N_j(y) for all i ≠ j in {1, 2, 3, 4},

where N_1 ≥ 0, the distribution of l_1 on F_5³, is unknown. This is a linear system in (q, N_1). It has no solution q, N_1 ≥ 0 in any of the three cases (computer; exact Farkas certificates with integer coefficients).

**Step 4 (k = 1 is impossible).** H = {1}. The only element of T is δ = (1, 1, 1); let ψ_i be the components of w_δ. As in Step 3, N_i(x, y) = g_i(x + y) for i = 2, 3, 4, with g_i ≥ 0 and Σg_i = 4; so ψ_i takes the value c exactly 5g_i(c) times. For ψ_1: S(ψ_1)ĝ_2 = 5·conj(ĝ_3ĝ_4) at ζ. Each ĝ_i(ζ) ≡ 4 modulo the prime λ = 1 − ζ, so S(ψ_1)/5 is a unit at λ. Since λ is the only prime above 5, S(ψ_1) ∈ 5Z[ζ]. So the distribution of ψ_1 is c_0 + 5g_1 with 0 ≤ c_0 ≤ 4, Σg_1 = 4 − c_0, and reducing S(ψ_1)/5 = conj(ĝ_3ĝ_4)/ĝ_2 modulo λ gives 4 − c_0 ≡ 4, so c_0 = 0. So (ψ_1, …, ψ_4) has the same form in all four classes: the g_i are non-concentrated (by (R)), of sum 4, and homometric, as in (*) of [`lemma_x.md`](lemma_x.md). The system of §3.3 (#{ψ_i = x, ψ_j = y} = 25 g_i(x)g_j(y)) is solvable only if every g_i is 1 everywhere except for one value 0 (computer; this is Proposition 3.3 for (5, 4)). Translating N_2, N_3, N_4 we may assume g_2 = g_3 = g_4 = (0, 1, 1, 1, 1), and the system then gives g_1 = (0, 1, 1, 1, 1). So the lines of each of the classes 2, 3, 4 are labelled bijectively by {(x, y) : x + y ≠ 0}: **one case**. The system (12.2) has rational solutions here but no solution in integers q, N_1 ≥ 0 (computer). ∎

**Another route for the last computation.** For αβ ≠ 0, S(αa_{14} + βψ_1) = S_1(β, β, α + β) = 0: class 4 sees (β, β) and has S ≠ 0, while classes 2 and 3 see a vector outside their supports; so (R) applies. Hence (a_{1j}, ψ_1) is a bijection X_1 → F_5 × F_5^* for each j, and a_{13} = τ_{ψ_1}(a_{14}) with permutations τ_c of F_5 such that a + τ_c(a) is also a permutation (there are 15, all affine). The author's programs search for ψ_1 as a function on the 400 points together with τ_1, …, τ_4, in two encodings and with two solvers. Both give a contradiction.

**Remark 12.2 (Theorem U for n = 20).** Theorem 12.1 contains Theorem U for n = 20. If all four 3-subnets are special, the theorem applies with each of the four classes as the common one, so any three of t_1, …, t_4 are dependent. They are pairwise independent (Proposition 2.5(a)), so they span dimension 2: the net is of coherent type. The proof above does not use §6.

**Remark 12.3 (prime order).** For a net of prime order the same statement follows from Moorhouse 2010: if the three relations were independent, then dim N/const ≥ 3, so by his Theorem 3.9 the net is Desarguesian; but in a Desarguesian 4-net all four 3-net relations have linear components and span a space of dimension 2.

## 12.2 The links are diamond-free

For a net of order 20 with a set Ω of classes and u ∈ Ω, let the *link* G_u be the graph on Ω ∖ {u} in which x and y are joined if {u, x, y} is special.

**Corollary 12.4.** G_u contains no induced diamond (K_4 minus an edge): if {u,y,w}, {u,y,x}, {u,y,z}, {u,w,x}, {u,w,z} are special, then so is {u,x,z}.

*Proof.* Let t_{ab} be the non-constant relation of {u, a, b}. By Theorem 12.1 for {u, y, w, x}, αt_{yw} + βt_{yx} + γt_{wx} ≡ 0 (mod constants), not all coefficients 0. On X_y, X_w, X_x exactly two of the three relations have a non-constant component, so none of α, β, γ is 0, and on X_y the components of t_{yw} and t_{yx} are proportional modulo constants. In the same way, from {u, y, w, z}, those of t_{yw} and t_{yz} are. So for some c ≠ 0 the relation t_{yx} − c·t_{yz} is constant on X_y. After moving this constant it is a relation of {u, x, z}, and its X_x-component is that of t_{yx}, which is not constant. So {u, x, z} is special. ∎

The proof uses only Theorem 12.1, not Theorem U or Lemma 2.3. Equivalently, every edge of G_u lies in exactly one maximal clique.

## 12.3 Counting

**Corollary 12.5.** (a) In a net of order 20, any 6 classes contain at least 6 non-special triples and any 7 classes at least 14. (b) Let Π be a projective plane of order 20 and ℓ a line of Π. Then at least **532** of the 1330 triples of points of ℓ are not special. Dually, the same holds for the triples of lines through a point.

*Proof.* (a) Let 𝒮 be the set of special triples. By Corollary 12.4 all links of 𝒮 are diamond-free, and by Corollary 6.6 (which rests on Theorem U, or here on Remark 12.2, and on Lemma 2.3) no 6 classes have all their triples special. The largest number of triples under these two rules is 14 of 20 on 6 points and 21 of 35 on 7 points (computer, exact optimum). (b) Average over the 7-subsets of the 21 points: (14/35)·1330 = 532. ∎

Corollary 6.6 is needed: without it, all triples could be special.

**Remark 12.6 (8 points).** On 8 points the largest number of special triples under the same two rules is 31 of 56, so any 8 classes contain at least 25 non-special triples, and averaging gives (25/56)·1330 = 593.75, i.e. at least 594 in Corollary 12.5(b). This was found during the re-check by two different programs (a solver, and an exhaustive extension from 6 to 7 to 8 points without a solver); it has not been checked by a second person or session, so we state 532 as the result.

**What this does not give.** The bound says that many triples are not special. It does not bring the non-existence of a plane of order 20 closer: the situation in which *all* triples are non-special satisfies Theorem 12.1 and both corollaries trivially. The two rules alone cannot give more than 672: split the 21 points into A (14 points) and B (7 points), and let the special triples be those with two points in A and one in B, together with an optimal set of 21 triples inside B; this is a set of 658 triples that satisfies both rules (657, with an explicit set of 20 in B, are checked in `v_aab_check.py`). We do not know whether such a configuration comes from a net.

This section is about n = 20. For the other orders 4p see §12.6.

## 12.4 Checks, literature, confidence

| step | author (`code/author`) | independent (`code/independent`) |
|---|---|---|
| Step 1 | `v_verify_k.py`: all triples of subsets of F_5^*: 21, all cosets of one H | by hand |
| Step 2 | by hand, with Parseval | by hand, as above (shorter) |
| Step 3 | `v_lp3.py`, `v_verify_k.py`: 375 quadruples of distributions of ψ_1, …, ψ_4 (no normalisation), system on F_5³: LP and integer, none solvable | `theorem_v_lp.py`: 3 normalised cases, system (12.2): LP, integer, exact Farkas certificates |
| Step 4, form of g_i | `v_lp3.py`: 125 of 3625 quadruples (no normalisation), all with g_i = J − x^{u_i} | `theorem_v_lp.py`: 1 of 345 (g_2, g_3, g_4 up to translation), LP and integer agree |
| Step 4, search | `v_k1_sat.py` (CP-SAT), `v_k1_sat2.py` (CaDiCaL): contradiction | `theorem_v_lp.py`: (12.2) in integers, N_1 unknown (CP-SAT): contradiction |
| 6 and 7 points | `v_maxspecial.py`: 14, 21 | `theorem_v_local.py`: 14, 21; `theorem_v_ext8.cpp` (exhaustive): 14, 21, and 31 on 8 points |

The independent programs and derivation were made before reading the author's. The three programs for the search in Step 4 use solvers without a separately checked proof certificate. A fourth encoding (lines of class 1 explicit, CaDiCaL) did not finish in ten minutes and decides nothing.

*Controls: nets that exist are not excluded.*
- Order 20: the group nets y, x, x + y, x + θ(y) on Z_5 × Z_2² with an orthomorphism θ. The three triples containing the class y are special, the fourth in general is not, and dim V = 2 as the theorem says. Their point counts satisfy all equations (12.2), and the LP and the integer program are solvable for their N_i (`theorem_v_ctrl.py`; `v_ctrl_real.py` also has a 5-net with two orthomorphisms).
- Order 25, where 25 | n and (U) fails: 4-nets y, x, x + y, x + Ay on F_5² have three *independent* relations of this kind (dim V = 3), and they satisfy the same equations. The author's Step 4 programs, with ψ_i allowed all values of F_5, find 4-nets of order 25, which are checked to be 4-nets.
- Prime orders 5 and 7: all orthomorphisms θ of Z_p with θ(0) = 0. The number of special 3-subnets is 4 for θ linear and 3 otherwise, and the three relations always span dimension 2, in agreement with Moorhouse's Theorem 1.6.

**Literature.** The prime-order counterpart is Moorhouse, *Codes of nets and projective planes* (2010), Theorem 1.6 and Theorems 3.7–3.9 (Remark 12.3); in particular his Theorem 3.7 (two cyclic 3-subnets force a third) is a closure statement for prime order. We looked for a statement about 4-nets of composite order with three special 3-subnets in: Moorhouse, *Bruck nets, codes, and characters of loops* (1991), *Codes of nets with translations* (1991), *On codes of Bruck nets and projective planes* (1993), *Ranks of nets* (2006; its Theorem 7.1 is Theorem 1.6 above), and the 2010 paper; Dougherty, *Planes, nets, and codes* (1996); Gill and Wanless, *Pairs of MOLS of order ten satisfying non-trivial relations* (2022, arXiv:2204.10996; F_2-relations of nets of order 10); and one web search. The last paper and the three 1991/1993 papers were searched by keyword, not read in full for this purpose. We did not find it. Dougherty's *Nets and their codes* (1993), Peeters (1995) and Howard's thesis (2009) were not available. So we do not claim that the statement is new.

**Confidence** (our own estimates after an independent re-derivation and re-computation; not peer reviewed, not formalised in Lean): Theorem 12.1: **95%**. Corollary 12.4 given Theorem 12.1: 99%. Corollary 12.5: **93%** (it also uses Corollary 6.6).

## 12.5 Theorem V for every order 4p

**Theorem 12.7 (Theorem V for all orders 4p).** Let p be an odd prime, and let a 4-net of order 4p with classes 1, 2, 3, 4 be given in which {1, 2, 3}, {1, 2, 4}, {1, 3, 4} are special over F_p. Then their non-constant relations, extended by 0, are linearly dependent modulo constant relations.

Nothing is assumed about {2, 3, 4}, and the net need not lie in a plane. For p = 5 this is Theorem 12.1. For p ≥ 11 no new argument is needed: the proof of Theorem 8.4 for the independent type ([`theorem_u_4p.md`](theorem_u_4p.md), §8.1–§8.4) already takes place in one coordinate plane.

**Notation.** To quote §8 we use its numbering of the classes, in which **the common class is 4**. So t_1, t_2, t_3 are the relations of {2, 3, 4}, {1, 3, 4}, {1, 2, 4}, normalised to sum exactly 0, and {1, 2, 3} is not assumed special: there is no t_4. Suppose that t_1, t_2, t_3 are independent modulo constants. Then w_δ = δ_1t_1 + δ_2t_2 + δ_3t_3 is not a constant relation for δ ≠ 0; class 3 sees (δ_1, δ_2), class 2 sees (δ_1, δ_3), class 1 sees (δ_2, δ_3), and class 4 sees all of δ.

**What each step uses.** We went through the proof line by line. "The three" means that {2, 3, 4}, {1, 3, 4}, {1, 2, 4} are special and t_1, t_2, t_3 are independent.

| step | hypotheses | components used |
|---|---|---|
| a_ij balanced for j = 1, 2, 3 (Lemma 2.1) | the three | a_ij, j ≤ 3 |
| supports aH, bH, (b/a)H of the classes 3, 2, 1 (closure under (R)) | the three | δ = (1, s, t) |
| H ≠ F_p^*: A_3^{12} and A_4^{12} are disjoint and non-empty | the three | δ = (1, s, 0), classes 3 and 4 |
| Lemma 6.4, (N1)–(N5) | the three | the pairs of class 1, 2, 3 |
| Lemma 8.1, Proposition 8.2 | the three | h_s in one class |
| Proposition 8.3 (1)–(3): (k, ν) and the shapes X, Π, IV | the three | the pairs of class 1, 2, 3 |
| Proposition 8.3 (4), Lemma 7.7 | the three | the four components of w, w ∈ T |
| Proposition 8.3 (5): normals (1, s, t) | the three, at a point | (a_41, a_42, a_43) |
| Proposition 8.3 (6) | — | the distribution of ψ_4 |
| k = 1: second half of the proof of Theorem 7.8 | the three | the four components of w |
| (*) impossible: Lemmas 5.1, 5.2, Theorems 5.3, 5.4 (or §5.5) | only that ψ_1, …, ψ_4 are pairwise independent with distributions p·g_i, not constant, of sum 0 | — |

The component a_{i4} and the special property of {1, 2, 3} do not occur. The parts of the repository that do use other coordinate planes are Proposition 6.2, Proposition 6.3 and step (1) of Proposition 7.6; §8 does not need them.

**Lemma 12.8.** Let w ∈ T, and let the components ψ_1, ψ_2, ψ_3 have distributions μ + p·g_i with Σg_i = ν common, 1 ≤ ν ≤ 4, p ∤ ν. Then the distribution of ψ_4 is μ' + p·g_4 with integers μ' ≥ 0, g_4 ≥ 0, min g_4 = 0, and Σg_4 ≡ ν (mod p). For p ≥ 5, Σg_4 = ν. For p = 3 and ν = 4 the distribution of ψ_4 is 3g with g ≥ 0, Σg = 4.

*Proof.* Let S_i = S(ψ_i) = p·ĝ_i(ζ) (i ≤ 3). S_1S_4 = conj(S_2S_3) gives S_4·ĝ_1(ζ) = p·conj(ĝ_2(ζ)ĝ_3(ζ)). Modulo λ = 1 − ζ every ĝ_i(ζ) is ν ≠ 0, so S_4 ∈ pZ[ζ] and Lemma 7.7 gives the form. Reducing S_4/p = ĝ_4(ζ) modulo λ gives Σg_4 ≡ ν. For p ≥ 5 both numbers lie in {0, …, 4}. For p = 3, ν = 4: μ' = 4 − Σg_4 ≡ 0, so all values are divisible by 3. ∎

This replaces the Parseval step in 8.3 (4) and in Theorem 7.8, which gives only (Σg_4)² ≡ ν² (mod p) and for p = 7, ν = 4 would leave Σg_4 = 3.

*Proof of Theorem 12.7.* As in the table, H ≠ F_p^*, so k = |H| is a proper divisor of p − 1.

**p ≥ 11.** If k ≥ 2, Lemma 8.1 and Propositions 8.2, 8.3 give a contradiction. If k = 1, the word w has the marginals of (*), which Theorem 5.4 excludes (for p ≥ 17 also Theorem 5.8).

**p = 7.** k ∈ {1, 2, 3}. Lemma 8.1 gives j = 0 for k = 2 and 3, so h_s = μ_s + 7F_s, m_s = ΣF_s ∈ {1, …, 4}, the m_s² agree mod 7, and 7 | 4 − Σm_s.
- *k = 3.* The only solution is (m_s) = (3, 4, 4) up to order. Since ⟨H, −1⟩ = F_7^*, the F_s are flat (Lemma 6.4), and the Cauchy–Davenport argument of [`theorem_u.md`](theorem_u.md), §6.5 (k = 3), which only uses the pair (a_31, a_32), gives a point with N = −1.
- *k = 2.* m_s = 2 for both s: a cross or a parallel pair. By (R) and Lemma 12.8 all four components of w are translates of 2 + 14δ_0 or of 2 + 7(δ_0 + δ_Δ). The LP for the pair marginals of w has no solution (28 cases: Δ = 0, 1, 2, 3 and 7 translations; exact Farkas certificates).
- *k = 1.* By Lemma 12.8 all four components have distributions 7g_i, Σg_i = 4, so w has the marginals of (*). The LP is never solvable (Proposition 3.3).

**p = 5.** k ∈ {1, 2}, with m_s = 2 for k = 2 and μ = 0 for k = 1. These are Steps 3 and 4 of Theorem 12.1; Step 2 there (k = 4) is the case H = F_p^* excluded above.

**p = 3.** k = 1, since k is a proper divisor of 2. Rescale so that A_3^{12} = A_2^{13} = A_1^{23} = {1}. The pairs of the classes 1, 2, 3 have distributions g_i(x + y) with Σg_i = 4, and by Lemma 12.8 the component ψ_4 = a_41 + a_42 + a_43 has distribution 3g_4, Σg_4 = 4. So w has the marginals of (*), and by Proposition 3.3 each g_i is 1 everywhere except for one value 2. Adding constants to the t_j-components of the classes 1, 2, 3 (compensated on class 4) we may assume g_1 = g_2 = g_3 = (2, 1, 1). So the lines of the classes 1, 2, 3 have known labels l_1 = (a_12, a_13), l_2 = (a_21, a_23), l_3 = (a_31, a_32) in F_3², and the label of the line of class 4 through a point is −(a_21 + a_31, a_12 + a_32, a_13 + a_23). As in (12.2), let q(l_1, l_2, l_3) be the number of points with these labels and N_4 ≥ 0 the unknown distribution of the class-4 labels. The system #{l_i = x, l_j = y} = N_i(x)N_j(y) has rational solutions but no solution in integers q, N_4 ≥ 0 (computer). ∎

For p = 3 there are two more searches on the level of lines (12 lines in each class, 144 points). One lists the 18 possible N_4 up to translation and looks for the points as a set of 4-tuples of lines; the other, by the author, starts from the support of class 4, which for p = 3 is the whole projective line δ_1 + δ_2 + δ_3 = 0. Each gives a contradiction with CP-SAT and with CaDiCaL.

**Remark 12.9.** (a) As in Remark 12.2, Theorem 12.7 contains Theorem U for every order 4p. (b) The same scheme with m = 1 gives the prime-order statement of Remark 12.3: k = 1 makes w constant, and for k ≥ 2 integrality gives k ≡ 1 (mod p), which is impossible since k < p.

## 12.6 Links and counts for every order 4p

**Corollary 12.10.** Let p be an odd prime. In a net of order 4p no link G_u contains an induced diamond.

*Proof.* The proof of Corollary 12.4, with Theorem 12.7 in place of Theorem 12.1. ∎

**Corollary 12.11.** Let p be an odd prime. In a net of order 4p, any 7 classes contain at least 14 non-special triples. In a projective plane of order 4p, at least 2/5 of the triples of points of every line are not special, and dually for the lines through a point:

| order | triples | non-special, at least | earlier bound (Theorem 10.3) |
|---|---|---|---|
| 12 | 286 | **115** | 78 |
| 20 | 1330 | **532** (Corollary 12.5) | 374 |
| 28 | 3654 | **1462** | 1083 |
| 44 | 14190 | **5676** | 4400 |

*Proof.* Two rules hold for the set of special triples: no induced diamond in a link, and no c + 3 classes with all triples special, c = min(p, 4) − 1 (Lemma 2.3 with Remark 12.9(a), as in Corollary 8.5). Under these rules the largest number of special triples on 5, 6, 7 points is 10, 14, 21 for c = 3 (p ≥ 5) and 7, 12, 21 for c = 2 (p = 3) (computer). So 7 classes contain at least 35 − 21 = 14 non-special triples for every p. Averaging over the 7-subsets of the 4p + 1 points gives (14/35)·C(4p + 1, 3), rounded up. ∎

For p = 3 the stronger second rule does not improve the constant 2/5 on 7 points. The earlier asymptotic bound was 1/3 (§10.3).

**What this does not give.** As in §12.3: these are lower bounds for the number of non-special triples. The situation in which all triples are non-special satisfies Theorem 12.7 and both corollaries, so nothing here brings the non-existence of a plane of order 4p closer. We do not know whether 2/5 is best possible.

## 12.7 Checks and confidence for §12.5 and §12.6

| step | author (`code/author`) | independent (`code/independent`) |
|---|---|---|
| §8 stays in one coordinate plane | by hand | by hand, line by line (table above), before reading the author's table; p ≥ 7 also in Lean, inside a plane (see below) |
| words, p = 3 | `v4p_lp_word.py 3`: 27 of 20736 | `theorem_v4p_words.py`: 27 of 20736, each other case with an exact Farkas certificate |
| words, p = 7, k = 1 and 2 | `v4p_lp_word.py 7`, `7 star`: none | `theorem_v4p_words.py`: none of 69 (after translations, homometry and the convolution identities) and none of 28, exact certificates |
| p = 7, k = 3 | §6.5 | `theorem_v4p_misc.py`: 98784 configurations of flat F_s, none with N ≥ 0 |
| net, p = 3 | `v4p_net3.py` (CP-SAT, 81 cases), `v4p_net3b.py` (CaDiCaL) | `theorem_v4p_net3.py`: labels in integers (CP-SAT), lines (CaDiCaL and CP-SAT, 18 cases) |
| 5, 6, 7 points | `v4p_maxspecial.py` | `theorem_v4p_local.py`: exhaustive for 5 and 6 points, CP-SAT for 7 |

The author treated p = 7, k = 1, Σg_4 = 3 by hand (difference sets (7, 3, 1) and (7, 4, 2)); Lemma 12.8 makes this case unnecessary. The integer searches for p = 3 have no separately checked proof certificate.

*Controls: what exists is not excluded.*
- Group nets on Z_p × Z_2² with random orthomorphisms, p = 3, 5, 7 (12, 5 and 2 nets): exactly three special 3-subnets, and their relations span dimension 2.
- Order p², where p² | n: in the 4-nets of AG(2, 9) and AG(2, 25) that we tested the relations of the three 3-subnets through one class span more than dimension 2, so the assumption p² ∤ n is needed. The program for p = 3 with g = (1, 1, 1) finds nets of order 9, and the word systems with all g_i = 1 are solvable for p = 3, 5, 7.
- Order 12 without the condition for the pair of classes (3, 4): the search finds assignments.
- m = 1: Remark 12.9(b), in agreement with Moorhouse 2010, Theorems 1.6 and 3.9.

**Lean.** For 4-nets inside a projective plane of order 4p, p ≥ 7, the statement of Theorem 12.7 was checked in Lean 4 in a private copy of [`lean-orders-4p/`](../lean-orders-4p/README.md): the lemmas `const_word`, `const_word_all`, `const_word_f` still compile, with the same proofs, when the structure `Net4p` no longer assumes that the fourth relation is balanced and that relation is set to 0. The conclusion there is that some t_i + s·t_j + u·t_k with s, u ≠ 0 is constant on every class. No `sorry`, no `native_decide`, only the standard axioms. This copy is not part of the repository; p = 3, 5 and nets outside a plane are not covered. So the percentages below, which are for arbitrary nets, do not rest on it alone.

**Literature.** The range searched is the one of §12.4. We do not claim that Theorem 12.7 is new.

**Confidence** (our own estimates after an independent re-derivation and re-computation; not peer reviewed): Theorem 12.7: p ≥ 11: **94%**; p = 7: **94%**; p = 5: 95% (Theorem 12.1); p = 3: **93%**. Corollary 12.10 given Theorem 12.7: 99%. Corollary 12.11: **92%**.
