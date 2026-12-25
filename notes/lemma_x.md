# 3. Lemma X: for n = 12, 20, 28 a 4-net with four special 3-subnets and dim N = 6 is of coherent type

Setting as in [`nets.md`](nets.md), §2.4: a 4-net with classes 1, 2, 3, 4 of order n = pm, p ∥ n, p an odd prime, m ≥ 2, all four 3-subnets special, dim N = 6, and t_i the nonconstant relation of the 3-subnet without class i. We assume the net is **not** of coherent type (type I or II_v) and derive a structure (*) (§3.2), valid for every such n. For n = 12, 20, 28 (p = 3, 5, 7, m = 4) we then show by computer that (*) cannot occur (§3.3–3.6). Nothing in this note needs p ≥ 5.

## 3.1 Moorhouse's Lemma 3.5 for arbitrary order

For f : X_i → F_p, S(f) = Σ_{x∈X_i} ζ^{f(x)} as in [`nets.md`](nets.md).

**Lemma 3.1** (Moorhouse 2010, Lemma 3.5, stated there for prime order p). Let (f_1, f_2, f_3, f_4) be a relation of a 4-net of any order n. Then the number of i with S(f_i) ≠ 0 is 0, 1 or 4, and if it is 4 then |S(f_1)| = |S(f_2)| = |S(f_3)| = |S(f_4)|.

*Proof.* Since P ↦ (L_1 P, L_2 P) is a bijection, Σ_P ζ^{f_1 + f_2} = S(f_1)S(f_2); since f_1 + f_2 = −(f_3 + f_4) at every point, the same sum is conj(S(f_3)S(f_4)). So S_1S_2 = conj(S_3S_4), and likewise S_1S_3 = conj(S_2S_4), S_1S_4 = conj(S_2S_3). If exactly two or three of the S_i are nonzero, choose a splitting {i, j} | {k, l} with S_i, S_j ≠ 0 and S_k S_l = 0: contradiction. If all four are nonzero, |S_1||S_2| = |S_3||S_4| and |S_1||S_3| = |S_2||S_4| give |S_2| = |S_3|, and similarly all are equal. ∎

The proof uses only that pairs of lines of two classes correspond bijectively to points; it does not use that n is prime. We checked the statement and proof against the paper (page 8 of the author's PDF).

## 3.2 The structure (*)

**Component planes.** For each i, let π_i : N/const → F^{X_i}/const be the restriction. Its kernel consists of relations with constant X_i-component, i.e. (modulo constants) relations of the 3-subnet without i; that is ⟨t_i⟩. So P_i := im π_i has dimension 2. Choose two relations whose X_i-components d, d' span P_i and let D_i = (d, d') : X_i → F_p². Let N_i(z) = #{x ∈ X_i : D_i(x) = z} (z ∈ F_p²). For the component αd + βd',

Φ_i(α, β) := |S(αd + βd')|² = |N̂_i(α, β)|², N̂_i(α, β) = Σ_z N_i(z) ζ^{αz_1 + βz_2}.

Φ_i depends only on the component modulo constants (a constant changes S by a root of unity).

**Facts.**
- (F1) Φ_i(0) = n² ≠ 0.
- (F2) Φ_i vanishes on the *degenerate directions*: the lines of P_i spanned by π_i(t_j), j ≠ i (these components are balanced, Lemma 2.1).
- (F3) Φ_i is not identically 0 on P_i ∖ {0}: otherwise N_i would be uniform on F_p², so p² | n.
- (F4) The support of Φ_i is invariant under F_p^* scalars (S(cf) is a Galois conjugate of S(f)), so supp Φ_i ∖ {0} is a union of directions (points of the projective line of P_i).
- (R) (Lemma 3.1) For every relation w, the number of i with Φ_i(π_i w) ≠ 0 is 0, 1 or 4, and if 4 the values Φ_i(π_i w) are equal.

A direction of P_i that is not degenerate is called *non-degenerate*.

**Proposition 3.2.** In type I and in type II_v, each Φ_i is supported on {0} together with exactly one non-degenerate direction. Consequently there is a relation w* = (ψ_1, ψ_2, ψ_3, ψ_4), Σ_i ψ_i(L_i P) = 0 for all P, with each ψ_i non-constant, such that for each i and any X_i-component a_i whose direction is degenerate (e.g. a component of some t_j, j ≠ i):

**(*)** #{x ∈ X_i : a_i(x) = s, ψ_i(x) = c} = g_i(c) for all s, c ∈ F_p,

where g_i : F_p → Z_{≥0}, Σ_c g_i(c) = m, and g_i is not concentrated at one point. Moreover |S(ψ_1)| = … = |S(ψ_4)| > 0.

*Proof for type I.* Normalize so that Σ t_i ≡ 0. Then N/const = {Σ δ_i t_i : δ ∈ F_p^4}/⟨(1,1,1,1)⟩, and π_i(Σ_j δ_j t_j) depends only on (δ_j)_{j≠i} modulo adding a constant. It is 0 iff the three δ_j (j ≠ i) are equal, and lies in a degenerate direction iff exactly two of them are equal (π_i(t_j) corresponds to δ = e_j). So the non-degenerate directions of P_i correspond to triples of distinct values modulo affine maps, i.e. to the ratio r = (δ_k − δ_j)/(δ_l − δ_j) ∈ F_p ∖ {0, 1} for (j, k, l) the indices ≠ i in increasing order. Let A_i ⊂ F_p ∖ {0, 1} be the set of ratios in supp Φ_i; A_i ≠ ∅ by (F3).

Up to affine maps, a δ with four distinct entries is δ = (0, 1, s, t) with s, t ∉ {0, 1}, s ≠ t; its four ratios are

class 4: 1/s, class 3: 1/t, class 2: s/t, class 1: (s − 1)/(t − 1).

If exactly two entries of δ are equal, exactly two classes have non-degenerate components and (R) says they are not both in the support. This gives six disjointness conditions; for example δ = (0, 1, s, s) gives A'_3 ∩ A'_4 = ∅, where A'_4 = {s : 1/s ∈ A_4}, A'_3 = {t : 1/t ∈ A_3}, and δ = (0, 1, s, 1) gives A'_4 ∩ A_2 = ∅.

Let s ∈ A'_4, t ∈ A'_3. Then s ≠ t, so δ = (0, 1, s, t) is generic, two classes are in the support, and by (R) all four are: s/t ∈ A_2, (s−1)/(t−1) ∈ A_1. Conversely, if s ∈ A'_4 and r ∈ A_2, put t = s/r; then t ≠ s (r ≠ 1) and t ≠ 1 (A'_4 ∩ A_2 = ∅), so (R) gives t ∈ A'_3. Likewise t ∈ A'_3, r ∈ A_2 gives s = rt ∈ A'_4 (the case s = 1 is excluded by the disjointness for δ_2 = δ_3). Hence, with B = (A'_3)^{−1},

s·B = A_2 for every s ∈ A'_4, and t·A_2 ⊂ A'_4 for every t ∈ A'_3,

so |A'_4| = |A'_3| = |A_2| = |A'_4·B| =: k. In the cyclic group F_p^*, |XY| = |X| = |Y| forces X and Y to be cosets of one subgroup (the stabilizer of Y contains X^{−1}X and has order ≤ |Y|). So A'_4 = aH and A'_3 = bH for the subgroup H of order k. The same argument with the class-1 ratio (s − 1)/(t − 1) shows that A'_4 − 1 and A'_3 − 1 are cosets of a subgroup of order k, which is again H. If k ≥ 2, then Σ_{h∈H} h = 0, so Σ_{x∈A'_4} x = 0 and Σ_{x∈A'_4}(x − 1) = 0, whence k ≡ 0 (mod p), impossible since k ≤ p − 2. So k = 1: each A_i is a single ratio (A_1 too, by the same argument).

*Proof for type II_v.* Renumber so that v = 4. Then t_1, t_2, t_3 are dependent and on X_3 the components of t_1 and t_2 are proportional (Prop. 2.5(d)); scale them to have the same X_3-component C and t_3 ∝ t_2 − t_1:

t_4 = (a, b, c, 0), t_2 = (A, 0, C, e''), t_1 = (0, B, C, e''').

The relation αt_4 + βt_2 + γt_1 has components depending on (α, β) on X_1, (α, γ) on X_2, (α, β + γ) on X_3, (β, γ) on X_4. The degenerate directions are the coordinate axes on X_1, X_2, X_3, and the axes and β + γ = 0 on X_4. With α = 1 let B_1 = {β : Φ_1(1, β) ≠ 0}, B_2 = {γ : Φ_2(1, γ) ≠ 0}, B_3 = {σ : Φ_3(1, σ) ≠ 0} (subsets of F_p^*, nonempty by (F3)) and A_4 = {r : Φ_4 ≠ 0 at (β : γ) = (r : 1)} ⊂ F_p^* ∖ {−1}.

(R) applied to (1, 0, γ), (1, β, 0) and (1, β, −β) gives B_2 ∩ B_3 = ∅, B_1 ∩ B_3 = ∅, B_1 ∩ (−B_2) = ∅. For β ∈ B_1, γ ∈ B_2 the relation (1, β, γ) is generic (β + γ ≠ 0), so (R) gives β + γ ∈ B_3 and β/γ ∈ A_4. For β ∈ B_1, σ ∈ B_3, γ := σ − β ≠ 0 (B_1 ∩ B_3 = ∅), so γ ∈ B_2; similarly for γ ∈ B_2, σ ∈ B_3. Hence b + B_2 = B_3 for every b ∈ B_1, so B_1 − B_1 lies in the additive stabilizer of B_2, which is 0 or F_p; it is not F_p since 0 ∉ B_2. So |B_1| = 1, and symmetrically |B_2| = 1; write B_1 = {b_1}, B_2 = {b_2}, and B_3 = {b_1 + b_2}. Finally, if r ∈ A_4, the relation (1, r b_2, b_2) is generic (r ≠ 0, −1) and has Φ_2, Φ_4 ≠ 0, so by (R) r b_2 ∈ B_1, i.e. r = b_1/b_2. With (F3), A_4 = {b_1/b_2}.

*The structure (*).* In both types each Φ_i is supported on {0} and one non-degenerate direction ⟨v_i⟩. By Fourier inversion N_i is then constant along the cosets of v_i^⊥, i.e. N_i(z) depends only on v_i·z. There is a unique relation w* (up to scalars and constants) whose components lie in all four support directions (type I: the unique (s, t) with all four ratios in the support; type II: (1, b_1, b_2)); let ψ_i be its X_i-component, so ψ_i = v_i·D_i. If a_i is a component with degenerate direction, (a_i, ψ_i) is an invertible affine change of the coordinates D_i, so #{a_i = s, ψ_i = c} depends only on c; call it g_i(c). Then p Σ_c g_i(c) = n, and g_i is not concentrated at one point because ψ_i is not constant. Adjust the constant of ψ_4 so that Σ ψ_i(L_i P) = 0 exactly. Finally (R) for w* gives the equal absolute values. ∎

**Type I does not occur for p = 3** (a direct proof). For p = 3 each P_i has 4 directions, 3 of them degenerate, so by (F3) supp Φ_i ∖ {0} is the single non-degenerate direction (ratio 2). Take δ = (0, 0, 1, 2). Classes 1 and 2 see the distinct triples (0, 1, 2), so they are in the support. Classes 3 and 4 see (0, 0, 2) and (0, 0, 1), which are degenerate. Exactly two Φ_i are nonzero, contradicting (R). ∎

**Checks.** Rule (R) with (F1)–(F4) was enumerated by computer for p = 3, 5, 7, in two independent implementations:
- author: [`supp1.py`](../code/author/supp1.py) (type I), [`supp2.py`](../code/author/supp2.py) (type II);
- independent: [`supp_check.py`](../code/independent/supp_check.py), which builds the four quotient maps from F_p³ directly, and [`supp3.py`](../code/independent/supp3.py) (p = 3, 5), which computes directions as classes w ∼ cw + st_i and also checks that w* is unique.

Both find only single-direction supports: type I has 0, 6, 20 support patterns for p = 3, 5, 7 (so type I does not occur for p = 3), type II has 2, 12, 30.

For n = p (m = 1) (*) is impossible at once (g_i would be concentrated), which gives another proof of Moorhouse's Theorem 3.8 in the form "four special 3-subnets and dim N = 6 imply coherent type" for prime order.

## 3.3 The multiplicities g_i (computer)

Let q(c_1, c_2, c_3) = #{P : ψ_i(L_i P) = c_i, i = 1, 2, 3} (then ψ_4 = −c_1 − c_2 − c_3). Since points correspond to X_i × X_j, the six 2-dimensional marginals of q are

#{P : ψ_i = u, ψ_j = v} = (p g_i(u))(p g_j(v)) = p² g_i(u) g_j(v).

So a necessary condition for (*) is that the linear system "q ≥ 0 with these six marginals" is solvable. The candidates are the quadruples (g_1, …, g_4) with g_i : F_p → Z_{≥0}, Σ g_i = m, g_i not concentrated at one point. The marginals determine the distribution of ψ_1 + ψ_2 = −(ψ_3 + ψ_4) in three ways, so p²(g_1 ∗ g_2) must equal the reflection of p²(g_3 ∗ g_4), and similarly for the other two splittings. Both programs use this as a prefilter; it is implied by the system, so it discards only quadruples for which the system is unsolvable anyway.

**Proposition 3.3** (computer).
- (n = 20; p = 5, m = 4) The system is solvable only if every g_i = J − x^{u_i} (1 everywhere except 0 at u_i), and then Σ u_i ≡ 0 (mod 5).
- (n = 12; p = 3, m = 4) The system is solvable only if every g_i = J + x^{u_i} (1 everywhere except 2 at u_i), and then Σ u_i ≡ 0 (mod 3).
- (n = 28; p = 7, m = 4) The system is never solvable. So for n = 28 a 4-net as in this section is of coherent type, with no search needed.

Here J is the all-ones function. The programs:

| (p, m) | author ([`qlp.py`](../code/author/qlp.py) LP, [`qint.py`](../code/author/qint.py) integer CP-SAT) | independent ([`glp.py`](../code/independent/glp.py), [`gint.py`](../code/independent/gint.py), [`qcheck.py`](../code/independent/qcheck.py), [`qfix.py`](../code/independent/qfix.py)) |
|---|---|---|
| (5, 4) | 13 classes remain (of 219 LP classes; 3030 for the integer version), all J − x^u | `glp`: 125 of 3625 filtered quadruples remain, all J − x^u with Σu ≡ 0; `gint` (integer q) agrees exactly |
| (3, 4) | 5 classes remain, all J + x^u | `qcheck … nofilter`: all 12⁴ = 20736 quadruples without prefilter; 27 remain, all J + x^u with Σu ≡ 0; each of the other 20709 has a rational Farkas certificate checked in exact arithmetic |
| (7, 4) | 0 of 1135 classes remain | `qcheck`: 23667 filtered quadruples, none remains; each has a rational Farkas certificate (y with Aᵀy ≥ 0, b·y < 0) checked in exact integer arithmetic; for 2 of them the rounded certificate failed and `qfix` found one with a larger denominator (the integer CP-SAT version also gives a contradiction) |

*The author's normalisation.* `qlp.py` and `qint.py` only test quadruples with g_1(0) > 0, and identify quadruples that differ by a permutation of the four classes. This loses nothing. Shifting ψ_1 by c and ψ_2 by −c keeps Σ ψ_i = 0 and shifts g_1 and g_2, so any quadruple can be shifted until g_1(0) > 0. Permuting the classes permutes the marginal conditions. Solvability is invariant under both operations, so every solvable quadruple is equivalent to one that the author's programs test.

*Normalising u.* For n = 20 and n = 12 every solvable quadruple has Σ u_i ≡ 0. Shifting each ψ_i by −u_i then keeps Σ ψ_i = 0, so **we may assume u_i = 0**. So for n = 20 the map (a_i, ψ_i) : X_i → F_5 × F_5^* is a bijection. For n = 12, (a_i, ψ_i) takes each value (s, c) with c ≠ 0 once and each value (s, 0) twice.

## 3.4 Coordinates (n = 20 and n = 12)

Renumber the classes so that the type is I or II_4. Normalise t_4 = (a_1, a_2, a_3, 0) with a_1 + a_2 + a_3 = 0 at every point. Each a_i (i ≤ 3) has a degenerate direction, so (*) applies to (a_i, ψ_i).

Write t_3 = (a'_1, a'_2, 0, a_4) with a'_1 + a'_2 + a_4 = 0 at every point (constants moved into a_4). In the coordinates (a_i, ψ_i) of P_i, a'_i = κ_i a_i + λ_i ψ_i + const for i = 1, 2, and:

- κ_i ≠ 0, since a'_i is balanced and ψ_i is not (S(ψ_i) ≠ 0);
- λ_i ≠ 0, since otherwise the X_1- (or X_2-) components of t_3 and t_4 would be proportional, which by Prop. 2.5(d) means type II_2 (or II_1). This is where the renumbering v = 4 is needed.

The parameters are (κ_1, κ_2, λ_1, λ_2) ∈ (F_p^*)⁴: 256 cases for p = 5, 16 for p = 3. We label the lines of class i by (a_i, ψ_i), and for n = 12 also by a bit e ∈ {0, 1} that separates the two lines with the same (a_i, 0). Identify a point P with (L_1 P, L_2 P), i.e. with its class-1 and class-2 labels (a_1, c_1[, e_1]) and (a_2, c_2[, e_2]), where c_i = ψ_i. Then:

- class 3: the label of its line through P is (a_3, ψ_3[, e_3]) = (−a_1 − a_2, F(P)[, e_3(P)]), where F (and e_3) are unknown;
- class 4: the label is (a_4, ψ_4[, e_4]) with a_4 = −(κ_1 a_1 + κ_2 a_2 + λ_1 c_1 + λ_2 c_2) (up to a constant, which can be dropped) and ψ_4 = −c_1 − c_2 − F(P). For n = 20, ψ_4 must lie in F_5^*. Here a_4 is the X_4-component of t_3, which has a degenerate direction, so (*) applies to (a_4, ψ_4) as well.

Since the labels are bijections, the 4-net is isomorphic to the structure on the point set defined by these labels. Hence:

**Proposition 3.4.** Let n ∈ {12, 20}. If a 4-net of order n as in this section is not of coherent type, then for some (κ_1, κ_2, λ_1, λ_2) ∈ (F_p^*)⁴ there is an assignment of the unknown labels (F, and for n = 12 also e_3, e_4) such that for each of the six pairs of classes, P ↦ (label_i(P), label_j(P)) is injective (equivalently bijective; the pair (1, 2) is automatic), and for n = 20 also −c_1 − c_2 − F ∈ F_5^*.

Only necessary conditions are used. Nothing is assumed beyond (*) and the form of g.

## 3.5 The search for n = 20 (computer)

**Proposition 3.5** (computer). For n = 20, the conditions of Proposition 3.4 give a contradiction in every case of the 256.

There are four programs, two of them written independently of the author's:

| program | encoding | solver | result |
|---|---|---|---|
| author [`star20.py`](../code/author/star20.py) | the six injectivity conditions rewritten as five families of "all different" constraints on F | CP-SAT | contradiction in all 192 cases with κ_1 ≠ κ_2 (≤ 0.1 s each). The author excludes κ_1 = κ_2 by hand; the next three rows cover that case too. |
| author [`starg.py`](../code/author/starg.py) | different encoding: state (c_3, e_3, e_4) per point, works for any g | CP-SAT | contradiction in all 256 cases |
| independent [`net_sat.py`](../code/independent/net_sat.py) | straight from the definition: the four labels, every pair of labels at most once | CP-SAT | contradiction in all 256 cases (≈ 0.02–0.3 s each) |
| independent [`dfs_check.py`](../code/independent/dfs_check.py), [`dfs_all.py`](../code/independent/dfs_all.py) | same model as `net_sat.py` | own DFS with forward checking (no SAT solver) | contradiction in all 256 cases (at most a few thousand nodes) |

**Controls.**
- Order 25: the same model with ψ allowed to take all values of F_5 (so X_i = F_5 × F_5, g = J). For κ_1 ≠ κ_2 the solver finds assignments. Each one is checked independently to be a 4-net, i.e. all six pairs are bijective ([`net_sat.py ctrl25`](../code/independent/net_sat.py), [`star_gen.py`](../code/author/star_gen.py) with check, and the DFS). So the encodings are not trivially contradictory.
- Order 20 with some conditions removed. If all conditions involving class 4 are removed, assignments exist. If only the pair (3, 4) is removed, there is still a contradiction ([`drop2.py`](../code/independent/drop2.py), [`net_sat.py ctrldrop`](../code/independent/net_sat.py)). In the author's encoding, the families R + C alone (class 3 against classes 1, 2) admit an assignment ([`star_gen.py`](../code/author/star_gen.py)).

## 3.6 The search for n = 12 (computer)

**Proposition 3.6** (computer). For n = 12, the conditions of Proposition 3.4 give a contradiction in every case of the 16.

| program | encoding | solver | result |
|---|---|---|---|
| author [`starg.py 3 211`](../code/author/starg.py) | state (c_3, e_3, e_4) per point | CP-SAT | contradiction in all 16 cases |
| independent [`net12.py main`](../code/independent/net12.py) | straight from the definition: 144 points, labels (a, c, e), every pair of labels at most once | CP-SAT | contradiction in all 16 cases. It also gives a contradiction in the 32 extra cases u_4 = 1, 2, which the LP had already excluded. |
| independent [`net12_sat.py`](../code/independent/net12_sat.py) | the same model, clauses written by hand | CaDiCaL (PySAT) | contradiction in all 16 cases |

**Controls.**
- Order 9 (p = 3, m = 3, g = J): the same encodings find assignments in 12 of the 16 cases, and each is checked to be a 4-net. The 4 cases with κ_1 = κ_2 and λ_1 = λ_2 give a contradiction. The author's `starg.py 3 111` and the independent `net12.py ctrl9` / `net12_sat.py` agree case by case.
- Order 12 without the pair (3, 4): assignments exist ([`net12.py ctrldrop`](../code/independent/net12.py)).
- A real 4-net of order 12 that satisfies the hypotheses of Lemma X: the direct product of 4 classes of AG(2, 4) and 4 classes of AG(2, 3). Over F_3 its four 3-subnets are special and dim N = 6, and it is of coherent type, as Lemma X says ([`prodnet.py`](../code/independent/prodnet.py)). In it, classes 3 and 4 are coherent with respect to 1, 2, which attains the bound min(3, 4) − 1 = 2 of Lemma 2.3.

## 3.7 Conclusion

**Theorem 3.7 (Lemma X for n = 12, 20, 28).** Let (n, p) ∈ {(12, 3), (20, 5), (28, 7)}. A 4-net of order n whose four 3-subnets are all special over F_p and which has dim N = 6 is of coherent type.

*Proof.* Otherwise it is of type I or II_v. Proposition 3.2 gives (*). For n = 28, Proposition 3.3 shows that (*) is impossible. For n = 20 and 12, Proposition 3.3 gives g_i = J ∓ x^{u_i} with u_i = 0, Proposition 3.4 gives an assignment, and Propositions 3.5 and 3.6 show that none exists. ∎

For n = 12, 20, 28 the assumption dim N = 6 can be dropped: see Theorem U in [`theorem_u.md`](theorem_u.md).

Status: Lemma 3.1, Proposition 3.2 and §3.4 are by hand and were re-derived independently. Propositions 3.3, 3.5 and 3.6 are by computer, each with at least two independent implementations that agree. For n = 28 and n = 12 the independent LP results come with exact Farkas certificates.

**Not used: a hand proof for m = p − 1.** The author's notes contain a hand argument for the case λ_1 = λ_2 when m = p − 1 (a box argument with (F_p^*)²). It was only partly re-checked: the key combinatorial claim was confirmed by computer for p = 3, 5, 7. We do not include it, and nothing above depends on it. A general hand proof of Proposition 3.5 is incomplete.

For m = 4 and every odd prime p, and for every m when p > 7^{m−1}, (*) is excluded in [`order_4p.md`](order_4p.md) by a different argument (Lemma B and Theorem G'). This includes p = 7 again.
