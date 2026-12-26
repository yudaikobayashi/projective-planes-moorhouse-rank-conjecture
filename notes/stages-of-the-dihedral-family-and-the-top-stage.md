# Which stages can fail in the family of order 2^m p, and the top stage in planes with a full group of elations

This note uses its own numbering: all statements carry the prefix VS. It continues [`codes.md`](codes.md) (duality), [`theorem_u.md`](theorem_u.md) (Proposition 6.7) and §6 of the separate repository [moorhouse-rank-conjecture-counterexamples-odd-primes](https://github.com/yudaikobayashi/moorhouse-rank-conjecture-counterexamples-odd-primes), cited as [CE].

Throughout p is an odd prime, F = F_p, p ∥ n. N_K is the space of F-relations of a set K of classes of a net of order n, d(K) = dim N_K, so rank_p K = n|K| − d(K). For a set T of classes and a class i ∉ T put inc_T(i) = d(T ∪ i) − d(T). *Stage k* for (T ∪ i, i), k = |T| + 1, is the conjectured inequality rank_p(T ∪ i) − rank_p(T) ≥ n − k + 1, i.e. inc_T(i) ≤ |T|. The *excess* is e_T(i) = inc_T(i) − |T|, the *deficiency* its negative; stage k fails iff the excess is positive. A 3-net is *special* if d = 3 ([`codes.md`](codes.md), §1.5); otherwise d = 2. In an affine plane of order n the *top stage* is stage k = n − 1; its cases for all planes of order 4p are the hypothesis of Theorem C.

| statement | content |
|---|---|
| Theorem VS1 | In the family of [CE, §6.1], a relation of the largest possible degree exists only for trivial k_i. For five rows and the central class, stage 6 holds. |
| Theorem VS2 | In the family, stages of subnets without the central class never fail. With the central class: stage 7 can fail by at most 1 (it does fail), stage 8 holds. |
| Proposition VS3 | In a plane: the excesses along a maximal chain add up to 0, an excess is a deficiency of the complementary pair, and the top stage fails exactly over the non-special 3-subnets. |
| Proposition VS4 | In a (P, ℓ)-transitive plane whose elation group G of order n has no normal subgroup of index p, the top stage fails (rank increment 1 instead of ≥ 2). |

**Status.** Proofs by hand, below. VS1, VS3 and VS4 were derived twice, independently. VS2 was found during the second derivation; its proof has been derived once, and its numerical consequences were checked by computer (§6). Not peer reviewed, not formalised. Derivations and programs were made by AI (Claude, Anthropic).

## 1. The family

From [CE, §6]. q = 2^m, m ≥ 2, n = qp, V = E = F_q, ε a non-trivial character of E, G = Z_p ⋊ E = {eτ^z} with e^{−1}τe = τ^{ε(e)}. Rows i = 1, …, r (r ≤ min(q, p)) with distinct μ_i ∈ F_q, distinct λ_i ∈ F, arbitrary k_i : V → F; ε_i(j) = ε(μ_i j), u_i(j, ω) = (μ_i j) τ^{ε_i(j)(λ_i ω + k_i(j))}. The functions ε_i are linearly independent over F. ∞ is the central class. For a set K of rows and χ ∈ {1, ε} let

Λ_χ(K) = {(φ_i)_{i∈K} : Σ_i χ_i(j) φ_i(ε_i(j) s_i) = 0 for all j, z, ω},  s_i = z + λ_i ω + k_i(j),

with polynomials φ_i of degree ≤ p − 1 and χ_i = 1 or ε_i. Let U_d(K) be the space of the vectors (c_i) of coefficients of t^d of the elements with all degrees ≤ d (in Λ_1 for d even, in Λ_ε for d odd), and u_d = dim U_d. We use [CE, (6.1) and Lemma 3]: non-zero elements of Λ_1 have even maximal degree, those of Λ_ε odd maximal degree, and

d(K) = dim Λ_1(K) + dim Λ_ε(K) = Σ_d u_d(K),  d(K ∪ ∞) = |K| + 2 dim Λ_ε(K) = |K| + 2 Σ_{d odd} u_d(K),  (E1)

U_d(K) ⊂ Vand_d(K) := {c : Σ c_i λ_i^a = 0, a = 0, …, d} = {(w_i P(λ_i))_i : deg P ≤ r − 2 − d},  w_i = Π_{l≠i}(λ_i − λ_l)^{−1},  (E2)

where r = |K| (the last equality is Lagrange interpolation; a polynomial of negative degree bound is 0). So all degrees are ≤ r − 2 < p. Omitting ∞ from K ∪ ∞ never violates a stage [CE, Theorem 3(3)].

Families k, k' are *equivalent on K* if k'_i = k_i + f + λ_i g + a_i ε_i for i ∈ K, with f, g : V → F and a_i ∈ F; k is *trivial on K* if it is equivalent to 0.

## 2. The largest degree, and stage 6

**Theorem VS1.** Let K be a set of r ≥ 4 rows, i_0 ∈ K, T = K ∖ {i_0}, and π : (φ_i) ↦ φ_{i_0}.

1. d(K ∪ ∞) − d(T ∪ ∞) = 1 + 2 dim π(Λ_ε(K)) and d(K) − d(T) = dim π(Λ_1(K)) + dim π(Λ_ε(K)).
2. Equivalent families have the same dimensions dim Λ_χ(K') and u_d(K') for all K' ⊂ K.
3. If U_{r−2}(K) ≠ 0, then k is trivial on K.
4. If k is trivial on K, then U_d(K') = Vand_d(K') for all K' ⊂ K and all d, so d(K') = C(|K'|, 2), d(K' ∪ ∞) = |K'| + 2 Σ_{d odd} max(|K'| − 1 − d, 0), and every stage holds for every subnet of K ∪ ∞.
5. If k is not trivial on K, then d(K ∪ ∞) − d(T ∪ ∞) ≤ 2r − 3 for r even and ≤ 2r − 5 for r odd.
6. For r = 5 the 6-net K ∪ ∞ satisfies stage 6 for each of its six classes.

*Proof.* (1) The kernel of π on Λ_χ(K) is Λ_χ(T); use (E1) for K and T.

(2) For fixed j the identity holds for all z, ω. Replacing z by z + f(j) and ω by ω + g(j) changes k_i into k_i + f + λ_i g. Replacing φ_i(t) by φ_i(t − a_i) changes ε_i s_i into ε_i(s_i − a_i ε_i). Both give bijections of the spaces for every K' and do not change leading coefficients.

(3) Let d = r − 2, φ_i = c_i t^d + c'_i t^{d−1} + …, c ≠ 0. Here χ = ε^d, so χ_i φ_i(ε_i s_i) = c_i s_i^d + ε_i c'_i s_i^{d−1} + …. For fixed j the identity is a polynomial identity in z, ω (all degrees are < p). With L_i = z + λ_i ω its part of total degree d − 1 is Σ_i (d c_i k_i(j) + ε_i(j) c'_i) L_i^{d−1} = 0. Since the binomial coefficients C(d − 1, a) are not 0 mod p,

(d c_i k_i(j) + ε_i(j) c'_i)_i ∈ Vand_{d−1}(K) for every j ∈ V.  (E3)

For d = r − 2, c is a non-zero multiple of w by (E2); take c = w. Then d w_i k_i(j) + ε_i(j) c'_i = w_i (a(j) + b(j) λ_i), and k_i = a/d + λ_i b/d − (c'_i/(d w_i)) ε_i.

(4) By part 2 let k = 0. For c ∈ Vand_d(K') the tuple (c_i t^d) lies in Λ_χ(K'), χ = ε^d. So U_d = Vand_d, of dimension max(r' − 1 − d, 0), r' = |K'|, and (E1) gives the dimensions. Increments: without ∞, r' − 1 (allowed: r' − 1). Omitting a row from K' ∪ ∞: 1 + 2·#{d odd, d ≤ r' − 2} = 1 + 2⌊(r' − 1)/2⌋ ≤ r' (allowed: r'). Omitting ∞: see §1.

(5) By part 3 all degrees are ≤ r − 3. So the elements of Λ_ε(K) have degree ≤ D, the largest odd number ≤ r − 3, and dim π(Λ_ε(K)) ≤ D + 1, which is r − 2 for even r and r − 3 for odd r.

(6) If k is trivial, use (4); if not, (5) gives an increment ≤ 5 for each row, and 5 is allowed. For ∞ see §1. ∎

So a violation of stage 5 in a 5-subnet of a net of the family with five rows does not produce a violation of stage 6. This says nothing about higher stages: **stages 7 and 9 do fail in the family** ([CE, §6.3]: order 56, ranks 376 and 327, difference 49 < 50; order 88, ranks 764 and 685, difference 79 < 80). These failures need special k_i, for instance all k_i = 0 but one, which is a multiple of ε_l for another row l; random k_i in the span of the ε_l did not show them.

## 3. More rows

**Theorem VS2.** Let K be a set of r rows of the family, i_0 ∈ K, T = K ∖ {i_0}.

1. If U_d(K) = Vand_d(K) for some d with 2 ≤ d ≤ r − 2, then k is trivial on K.
2. u_d(T) ≤ u_d(K) ≤ u_{d−1}(T) for all d ≥ 1.
3. d(K) − d(T) ≤ r − 1. So no subnet without the class ∞ violates a stage.
4. For r = 6 the increment d(K ∪ ∞) − d(T ∪ ∞) is ≤ 7: stage 7 can fail by at most 1.
5. For r = 7 the increment d(K ∪ ∞) − d(T ∪ ∞) is ≤ 7: stage 8 holds for K ∪ ∞ and each of its classes.

*Proof.* (1) Put e = r − 1 − d ≥ 1. The elements of Λ_{ε^d}(K) of degree < d have degree ≤ d − 2, so c'_i in (E3) depends only on c, and linearly. Write c_i = w_i P(λ_i), deg P ≤ e − 1, and c'_i = d w_i γ_i(P). By (E3) and (E2), for every such P and every j there is a polynomial Q_{j,P} of degree ≤ e with

P(λ_i) k_i(j) + ε_i(j) γ_i(P) = Q_{j,P}(λ_i) for all i ∈ K.  (E4)

By VS1(2) we may replace k_i by k_i + γ_i(1) ε_i; then (E4) for P = 1 says k_i(j) = Q_j(λ_i) with deg Q_j ≤ e. Suppose deg Q_j ≤ s for all j, where 2 ≤ s ≤ e. We show deg Q_j ≤ s − 1 for all j. Take P = λ^{e+1−s} (allowed, as 1 ≤ e + 1 − s ≤ e − 1). By (E4), ε_i(j) γ_i = H_j(λ_i) for all i, where H_j = Q_{j,P} − λ^{e+1−s} Q_j has degree ≤ e + 1, and its coefficient of λ^{e+1} is minus the coefficient of λ^s in Q_j. Let S = {i : γ_i ≠ 0}. All H_j lie in the space 𝓗 of polynomials of degree ≤ e + 1 that vanish at the r − |S| points λ_i, i ∉ S; dim 𝓗 = max(e + 2 − r + |S|, 0) = max(|S| + 1 − d, 0). The vectors (H_j(λ_i))_{i∈S} = (ε_i(j) γ_i)_{i∈S}, j ∈ V, span F^S, because the ε_i are independent. So |S| ≤ dim 𝓗, which for d ≥ 2 forces S = ∅. Then H_j has r > e + 1 zeros, so H_j = 0 and deg Q_j ≤ s − 1. After finitely many steps deg Q_j ≤ 1, i.e. k is trivial.

(2) The first inequality is clear (extend by 0). For the second put δ_i = λ_i − λ_{i_0}. The substitution (z, ω) → (z ∓ λ_{i_0}, ω ± 1) changes s_i into s_i ± δ_i and fixes s_{i_0}. Subtracting the two identities obtained from (φ_i) ∈ Λ_χ(K) gives

Σ_{i≠i_0} χ_i ε_i ψ_i(ε_i s_i) = 0,  ψ_i(t) = φ_i(t + δ_i) − φ_i(t − δ_i).

So (ψ_i) ∈ Λ_{χε}(T). If (φ_i) has maximal degree d ≥ 1 and leading vector c, then (ψ_i) has degree ≤ d − 1 and coefficients 2dδ_i c_i of t^{d−1}. The map c ↦ (2dδ_i c_i)_{i≠i_0} is injective on U_d(K): its kernel consists of vectors supported on i_0, and Σ c_i = 0.

(3) By (E1) and part 2, d(K) − d(T) = u_0(K) + Σ_{d≥1} (u_d(K) − u_{d−1}(T)) − u_{r−2}(T) ≤ u_0(K) = r − 1, as u_d(K) = 0 for d > r − 2.

(4), (5) If k is trivial, use VS1(4). Let k be non-trivial and W = π(Λ_ε(K)); the increment is 1 + 2 dim W. By VS1(3) the odd degrees that occur are 1 and 3.
*r = 6.* dim Vand_3(K) = 2, so u_3(K) ≤ 1 by part 1. The elements of degree ≤ 1 of Λ_ε(K) give polynomials of degree ≤ 1 in W, a space of dimension ≤ 2. So dim W ≤ 2 + 1 = 3.
*r = 7.* W consists of polynomials of degree ≤ 3. Suppose dim W = 4. Then W contains a polynomial of degree 3 and one of degree exactly 2; let φ^1, φ^0 ∈ Λ_ε(K) map to them. Both have maximal degree 3. By (E3) with d = 3 we have, for a = 0, 1, polynomials P_a of degree ≤ 2 and Q^a_j of degree ≤ 3 and constants γ^a_i with P_a(λ_i) k_i(j) + ε_i(j) γ^a_i = Q^a_j(λ_i), and at i_0: P_1(λ_{i_0}) ≠ 0, P_0(λ_{i_0}) = 0, γ^0_{i_0} ≠ 0. Eliminating k_i,

ε_i(j) η_i = H_j(λ_i),  η_i = P_1(λ_i) γ^0_i − P_0(λ_i) γ^1_i,  H_j = P_1 Q^0_j − P_0 Q^1_j, deg H_j ≤ 5.

As in the proof of part 1 with S = {i : η_i ≠ 0}: |S| ≤ max(6 − (7 − |S|), 0) = max(|S| − 1, 0), so S = ∅. But η_{i_0} = P_1(λ_{i_0}) γ^0_{i_0} ≠ 0, a contradiction. So dim W ≤ 3 and the increment is ≤ 7. For ∞ see §1. ∎

The bound in (4) is attained ([CE, Theorem 5], a = 6), so the bound 2r − 3 of VS1(5) is attained for r = 4 (value 5) but not for r = 6 (9 against 7). Another family with stage-5 and stage-7 failures is k_i = ε_{i_0}/(λ_i − λ_{i_0}) for i ≠ i_0, k_{i_0} = 0, with row i_0 omitted (§6).

**Summary for the family** (r rows and ∞, a row omitted):

| rows r | stage | largest excess | |
|---|---|---|---|
| ≤ 3 | ≤ 4 | ≤ 0 | [CE, Theorem 4(3)] |
| 4 | 5 | 1, attained | [CE, Theorems 1 and 4] |
| 5 | 6 | 0 | VS1(6) |
| 6 | 7 | 1, attained | VS2(4) |
| 7 | 8 | 0 | VS2(5) |
| 8 | 9 | ≥ 1 | [CE, Theorem 5]; no upper bound beyond VS1(5) here |
| odd r ≥ 9 | even, ≥ 10 | not known | |

For q = 8 there are at most 8 rows, so for the orders 8p only stages 5, 7 and 9 can fail in this family.

## 4. The stages inside a plane

Let 𝒜 be an affine plane of order n, p ∥ n, with set I of n + 1 classes, and δ(K) = d(K) − C(|K|, 2). By Theorem 1.3 of [`codes.md`](codes.md), δ(K) = δ(I ∖ K) for ∅ ≠ K ≠ I. This also holds for K = ∅: d(I) is n(n + 1) minus the p-rank of the affine plane. In the notation of `codes.md`, §1.2, d(I) = dim V_I + 1 and V_I = {f ∈ H : f(ℓ_∞) = 0} has dimension n(n + 1)/2 − 1, so d(I) = C(n + 1, 2) and δ(I) = 0 = δ(∅).

**Proposition VS3.** Let T ⊂ I, i ∉ T, M = I ∖ (T ∪ {i}).

1. e_T(i) = δ(T ∪ i) − δ(T) = −e_M(i). So an excess at (T, i) is a deficiency of the same size at (M, i): a failure of stage k is the same thing as a strict inequality at stage n + 2 − k for the complementary pair.
2. Along every maximal chain ∅ ⊂ K_1 ⊂ … ⊂ K_{n+1} = I the excesses add up to 0.
3. If |T| = 2, then e_T(i) = 0 if the 3-subnet T ∪ i is special, and −1 if not. So the top stage fails at (M ∪ i, i), |M| = n − 2, iff the 3-subnet I ∖ M is not special, and then rank_p(M ∪ i) − rank_p(M) = 1.

*Proof.* (1) C(|T| + 1, 2) − C(|T|, 2) = |T| gives the first equality. By duality δ(M ∪ i) = δ(T) and δ(M) = δ(T ∪ i). Stage k has |T| = k − 1, so |M| = n + 1 − k and the complementary stage is n + 2 − k. (2) The sum telescopes to δ(I) − δ(∅) = 0. (3) d(T) = 1 and d(T ∪ i) ∈ {2, 3}. By (1), inc_M(i) = n − 2 − e_T(i) is n − 2 or n − 1, and the rank increment is n − inc_M(i). ∎

Part 3 is Proposition 6.7 of [`theorem_u.md`](theorem_u.md), stated for a single pair. Outside a plane there is no such balance: for the 6-net of order 40 of [CE, Corollary 6] d = 11, so the excesses along a chain add up to 11 − 15 = −4.

These rules alone do not connect a failure at a low stage with the top stage. For a 4-set Q ⊂ I and n ≥ 8 the function d_1(K) = C(|K|, 2) + [K = Q or K = I ∖ Q] is supermodular, satisfies the duality, has the values of a plane with all 3-subnets special for |K| ≤ 3, and violates stage 4 at Q. (For incomparable A, B the difference of the two sides for C(|K|, 2) is |A ∖ B|·|B ∖ A| ≥ 1; it is 4(n − 3) if {A, B} = {Q, I ∖ Q}, and otherwise at most one of A, B is Q or its complement.) This is a statement about functions, not about nets.

## 5. Planes with a full group of elations

Let Π be a projective plane of order n, ℓ a line, P ∈ ℓ. The elations with centre P and axis ℓ form a group G(P, ℓ) which acts freely on the n points ≠ P of each line ≠ ℓ through P. Π is *(P, ℓ)-transitive* if |G(P, ℓ)| = n. On the affine plane 𝒜 = Π ∖ ℓ these are the central translations whose direction is the class ∞ of the lines through P.

**Proposition VS4.** Let p ∥ n, let Π be (P, ℓ)-transitive and G = G(P, ℓ). For every two classes i ≠ l of 𝒜 other than ∞:

1. the 3-subnet {∞, i, l} is the 3-net of the Cayley table of G; it is special iff G has a normal subgroup of index p;
2. if G has no normal subgroup of index p, then for each a ∈ {∞, i, l} and M = I ∖ {∞, i, l}: rank_p(M ∪ a) − rank_p(M) = 1. So the top stage fails for these 3·C(n, 2) pairs. In particular 𝒜 violates the revised conjecture at k = n − 1, and at least C(n, 2) triples of points of ℓ are not special.

*Proof.* (1) G fixes every line of ∞ and acts regularly on the n affine points of each of them. A line of class i meets each line of ∞ in one point, so G is regular on X_i and on X_l. Choose a line of X_i and call its point on the line x of ∞ the base point of x; so the points are pairs (x, g), g ∈ G, with h(x, g) = (x, hg), and the X_i-line of (x, g) can be labelled g. The lines of X_l can be labelled so that the X_l-line of (x, g) has the label g u(x), u : X_∞ → G. The lines with the label g_1 in X_i and g_2 in X_l meet in exactly one point, so u is a bijection. Identify X_∞ with G by u: the point (x, g) lies on the lines x, g, gx. This is the net of the Cayley table. By Lemma 11.0 of [`homologies.md`](homologies.md) (Moorhouse 1991, Theorem 4.2) d = 2 + dim Hom(G, F), and Hom(G, F) ≠ 0 iff G has a normal subgroup of index p.
(2) By (1) the 3-subnet is not special, and VS3(3) applies. ∎

**Corollary VS5.** Let p ∥ n. If the top stage holds for every affine plane of order n (for n = 4p: the hypothesis of Theorem C), then in every (P, ℓ)-transitive plane of order n the group G(P, ℓ) has a normal subgroup of index p.

What this does and does not say:

- For n = 4p, Theorem C draws the stronger conclusion that there is no plane at all. So for these orders VS5 adds nothing to Theorem C; VS4 identifies one place where its hypothesis would fail. Like Theorem C, VS5 is conditional and excludes no plane by itself.
- It has content of its own for the orders n = pm not covered by Theorems C and D, for instance n = 24, 40, 56, with G dihedral or one of the groups Z_p ⋊ Z_2^m of §1. There it is of the same kind as Corollary 11.2 of `homologies.md`.
- *The groups for n = 4p.* The 3-subnets {∞, i, l} and a fourth class give a complete mapping of G, so a non-trivial Sylow 2-subgroup of G is not cyclic (Hall and Paige). For p ≥ 5 this leaves G ≅ Z_p × Z_2², where all {∞, i, l} are special, and the dihedral group of order 4p, where none is. For p = 3 there is also A_4, which has a normal subgroup of index 3, so there all {∞, i, l} are special and VS4(2) does not apply.
- *No example can be tested.* No plane of order n ≠ p with p ∥ n is known, and for n = p the group is Z_p. For n a power of p every group of order n has a normal subgroup of index p. So the hypothesis of VS4(2) is satisfied by no known plane; only its two halves (the 3-nets, the duality) can be checked (§6).

**Relation to known results.** We compared VS4 and VS5 with the following.

- G. E. Moorhouse, *Bruck nets, codes, and characters of loops* (1991): Theorem 4.2 is the first half of VS4; Section 5 uses all stages. *Codes of nets with translations* (1991): describes nets with a full group of central translations by difference matrices, and proves lower bounds for ranks of translation nets in which the alternative "G has a normal subgroup of index p or not" occurs (proof of Corollary 4). We did not find the consequence for k = n − 1 in the parts we read.
- A (P, ℓ)-transitive plane is the same as an n × n generalised Hadamard matrix over G with λ = 1. J. L. Hayden, *Generalized Hadamard matrices*, Des. Codes Cryptogr. 12 (1997) 69–73 (only the zbMATH review 0883.05028 read): if the matrix (g_ij) can in addition be normalised so that g_{1i} = g_{i1} = 1 and g_ij = g_ji^{−1}, then G is a 2-group. Without that symmetry condition the review states no restriction. Under it, the planes of VS4(2) with n not a power of 2 do not exist, unconditionally.
- Hall–Paige: no (P, ℓ)-transitive plane of order n ≡ 2 (mod 4), n > 2. So VS4 is empty for these orders.
- Order 12: Z. Janko and Tran van Trung, J. Combin. Theory Ser. A 32 (1982) 401–404, proved that a plane of order 12 has no Klein four-group of collineations. Every G admitted above contains one, so there is no (P, ℓ)-transitive plane of order 12, unconditionally. For n = 12 VS4 is therefore empty.
- The theorems on collineation groups of order n² (relative difference sets with parameters (n, n, n, 1); Dembowski–Piper type (b), Ganley, Jungnickel, Blokhuis–Jungnickel–Schmidt) assume a larger group, of which G(P, ℓ) is only the forbidden subgroup, and mostly that it is abelian. They do not apply to a plane with only G(P, ℓ). We compared the hypotheses only and did not re-read these papers.

We did not find VS4 or VS5 in the papers we read, and could not consult Jungnickel, Math. Z. 167 (1979) 49–60, or Baumert–Hall, J. Combin. Theory Ser. A 14 (1973) 273–280. So we do not claim that they are new; they are short consequences of Moorhouse's theorem and the duality.

## 6. Computer checks

`check_stages.py` (numpy; written from the definitions, without reading the programs of the first derivation) builds the nets, checks that they are nets, and computes ranks by elimination. Output: `check_stages.out`.

**The family.** "Largest increment" is for omitting a row from the net of all rows and ∞.

| n | rows | k_i | dim N | largest increment | allowed |
|---|---|---|---|---|---|
| 40 | 5 | k_2 = ε_4, else 0 | 11 | 5 (the others 3) | 5 |
| 56, 88 | 6 | k_2 = ε_4, else 0 | 16 | **7** | 6 |
| 56, 88 | 7 | k_2 = ε_4, else 0 | 21 | 7 | 7 |
| 88 | 8 | k_2 = ε_4, else 0 | 28 | **9** | 8 |
| 56 | 4 | ε_{i_0}/(λ_i − λ_{i_0}) | 8 | **5** | 4 |
| 56 | 5 | the same | 11 | 5 | 5 |
| 56, 88 | 6 | the same | 16 | **7** | 6 |
| 56, 88 | 7 | the same | 21 | 7 | 7 |
| 88 | 8 | the same | 26 | 7 | 8 |

In the 6-net of order 40 exactly three pairs (subnet, class) violate a stage, all at stage 5. For 84 further members (orders 40 and 56, r = 5, 6, 7: random k_i in the span of the ε_l, random multiples of one ε_l, sums of two families of the pole type, one non-zero k_i, trivial k_i) the bounds of VS1(6), VS2(3), (4), (5) hold; the largest increments of a row are 5, 7, 7 with ∞ and 4, 5, 6 without ∞.

**3-nets of groups.** dim N = 3 for Z_12, Z_2² × Z_3, A_4, Z_20, Z_2² × Z_5, Z_3 × D_8, and dim N = 2 for the dihedral groups of orders 12, 20, 24, 28, for the dicyclic groups of orders 12 and 20, for Z_5 ⋊ Z_4 (faithful) and for S_4 (p = 3, 5, 7 the prime with p ∥ n).

**Planes.** In AG(2, 5) and AG(2, 7) all 3-subnets are special and all rank increments at k = n − 1 are 2, as VS3(3) says. For the two translation planes of order 9 with p = 3, where p² | n and neither the conjecture nor VS3 applies, the numbers are (over all pairs):

| k | AG(2, 9), affine rank 36 | Hall plane, affine rank 40 | n − k + 1 |
|---|---|---|---|
| 3 | 6 (all 360) | 6 (all 360) | 7 |
| 4 | 3 (120), 4 (720) | 3 (40), 4 (800) | 6 |
| 8 | 1 (all 360) | 3 (all 360) | 2 |
| 9 | 1 | 1 | 1 |
| 10 | 0 | 0 | 0 |

All 3-subnets of both planes have dim N = 4. So for p² | n the increment at k = n − 1 is not determined by the 3-subnets, and these planes say nothing about the case p ∥ n.

## 7. Open

- An upper bound for the excess at stage 9, and whether an even stage ≥ 10 can fail in the family (r ≥ 9 needs q ≥ 16, p ≥ 11).
- An excess larger than 1 in any net with p ∥ n and p odd; none is known to us. (For p = 2 there is one: the 6-net of order 14 in §7.1 of the counterexample repository.)
- An upper bound for the number of classes of a net that contains a violating pair. The examples known to us have at most min(q, p) + 1 ≤ √n + 1 classes.
