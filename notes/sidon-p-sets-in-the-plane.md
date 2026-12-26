# Sidon sets of size p in F_p²: a gap theorem for the moments

Throughout, p is an odd prime, V = F_p², u·a is the standard dot product on V, ζ = e^{2πi/p}, and χ is the
quadratic character of F_p (χ(0) = 0).

A set S ⊂ V is a **Sidon set** if the differences a − b of ordered pairs (a, b) ∈ S², a ≠ b, are pairwise
distinct. Since V has p² − 1 nonzero elements and |S|(|S| − 1) of them are differences, |S| ≤ p. For a Sidon
set S with |S| = p put

  D := {a − b : a, b ∈ S, a ≠ b},  T := V ∖ D.

Then |D| = p(p − 1), |T| = p, 0 ∈ T and T = −T (because D = −D). The set {(t, t²) : t ∈ F_p} is a Sidon set of
size p with T = {(0, y) : y ∈ F_p}; a **parabola** below means an image of it under an invertible affine map
of V. An invertible affine map x ↦ Ax + b sends Sidon sets to Sidon sets and T to AT.

## 0. The problem, and what is proved here

**Open problem.** Is every Sidon set of size p in F_p² a parabola?

This is Conjecture 5.3 of Eberhard and Manners [EM]: *"Let G = F_p². Suppose S ⊂ G is a Sidon set of size p.
Then T = G ∖ (S − S) ∪ 0 is a subgroup of order p."* They note that the conclusion makes S a linear image of
the graph of a planar function, hence a parabola by [G], [H], [RS], and they write that they are unable to
solve it. The same problem is Problem 3 of Cilleruelo in [CRS]: *"Let A be a Sidon set in Z_p × Z_p with p
elements. Prove that A = {(f(x), g(x)) : x ∈ Z_p} where 1 ≤ deg(f), deg(g) ≤ 2 and deg(λf(x) + μg(x)) ≥ 1
for any (λ, μ) ≠ (0, 0)."* The only partial result we found is for sets of the special form {(x^r, Q(x))} [AB].

This note does not settle the problem. It proves the following.

* **Theorem 1 (gap).** For every u ≠ 0 the first non-vanishing power sum of the projection u·S has degree
  κ_S(u) ∈ {1, …, ⌊(p − 1)/4⌋} ∪ {(p − 1)/2, p − 1}, and the two large values are characterised.
* **Theorem 2 (criteria).** S is a parabola ⇔ all moments of S of degree ≤ (p − 1)/4 vanish ⇔ |Ŝ(u)|² ≤ p for
  all u ≠ 0 ⇔ more than (p − 1)/4 of the p + 1 directions are regular ⇔ S has no three collinear points.
* **Theorem 3 (shape of a counterexample).** Necessary properties of a Sidon p-set that is not a parabola.

What is known and what is new is stated in §8. All Sidon p-sets for p ≤ 13 are parabolas (§6).

---

## 1. Notation

For u ∈ V ∖ {0} and a finite multiset X of points of V write u·X for the multiset {u·x : x ∈ X} in F_p, and

  μ_j(u) := Σ_{a∈S} (u·a)^j,  F_j(u) := Σ_{t∈T} (u·t)^j  (j ≥ 1), both in F_p.

μ_j and F_j are binary forms of degree j in u = (u₁, u₂); explicitly

  μ_j(u) = Σ_{i=0}^{j} C(j, i) u₁^i u₂^{j−i} m_{i, j−i},  m_{i,l} := Σ_{a∈S} a₁^i a₂^l.  (1.1)

We call the m_{i,l} with i + l = j the **moments of degree j** of S. Since T = −T, F_j = 0 for odd j.

**Fact 1.1.** A binary form of degree j < p over F_p that vanishes at every point of F_p² is the zero
polynomial (its degree in each variable is < p). Since C(j, i) ≢ 0 (mod p) for j < p, (1.1) shows: for j < p,
μ_j(u) = 0 for all u if and only if all moments of S of degree j vanish.

For a multiset C of p elements of F_p let p_j(C) := Σ_{c∈C} c^j and

  κ(C) := min{ j : 1 ≤ j ≤ p − 1, p_j(C) ≠ 0 },  κ(C) := ∞ if there is no such j.

Put κ_S(u) := κ(u·S) and κ_T(u) := κ(u·T). Both depend only on the point of PG(1, p) spanned by u. We call
the p + 1 points of PG(1, p) **directions**; u corresponds to the parallel class of the lines {x : u·x = c},
and u^⊥ := {x : u·x = 0}.

**Fact 1.2 (invariance).** κ(C + c) = κ(C) for every c ∈ F_p, because
p_j(C + c) = Σ_{i=0}^{j} C(j, i) c^{j−i} p_i(C) and p₀(C) = p = 0. Hence for an affine map φ(x) = Ax + b,
κ_{φ(S)}(u) = κ_S(Aᵀu). In particular the multiset of values {κ_S(u) : u a direction} is an affine invariant.

Ŝ(u) := Σ_{a∈S} ζ^{u·a}, T̂(u) := Σ_{t∈T} ζ^{u·t}, ρ(u) := |Ŝ(u)|². Counting differences, for u ≠ 0

  ρ(u) = p + Σ_{g∈D} ζ^{u·g} = p + (Σ_{g∈V} ζ^{u·g} − T̂(u)) = p − T̂(u).  (1.2)

---

## 2. Two lemmas

**Lemma 1 (difference identity).** For u ≠ 0 and j ≥ 1,

  Σ_{i=1}^{j−1} (−1)^{j−i} C(j, i) μ_i(u) μ_{j−i}(u) = −F_j(u).

*Proof.* Σ_{a,b∈S} (u·a − u·b)^j = Σ_{g∈D} (u·g)^j, because the pairs a = b contribute 0 and (a, b) ↦ a − b is a
bijection from the pairs a ≠ b onto D. The right side equals Σ_{g∈V} (u·g)^j − F_j(u), and
Σ_{g∈V} (u·g)^j = p Σ_{c∈F_p} c^j = 0 because u·g takes every value p times. Expanding the left side by the
binomial theorem gives Σ_{i=0}^{j} (−1)^{j−i} C(j, i) μ_i μ_{j−i} with μ₀ = |S| = p = 0 in F_p. ∎

**Lemma 2 (Rédei [R]; see [B, Theorem 3.1]).** Let C be a multiset of p elements of F_p. Then exactly one
of the following holds:
(i) κ(C) = ∞; this happens if and only if all elements of C are equal;
(ii) κ(C) = p − 1; this happens if and only if C = F_p (every element once);
(iii) κ(C) ≤ (p − 1)/2.

Rédei's theorem says: if X^p + g(X) with deg g < p splits into linear factors over F_p, then g is constant,
or g = −X, or deg g ≥ (p + 1)/2. Lemma 2 is this statement after translating deg g into κ by Newton's
identities. We give the short proof for completeness.

*Proof.* Let f(X) := Π_{c∈C} (X − c) = X^p + Σ_{j=1}^{p} (−1)^j e_j X^{p−j}, e_j the elementary symmetric
functions of C. Newton's identities p_j − e₁p_{j−1} + ⋯ + (−1)^{j−1} e_{j−1} p₁ + (−1)^j j e_j = 0 hold for
1 ≤ j ≤ p, and j is invertible for j ≤ p − 1. By induction on j: e_j = 0 for all j < min(κ(C), p), and if
κ := κ(C) ≤ p − 1 then κ e_κ = ±p_κ ≠ 0. So, writing f = X^p + g with deg g < p: g is constant if κ = ∞, and
deg g = p − κ ≥ 1 if κ ≤ p − 1.

If κ = ∞, then f = X^p + c₀ = (X + c₀)^p, so all elements are equal. Conversely, if all elements equal c
then p_j = p c^j = 0 for all j.

Assume κ ≤ p − 1. Every root c of f lies in F_p; if its multiplicity in f is n, then (X − c) divides X^p − X
and (X − c)^{n−1} divides f′. Hence f divides (X^p − X) f′. Now f′ = g′ and X^p − X ≡ −(g + X) (mod f), so

  f divides (g + X) g′.  (2.1)

If κ ≥ (p + 1)/2, then deg g ≤ (p − 1)/2, so deg (g + X) ≤ (p − 1)/2 and deg g′ ≤ (p − 3)/2; the right side of
(2.1) has degree < p = deg f and must be the zero polynomial. If g′ = 0, then g is a polynomial in X^p of
degree < p, i.e. constant, contradicting deg g ≥ 1. So g = −X, f = X^p − X, C = F_p, and κ = p − 1.
Conversely, for C = F_p we have p_j = Σ_{c∈F_p} c^j = 0 for 1 ≤ j < p − 1 and p_{p−1} = −1. ∎

---

## 3. The gap theorem

**Theorem 1.** Let p be an odd prime, S ⊂ F_p² a Sidon set with |S| = p, and u ≠ 0. Then

  κ_S(u) ∈ {1, 2, …, ⌊(p − 1)/4⌋} ∪ {(p − 1)/2, p − 1}.

More precisely, exactly one of the following holds.

(a) κ_S(u) = p − 1. Then every line {u·x = c} contains exactly one point of S, T = u^⊥, and κ_T(u) = ∞.

(b) κ_S(u) = (p − 1)/2. Then every line {u·x = c} contains exactly one point of T, and κ_T(u) = p − 1.

(c) κ_S(u) =: k ≤ (p − 1)/4. Then κ_T(u) = 2k ≤ (p − 1)/2 and F_{2k}(u) = −(−1)^k C(2k, k) μ_k(u)².

*Proof.* If a line contains m points of S, their m(m − 1) differences are distinct nonzero elements of a
one-dimensional subspace, so m(m − 1) ≤ p − 1 and m < p. Hence u·S is not constant and κ_S(u) ≠ ∞ by
Lemma 2(i). By Lemma 2, either κ_S(u) = p − 1 and u·S = F_p, or k := κ_S(u) ≤ (p − 1)/2.

In the first case u·(a − b) ≠ 0 for all a ≠ b in S, so D ∩ u^⊥ = ∅; hence u^⊥ ⊂ T and, both having p elements,
T = u^⊥. Then u·T is constant and κ_T(u) = ∞. This is (a).

In the second case apply Lemma 1. For j < 2k every term μ_i μ_{j−i} (1 ≤ i ≤ j − 1) has i < k or j − i < k, so
F_j(u) = 0. For j = 2k only i = k survives: (−1)^k C(2k, k) μ_k(u)² = −F_{2k}(u). Since 2k ≤ p − 1 < p, the
binomial coefficient is not divisible by p, so F_{2k}(u) ≠ 0 and κ_T(u) = 2k (here 2k ≤ p − 1 is used: κ is
defined through the power sums of degree ≤ p − 1). Now apply Lemma 2 to the p-element multiset u·T (T has
exactly p elements because S is a Sidon set of size p; this is where the hypothesis enters): κ_T(u) = ∞ is
excluded, so either 2k = p − 1 and u·T = F_p, which is (b), or 2k ≤ (p − 1)/2, which is (c).

The three cases exclude each other since ⌊(p − 1)/4⌋ < (p − 1)/2 < p − 1. ∎

*Remarks.* (1) Without the Sidon hypothesis the values strictly between (p − 1)/4 and (p − 1)/2 occur: for
p = 13 the 13-point set {(t³, t)} has κ((1,0)) = 4, and for p = 7 the set {(t³, t)} has κ((1,0)) = 2.
(2) For p = 3 case (c) is empty. For p = 5 Theorem 1 says no more than Lemma 2; the first prime for which a
value allowed by Lemma 2 is excluded is p = 7 (the value 2).

**Definition.** A direction u is **regular** if κ_S(u) ≥ (p − 1)/2 (cases (a), (b)) and **irregular** otherwise
(case (c)). We say u is of type (a), (b), (c) accordingly.

**Proposition 3.1 (regular directions).** For u ≠ 0 the following are equivalent:
(i) κ_S(u) = (p − 1)/2;
(ii) u·T = F_p;
(iii) ρ(tu) = p for all t ∈ F_p^*;
(iv) there are c₀ ∈ F_p and ε ∈ {±1} with #{a ∈ S : u·a = c} = 1 + ε χ(c − c₀) for all c ∈ F_p.
In particular, in a regular direction every line contains at most 2 points of S.

*Proof.* (i) ⇒ (ii) is Theorem 1(b). (ii) ⇒ (i): κ_T(u) = p − 1 by Lemma 2(ii), so we are not in case (a)
(where κ_T = ∞) nor in case (c) (where κ_T ≤ (p − 1)/2).

(ii) ⇔ (iii): let m_c := #{t ∈ T : u·t = c}. By (1.2), ρ(tu) = p − Σ_c m_c ζ^{tc}. As 1 + X + ⋯ + X^{p−1} is the
minimal polynomial of ζ^t, Σ_c m_c ζ^{tc} = 0 if and only if all m_c are equal, i.e. (Σ m_c = p) all equal to 1.

(iv) ⇒ (iii): Ŝ(tu) = Σ_c (1 + ε χ(c − c₀)) ζ^{tc} = ε ζ^{t c₀} χ(t) G with G := Σ_c χ(c) ζ^c the quadratic Gauss
sum, and |G|² = p.

(iii) ⇒ (iv): let n_c := #{a ∈ S : u·a = c} and α := Ŝ(u) = Σ_c n_c ζ^c ∈ Z[ζ]. The Galois conjugates of α are
the Ŝ(tu), t ∈ F_p^*, so α·conj(α) = p and every conjugate of α has absolute value √p. The only prime ideal of
Z[ζ] above p is 𝔭 = (1 − ζ), with 𝔭^{p−1} = (p) and conj(𝔭) = 𝔭. From (α)(conj α) = 𝔭^{p−1} and
(conj α) = conj((α)) we get (α) = 𝔭^{(p−1)/2}. Also G² = χ(−1) p, so (G) = 𝔭^{(p−1)/2}. Thus α/G is a unit of
Z[ζ] all of whose conjugates have absolute value 1, hence a root of unity (Kronecker), i.e. α = ε ζ^{c₀} G
with ε ∈ {±1}, c₀ ∈ F_p. Then Σ_c (n_c − ε χ(c − c₀)) ζ^c = 0, so n_c − ε χ(c − c₀) is a constant, and summing over c
(Σ n_c = p, Σ χ = 0) shows that the constant is 1.

The last sentence: 1 point per line in type (a), at most 1 + 1 in type (b). ∎

---

## 4. Criteria

**Theorem 2.** Let p be an odd prime and S ⊂ F_p² a Sidon set with |S| = p. The following are equivalent.

1. S is a parabola.
2. T is a subgroup of V (equivalently, a line through 0).
3. Some direction is of type (a): the lines of one parallel class each meet S in exactly one point.
4. Every direction is regular. Equivalently: all moments of S of degree 1, …, ⌊(p − 1)/4⌋ vanish, i.e.
   Σ_{a∈S} P(a) = 0 for every polynomial P in two variables with 1 ≤ deg P ≤ (p − 1)/4.
5. ρ(u) = |Ŝ(u)|² ≤ p for all u ≠ 0.
6. More than (p − 1)/4 of the p + 1 directions are regular.
7. No three points of S are collinear.

The equivalence of 1, 2, 3 is known ([EM, §5], resting on [G], [H], [RS]); it is included because the other
implications pass through it.

*Proof.* (1) ⇒ (2): for S = {(t, t²)} the differences are (d, d(2t + d)) with d ≠ 0, so T = {(0, y)}; an affine
map x ↦ Ax + b replaces T by AT.

(2) ⇒ (3): a subgroup of order p of V is a line through 0, so T = u^⊥ for some u ≠ 0; then u·(a − b) ≠ 0 for
a ≠ b in S, and u·S = F_p.

(3) ⇒ (1): choose v with u, v linearly independent; in the coordinates (u·x, v·x), S = {(x, f(x)) : x ∈ F_p}
for a function f : F_p → F_p. For d ≠ 0 the differences (d, f(x + d) − f(x)), x ∈ F_p, are distinct, so
x ↦ f(x + d) − f(x) is a bijection: f is a planar function. Planar functions on F_p are quadratic polynomials
(Gluck [G], Hiramine [H], Rónyai–Szőnyi [RS]); the leading coefficient is nonzero (an affine f is not
planar), so S is a parabola.

(1) ⇒ (4): by Fact 1.2 it suffices to take S = {(t, t²)}. For u = (u₁, u₂), μ_j(u) = Σ_t (u₂t² + u₁t)^j is a sum
over F_p of a polynomial in t of degree ≤ 2j, hence 0 whenever 2j < p − 1. So κ_S(u) ≥ (p − 1)/2 for all u.

(4) ⇒ (3): if no direction is of type (a), then by (4) all are of type (b), so T̂(u) = 0 for all u ≠ 0 by
Proposition 3.1 and (1.2). By Fourier inversion the indicator function of T is then constant on V, which is
impossible for 0 < |T| < p².

The two forms of (4) are equivalent: by Theorem 1, u is regular if and only if μ_j(u) = 0 for all
1 ≤ j ≤ (p − 1)/4. By Fact 1.1 this holds for all u if and only if all moments of degree 1, …, ⌊(p − 1)/4⌋
vanish; and Σ_{a∈S} P(a) is P(0)·p = 0 plus a linear combination of moments of degrees 1, …, deg P. (For p = 3
the condition is empty, and indeed every Sidon 3-set — three non-collinear points — is a parabola.)

(1) ⇒ (5): by (4), (3) and Proposition 3.1(iii), one direction is of type (a), where Ŝ(tu) = 0 for t ≠ 0, and
the others are of type (b), where ρ(tu) = p.

(5) ⇒ (3): the autocorrelation r(g) := #{(a, b) ∈ S² : a − b = g} is p at g = 0, 1 on D and 0 elsewhere, and
ρ = r̂. So Σ_{u∈V} ρ(u) = p²·r(0) = p³ and Σ_{u∈V} ρ(u)² = p² Σ_g r(g)² = p²(p² + p(p − 1)) = 2p⁴ − p³. With
ρ(0) = p² this gives Σ_{u≠0} ρ(u) = p³ − p², Σ_{u≠0} ρ(u)² = p⁴ − p³ and therefore

  Σ_{u≠0} ρ(u)(ρ(u) − p) = 0.

If ρ ≤ p on V ∖ {0}, every term is ≤ 0, so ρ(u) ∈ {0, p} for all u ≠ 0. Not all values are p, because
p(p² − 1) ≠ p³ − p². So Ŝ(u) = 0 for some u ≠ 0, i.e. u·S is equidistributed, which is (3).

(4) ⇒ (6) is trivial. (6) ⇒ (3): suppose (3) fails. Then (4) fails, so k₀ := min_u κ_S(u) ≤ (p − 1)/4. For
1 ≤ j < k₀ the form μ_j vanishes on F_p², hence is the zero polynomial (Fact 1.1), and μ_{k₀} is a nonzero
binary form of degree k₀. It has at most k₀ zeros in PG(1, p). Every regular direction u has κ_S(u) > k₀, so
it is a zero of μ_{k₀}. So there are at most k₀ ≤ (p − 1)/4 regular directions, contradicting (6).

(1) ⇒ (7): a line meets an irreducible conic in at most 2 points.

(7) ⇒ (1): for p = 3 every Sidon 3-set is a parabola; let p ≥ 5. S is a p-arc of PG(2, p). For q odd, every
q-arc of PG(2, q) is contained in a (q + 1)-arc (Segre [Se2], with an amendment by Büke [Bü]; see [BL, §4]),
and every (q + 1)-arc is an irreducible conic (Segre [Se1]). So S = C ∖ {P} for an irreducible conic C with
p + 1 points and a point P ∈ C.

If P is on the line at infinity ℓ, then C ∩ ℓ = {P}, ℓ is the tangent of C at P, and the affine part S of C is
a parabola (in suitable affine coordinates C is y = x²).

If P is affine, C has no point on ℓ. Then the pole z of ℓ is an affine point not on C, and the affine equation
of C in coordinates centred at z has no linear terms, so C = 2z − C. The map x ↦ 2z − x has no fixed point
on C, so the p + 1 points of C form (p + 1)/2 pairs {x, 2z − x}. Removing P leaves (p − 1)/2 ≥ 2 complete pairs
{x, x′}, {y, y′} inside S. Then x + x′ = y + y′ = 2z, so x − y = y′ − x′ with x ≠ y and (x, y) ≠ (y′, x′),
contradicting the Sidon property. ∎

*Remark.* Each of the conditions 3–7 uses the Sidon hypothesis: an ellipse minus a point is a p-arc that is
not a Sidon set, and the graph of a non-quadratic function has a direction with one point per line.

**Corollary 4.1.** Let S ⊂ F_p² be a Sidon set of size p all of whose moments of degree 1, …, ⌊(p − 1)/4⌋ vanish.
Then S is a parabola. In particular, for p = 5 and p = 7 a Sidon p-set with Σ_{a∈S} a = 0 is a parabola.

---

## 5. The shape of a counterexample

**Theorem 3.** Let S ⊂ F_p² be a Sidon set with |S| = p that is not a parabola, and k₀ := min_u κ_S(u). Then:

(a) 1 ≤ k₀ ≤ (p − 1)/4; in particular p ≥ 5.

(b) Σ_{a∈S} P(a) = 0 for every polynomial P with 1 ≤ deg P < k₀, and Σ_{t∈T} P(t) = 0 for every P with
  1 ≤ deg P < 2k₀. Consequently every plane curve of degree < k₀ that contains all points of S but one contains
  S.

(c) As polynomials in u, F_{2k₀} = −(−1)^{k₀} C(2k₀, k₀) μ_{k₀}² ≠ 0. For k₀ = 1 this reads
  Σ_{t∈T} t ⊗ t = 2 σ ⊗ σ with σ := Σ_{a∈S} a ≠ 0.

(d) No direction is of type (a); at most k₀ directions are regular, and they are zeros of μ_{k₀}. So at least
  p + 1 − ⌊(p − 1)/4⌋ directions are irregular. S contains three collinear points.

(e) T is a set of p points, not a line, such that for every u ≠ 0 either u·T = F_p or the first non-vanishing
  power sum of u·T has even degree ≤ (p − 1)/2; the first alternative occurs for at most k₀ directions.

(f) For every u ≠ 0, with κ := κ_S(u) and m := |T ∩ u^⊥| − 1,

   Π_{t=1}^{p−1} ρ(tu) = p^{2κ} w² for an integer w ≥ 1 prime to p,  and  p^{2κ/(p−1)} ≤ p (p − 1 − m)/(p − 1).

(g) p ≥ 7.

*Proof.* (a) By Theorem 2, (4) ⇒ (1), some direction is irregular; apply Theorem 1(c). For p = 3 there is no
integer k with 1 ≤ k ≤ (p − 1)/4.

(b) For 1 ≤ j < k₀ the form μ_j vanishes on F_p², so all moments of S of degree j vanish (Fact 1.1), and
Σ_{a∈S} P(a) = P(0)·p + (combination of moments of degrees 1, …, deg P) = 0. By (d) below no direction is of
type (a), so by Theorem 1 κ_T(u) is 2κ_S(u) ≥ 2k₀ or p − 1 > 2k₀ for every u ≠ 0. Hence F_j vanishes on F_p² for
1 ≤ j < 2k₀, and since 2k₀ < p the same argument applies to T. Finally, if deg P < k₀ and P vanishes on
S ∖ {a₀}, then P(a₀) = Σ_{a∈S} P(a) = 0 (if P is constant this is trivial).

(c) Both sides are forms of degree 2k₀ < p, so by Fact 1.1 it suffices that they agree at every u ≠ 0. If
κ_S(u) = k₀ this is Theorem 1(c). If κ_S(u) > k₀ then μ_{k₀}(u) = 0, and F_{2k₀}(u) = 0 because κ_T(u) > 2k₀ as in
(b). μ_{k₀} ≠ 0 at a point where the minimum k₀ is attained. For k₀ = 1: μ₁(u) = u·σ and the identity is
Σ_{t∈T} (u·t)² = 2(u·σ)²; as p is odd, a quadratic form determines its symmetric tensor.

(d) Type (a) is excluded by Theorem 2, (3) ⇒ (1). The count is the proof of (6) ⇒ (3) in Theorem 2. The last
claim is Theorem 2, (7) ⇒ (1).

(e) T is not a line by Theorem 2, (2) ⇒ (1). The rest is Theorem 1(b), (c) and (d).

(f) By (d), κ ≤ (p − 1)/2 < p − 1. Let n_c := #{a ∈ S : u·a = c} for c ∈ {0, …, p − 1}, α := Ŝ(u) = Σ_c n_c ζ^c
and π := 1 − ζ. Expanding ζ^c = (1 − π)^c gives α = Σ_{j=0}^{p−1} (−π)^j b_j with b_j := Σ_c n_c C(c, j) ∈ Z. Here
b₀ = p. For 1 ≤ j ≤ p − 1, C(X, j) = X(X − 1)⋯(X − j + 1)/j! is a polynomial of degree j without constant term,
with p-integral coefficients and leading coefficient 1/j!; so modulo p, b_j is a combination of the power
sums p₁, …, p_j of u·S in which p_j has coefficient 1/j!. Hence b_j ≡ 0 (mod p) for 1 ≤ j < κ and
b_κ ≡ μ_κ(u)/κ! ≢ 0 (mod p). Let v be the π-adic valuation, v(p) = p − 1. The terms with j < κ have valuation
≥ p − 1 > κ, the term j = κ has valuation exactly κ, the terms with j > κ have valuation > κ. So v(α) = κ. As
(π) is the only prime above p and has norm p, the norm N(α) = Π_{t=1}^{p−1} Ŝ(tu) ∈ Z equals ±p^κ w with p ∤ w,
w ≥ 1, and Π_t ρ(tu) = |N(α)|² = p^{2κ} w².

Next, Σ_{t∈F_p} ρ(tu) = p Σ_c n_c² and Σ_c n_c² = Σ_c n_c + Σ_c n_c(n_c − 1) = p + |D ∩ u^⊥| = p + (p − 1 − m), so
Σ_{t≠0} ρ(tu) = p(p − 1 − m). The inequality between the geometric and arithmetic means of the p − 1 numbers
ρ(tu) gives (p^{2κ} w²)^{1/(p−1)} ≤ p(p − 1 − m)/(p − 1).

(g) Let p = 5. By (a), k₀ = 1, so by (c) Σ_{t∈T} (u·t)² = 2(u·σ)² as quadratic forms in u. T = {0, ±t₁, ±t₂} with
t₁, t₂ linearly independent (otherwise the 5 points of T lie on a line through 0, and T is that line). So
the left side is 2(x² + y²) in the coordinates x = u·t₁, y = u·t₂, a form of rank 2, while the right side has
rank ≤ 1. ∎

*Remark 5.1.* The argument for (f) applies to any p-point set and any u with κ_S(u) < p − 1; with m ≥ 0 it
gives κ_S(u) ≤ (p − 1)/2 for Sidon p-sets without Rédei's lemma, and shows that directions u for which u^⊥
contains many points of T have small κ_S(u).

*Remark 5.2 (one direction is not enough).* The conditions that a single projection imposes are
satisfiable: for instance the line counts n = (2, 1, …, 1, 0) (one line with two points, one empty line) are
compatible with all identities of Lemma 1 for that u, with u·T = {0 (p − 2 times), c, −c}. This particular
pattern is excluded by (c) for p ≥ 5: there μ₁(u) ≠ 0, so k₀ = 1; T = (u^⊥ ∖ {±y}) ∪ {±z} with y ∈ u^⊥ ∖ {0} and
z ∉ u^⊥; and Σ_{t∈T} t ⊗ t = 2(z ⊗ z − y ⊗ y) (because Σ_{x∈u^⊥} x ⊗ x = 0 for p > 3) has rank 2, not ≤ 1. A proof of
the conjecture has to couple different directions.

*Remark 5.3.* If A ⊂ F_p² is a Sidon p-set all of whose moments of degree < (p − 1)/2 vanish, then A is a
parabola by Corollary 4.1. This applies to the sets of Theorem M of the companion note "Sidon sets and
4-nets of prime order" in the case ord_p(−3) = (p − 1)/2 (that theorem is not rechecked here).

---

## 6. Computations

`verify.py` and `enum_sidon.c` in this folder (single thread; written independently of the scripts of the
first draft).

* `enum_sidon.c` enumerates all Sidon p-sets in F_p² containing (0,0), (1,0), (0,1); every Sidon p-set with
  p ≥ 3 is affinely equivalent to one of these (it has three non-collinear points). Number of sets:
  p = 3: 1; p = 5: 3; p = 7: 5; p = 11: 9; p = 13: 11. In every case T is a line and S has no three collinear
  points. This is the number p − 2 of parabolas through three given non-collinear points (one for each
  point at infinity other than the directions of the three sides). So the conjecture holds for p ≤ 13.
* `verify.py` checks: Lemma 2 for all multisets of size p, p ≤ 11; Lemma 1 in its formal version for random
  p-sets; Theorem 1, Proposition 3.1 and every item of Theorem 2 on parabolas and random affine images for
  p ≤ 17 (the types are: (a) once, (b) p times); the examples of the remarks after Theorems 1 and 2; that
  the graphs of functions which are Sidon sets are exactly the quadratics for p = 5, 7; and the valuation
  statement and the inequality of Theorem 3(f) for all multisets of size p (p = 5, 7) and random ones
  (p = 11, 13).

Since no Sidon p-set other than a parabola is known, Theorem 3 and case (c) of Theorem 1 cannot be tested on
an example; only their ingredients are tested.

---

## 7. What is not proved

* The conjecture itself: nothing here excludes irregular directions (type (c)). Equivalently, it is not
  shown that the moments of S of degree ≤ (p − 1)/4 vanish; not even Σ_{a∈S} a = 0 is shown for general p.
* The bound (p − 1)/4 comes from applying Rédei's lemma to single projections of T. For p ≡ 1 (mod 4) the
  symmetric multiset {0} ∪ 2·{nonzero squares} has κ = (p − 1)/2, so the bound cannot be improved by an
  argument that uses only one projection of T.
* The computations cover p ≤ 13 only.

---

## 8. Relation to the literature

* The problem is Conjecture 5.3 of [EM] and Problem 3 of [CRS] (both quoted in §0), and is open as far as we
  could determine. We went through the papers that cite [EM] according to Semantic Scholar (17 entries,
  December 2026) and searched arXiv; none of them treats Sidon p-sets in F_p². Ruzsa's survey "Sidon sets
  from Erdős and Turán to yesterday" (J. London Math. Soc., 2026) cites [EM]; we could not read its full
  text.
* Known: the equivalence of 1, 2, 3 in Theorem 2 ([EM, §5]; the step from a planar function to a quadratic
  is [G], [H], [RS]). [AB] prove necessary conditions for a polynomial P to be the first coordinate of a
  Sidon q-set {(P(x), Q(x))} in F_q², and that {(x^r, Q(x))} with gcd(r, p − 1) = 1 is a Sidon set in F_p² only
  for Q(x^k) quadratic (kr ≡ 1 mod p − 1), which is again the planar-function theorem.
* Lemma 2 is Rédei's theorem on lacunary polynomials in the prime case [R], [B, Theorem 3.1]; the theorem of
  Segre used for criterion 7 is classical.
* We did not find Theorem 1, Proposition 3.1, the criteria 4–7 of Theorem 2, or Theorem 3 in the literature.
  Their proofs are short once Lemma 1 is combined with Rédei's theorem applied to T as well as to S.

---

## References

[AB] M. Afifurrahman, A. Barra, Determining Sidon polynomials on Sidon sets over F_q × F_q, arXiv:2111.08886.
[B] A. Blokhuis, Combinatorial problems in finite geometry and lacunary polynomials, Proceedings of the International Congress of Mathematicians (Beijing, 2002), Vol. III; arXiv:math/0304463.
[BL] S. Ball, M. Lavrauw, Planar arcs, J. Combin. Theory Ser. A 160 (2018); arXiv:1705.10940.
[Bü] M. Büke, Sui q-archi di un piano di Galois d'ordine q, Atti Accad. Naz. Lincei Rend. Cl. Sci. Fis. Mat. Nat. 57 (1974), 355–359.
[CRS] P. Candela, J. Rué, O. Serra, Memorial to Javier Cilleruelo: a problem list, Integers 18 (2018), #A28.
[EM] S. Eberhard, F. Manners, The apparent structure of dense Sidon sets, Electron. J. Combin. 30 (2023), no. 1, #P1.33; arXiv:2107.05744.
[G] D. Gluck, A note on permutation polynomials and finite geometries, Discrete Math. 80 (1990), no. 1, 97–100.
[H] Y. Hiramine, A conjecture on affine planes of prime order, J. Combin. Theory Ser. A 52 (1989), no. 1, 44–50.
[R] L. Rédei, Lückenhafte Polynome über endlichen Körpern, Birkhäuser, 1970 (English: Lacunary Polynomials over Finite Fields, North-Holland, 1973).
[RS] L. Rónyai, T. Szőnyi, Planar functions over finite fields, Combinatorica 9 (1989), no. 3, 315–320.
[Se1] B. Segre, Ovals in a finite projective plane, Canad. J. Math. 7 (1955), 414–416.
[Se2] B. Segre, Curve razionali normali e k-archi negli spazi finiti, Ann. Mat. Pura Appl. 39 (1955), 357–379.
