# Sidon sets and 4-nets of prime order III: multiplier groups of index 3, and linear images

This note continues `sidon-sets-and-4-nets.md` ([SN]) and `sidon-sets-and-4-nets-2.md` ([SN2]) and uses
`sidon-p-sets-in-the-plane.md` ([GAP]). Its sections are numbered 17–26, so that references do not collide
with §1–§8 of [SN] and §9–§16 of [SN2]; (S1)–(S4), "Theorem M", "Corollary 2.1" refer to [SN], and
"Proposition P", "Theorem S", "Lemma G", "Lemma T", (E), (12.1) and the statements 12.1–14.1 refer to [SN2].
Results of this note are Theorems Q, I, J and the statements numbered 18.1–23.3.

Notation is that of [SN2]. Throughout, p ≥ 5 is prime, V = F_p^d, ζ = e^{2πi/p}, ψ(x) = ζ^x, A ⊂ V is a set with
|A| = p, S(u) = S_A(u) = Σ_{a∈A} ψ(u·a), ρ = |S|², and σ_t (t ∈ F_p^*) is the automorphism ζ ↦ ζ^t of Q(ζ), so that
σ_t(S(u)) = S(tu). χ is the quadratic character, Q ⊂ F_p^* the group of nonzero squares, and for p ≡ 1 (mod 3),
C ⊂ F_p^* denotes the group of nonzero cubes, which is the unique subgroup of index 3. A *parabola* is an image
of {(t, t²) : t ∈ F_p} ⊂ F_p² under an invertible affine map.

---

## 17. Statements

**Definition.** Let H be a subgroup of F_p^*. The set A has *property (Ξ_H)* if for every u ∈ V with S(u) ≠ 0
there are c(u) ∈ F_p and a homomorphism ξ_u : H → {±1} such that R := ζ^{−c(u)} S(u) satisfies

  σ_h(R) = ξ_u(h) R  for all h ∈ H.

This is the conclusion of [SN2, Theorem S (b)] with the hypotheses removed: if A is a Sidon set and (E) holds
with μ + ν = −2, μ ≠ −1, then A has (Ξ_H) for H = ⟨−μ, −ν⟩, with c(u) = γ(u). A second source of (Ξ_H) is
Corollary 23.2. The following facts are immediate.

 (Ξ1) If H′ ⊂ H, then (Ξ_H) implies (Ξ_{H′}), with the same c(u) and with ξ_u restricted to H′.
 (Ξ2) If H ≠ {1}, then c(u) and ξ_u are unique: if ζ^{−c}S(u) and ζ^{−c′}S(u) both satisfy the condition, then for
   h ∈ H ∖ {1} the quotient ζ^{c−c′} is mapped by σ_h to ± itself, so ζ^{(h−1)(c−c′)} = ±1 and c = c′. Consequently
   c(tu) = t c(u) and ξ_{tu} = ξ_u for t ∈ F_p^* (apply σ_t).
 (Ξ3) (Ξ_H) is invariant under invertible affine maps x ↦ Lx + t of V: S_{LA+t}(u) = ψ(u·t) S_A(Lᵀu).
 (Ξ4) Let W be the direction space of the affine hull of A, a₀ ∈ A, and φ : F_p^{d′} → W a linear isomorphism.
   Then A′ := φ^{−1}(A − a₀) ⊂ F_p^{d′} has (Ξ_H) if A has: every u′ ∈ F_p^{d′} is u′·x = u·φ(x) for some u ∈ V, and then
   S_{A′}(u′) = ψ(−u·a₀) S_A(u). A′ is a Sidon set if A is, and its affine hull is F_p^{d′}.

**Theorem Q** (squares). Let p ≥ 11, let A ⊂ F_p^d be a Sidon set with |A| = p, and assume (Ξ_H) for a subgroup
H ⊇ Q. Then A is contained in a 2-dimensional affine subspace and is a parabola there.

This is [SN2, Theorem S (c)] with (E) replaced by (Ξ_H); the proof is that of [SN2, §13], see §18.

**Theorem I** (cubes, reduction to a plane). Let p ≥ 31 be a prime with p ≡ 1 (mod 3), and let A ⊂ F_p^d be a
Sidon set with |A| = p that has property (Ξ_C). Then A is contained in a 2-dimensional affine subspace.

**Theorem J** (cubes, in the plane). Let p ≡ 1 (mod 3) be prime and let A ⊂ F_p² be a Sidon set with |A| = p that
has property (Ξ_C). Then A is a parabola.

By (Ξ1) both theorems apply when (Ξ_H) holds for some H ⊇ C. Theorem J has no restriction on p; it rests on
the gap theorem of [GAP] and on Segre's theorem on arcs (through [GAP, Theorem 2]). Theorem I is
self-contained modulo [SN], [SN2].

**Corollary I–J** (nets). Let a 4-net of prime order p ≥ 31 be embedded as a zero-sum orthogonal array on
(A₁, …, A₄) ⊂ F_p^d by d relations that are independent modulo constant tuples [SN, §1.4]. Assume A₁ is a Sidon
set, A₂ is a translate of A₁, A₃, A₄ are translates of μA₁, νA₁ (μ, ν ∈ F_p^*), and ⟨−μ, −ν⟩ has index 3 in F_p^*.
Then d = 2, A₁ is a parabola, and χ(μν) = 1.

Together with [SN2, Corollary (nets)] this gives the same conclusion whenever [F_p^* : ⟨−μ, −ν⟩] ≤ 3 (and p ≥ 31
if the index is 3). For the configuration (A, A, A, B) of [SN, Theorem M] (B = −3A, (μ, ν) = (1, −3)) the primes
with [F_p^* : ⟨−1, 3⟩] = 3 are p = 67, 103, 151, 367 below 400; so of the primes listed as not covered in
[SN2, §9] there remain 61, 73, 193, 271, 307, 313.

The third result extends Lemma G from scalars to linear maps.

**Proposition 23.1 / Corollary 23.2** (§23). Let M, N ∈ GL(V), c ∈ V, and assume A + A = (−M)A + (−N)A + c as
multisets; this holds if there is a zero-sum orthogonal array on (A + t₁, A + t₂, MA + t₃, NA + t₄). Let
G := ⟨−M, −N⟩ ⊂ GL(V). Then for every g ∈ G and every u ∈ V, S_{gA}(u) = ±ζ^j S_A(u) for some sign and some j ∈ F_p
depending on g and u. Consequently A has property (Ξ_{H₀}) for H₀ := {h ∈ F_p^* : h·id ∈ G}.

A is not assumed to be a Sidon set here, and M, N need not commute. With Theorems Q, I, J this gives
Corollary 23.3: if moreover A is a Sidon set, the array is an embedding of a net as above, and H₀ ⊇ Q (p ≥ 11)
or H₀ ⊇ C (p ≥ 31), then d = 2 and A is a parabola.

*Not covered.* Theorem I for p = 13, 19 (Remark 24.1); multiplier groups of index ≥ 4 (Remark 24.2);
Theorem Q for p ∈ {5, 7} with H = Q (Remark 24.3).

---

## 18. Proof of Theorem Q; fibres in a direction

*Proof of Theorem Q.* By (Ξ3), (Ξ4) we may assume that the affine hull of A is V. As H ⊇ Q ≠ {1}, c(u) and ξ_u
are unique by (Ξ2); write γ(u) := c(u). The last paragraph of [SN2, §11] derives the fibre statements of
[SN2, Theorem S (b)] from σ_h(R) = ξ_u(h)R alone. With these, [SN2, §13] applies word for word, with three
changes. (1) The reduction to the span of A in the first paragraph of §13 is replaced by (Ξ3), (Ξ4).
(2) Lemma 13.2, which uses μ and ν, serves only to give p ≥ 11 in the proof of Proposition 13.3; here p ≥ 11
is a hypothesis. (3) The computation of χ(μν) at the end of the proof of (c) is not needed. Every other step
of Lemma 13.1, Proposition 13.3, Lemma 13.4 and the proof of (c) uses only: the fibre statements, the
relations γ(tu) = tγ(u), ξ_{tu} = ξ_u of (Ξ2), Lemma T, Lemma 12.1, (12.1), (S2), (S3), and the theorem on
planar functions. ∎

In §§18–21: p ≡ 1 (mod 3), e := (p − 1)/3, H := C is the group of order e, A is a Sidon set with (Ξ_C), and (after
(Ξ3), (Ξ4)) the affine hull of A is V = F_p^d; so for u ≠ 0 the function a ↦ u·a is not constant on A. As p − 1 is
even and 3 is odd, e is even; so −1 ∈ C. Let C₀ = C, C₁, C₂ be the cosets of C in F_p^*. By (S3), d ≥ 2.

A *hyperplane* is an affine hyperplane {x : u·x = j}, u ≠ 0. The hyperplanes with a fixed u up to scalars form
a parallel class, called the *direction* F_p u; there are (p^d − 1)/(p − 1) directions. For u ≠ 0 let
n_j := #{a ∈ A : u·a = j} and

  w(u) := Σ_{t∈F_p^*} ρ(tu)(ρ(tu) − p),  F₃(u) := Σ_{j∈F_p} n_j(n_j − 1)(n_j − 2).

Both depend only on the direction. As x(x − p) ≥ −p²/4 for real x,

  w(u) ≥ −p²(p − 1)/4  for every u ≠ 0.   (18.1)

**Lemma 18.1** (fibres). Let p ≥ 13 and u ≠ 0.

 (i) If S(u) = 0, every hyperplane of direction u contains exactly one point of A. If S(u) ≠ 0 and ξ_u ≠ 1,
   every hyperplane of direction u contains at most 2 points of A.
 (ii) If a hyperplane of direction u contains at least 4 points of A, then it contains exactly e + 1 or
   2e + 1 points of A, and every other hyperplane of direction u contains at most 2. Such hyperplanes are
   called *heavy*.
 (iii) If a hyperplane of direction u contains exactly 3 points of A, then exactly e hyperplanes of direction
   u contain 3 points, one contains 1 point, and the others none; F₃(u) = 2(p − 1) and w(u) = 4p²(p − 1). Such
   directions are called *triple directions*; they contain no heavy hyperplane.

*Proof.* Recall that Σ_j b_j ζ^j = 0 with b_j ∈ Q holds iff all b_j are equal. If S(u) = 0, all n_j are equal, so
n_j = 1. Let S(u) ≠ 0, take c(u), ξ_u, R from (Ξ_C) and put m_j := n_{c(u)+j}; then R = Σ_j m_j ζ^j and
σ_h(R) = Σ_j m_{j/h} ζ^j.

If ξ_u(h) = −1 for some h ∈ C, then m_{j/h} + m_j is a constant κ with pκ = 2p; so κ = 2 and all m_j ≤ 2. This
proves (i).

If ξ_u = 1, then for h ∈ C the numbers m_{j/h} − m_j are equal to a constant with sum 0; so m is constant on each
coset C_i, with value a_i say, and m₀ + e(a₀ + a₁ + a₂) = p = 3e + 1. Let s := a₀ + a₁ + a₂. Then s ≤ 3, and s = 0 is
excluded (u·a would be constant on A). So:
 s = 3: m₀ = 1 and (a₀, a₁, a₂) is a permutation of (3, 0, 0) or of (2, 1, 0) ((1, 1, 1) gives R = 0);
 s = 2: m₀ = e + 1 and all a_i ≤ 2;
 s = 1: m₀ = 2e + 1 and all a_i ≤ 1.
As e + 1 ≥ 4 (this is p ≥ 13), a hyperplane with at least 4 points occurs only for s ∈ {1, 2} and is the
hyperplane u·x = c(u); this is (ii). A hyperplane with exactly 3 points occurs only when (a₀, a₁, a₂) is a
permutation of (3, 0, 0); then the counts in (iii) and F₃(u) = e·3·2·1 = 2(p − 1) are clear.

For w(u) in case (iii), let η_i := Σ_{j∈C_i} ζ^j and θ_i := 1 + 3η_i (i = 0, 1, 2). These are real because −1 ∈ C,
and θ₀ + θ₁ + θ₂ = 3 + 3·(−1) = 0. If a_i = 3, then R = θ_i and σ_t(R) = θ_{i′} for t ∈ C_{i′−i} (indices mod 3). So
ρ(tu) = |σ_t(R)|² takes each of the values θ₀², θ₁², θ₂² for exactly e values of t. By (12.1),
e(θ₀² + θ₁² + θ₂²) = Σ_{t≠0} ρ(tu) = p(Σ_j n_j² − p) = p(1 + 9e − p) = 6ep, so Σ_i θ_i² = 6p. For three real numbers
with sum 0, Σθ_i⁴ = (Σθ_i²)²/2 = 18p². Hence w(u) = e(18p² − p·6p) = 12ep² = 4p²(p − 1). ∎

So the only information on the cubic periods η_i that is used is Ση_i = −1 and the value of Σθ_i²; the
representation 4p = L² + 27M² does not enter.

---

## 19. Flats of codimension 2 and 3

A *flat* is an affine subspace of V. In this section p ≥ 31, i.e. e ≥ 10 (e is even, e = 8 gives p = 25).

**Lemma 19.1.** Let d ≥ 3 and let F be a flat of codimension 2. Then |F ∩ A| ∈ {0, 1, 2, e + 1}.

*Proof.* Let f := |F ∩ A|. The p + 1 hyperplanes containing F partition V ∖ F.

*f ≥ 4.* Each of these hyperplanes contains at least 4 points of A, hence e + 1 or 2e + 1 by Lemma 18.1 (ii).
Let b be the number of those with 2e + 1 points. Counting the points of A outside F,
(p + 1)(e + 1) + be − (p + 1)f = p − f, i.e. pf = pe + (b + 1)e + 1. So p = 3e + 1 divides (b + 1)e + 1; write
(b + 1)e + 1 = m(3e + 1) with m ≥ 1, i.e. (b + 1 − 3m)e = m − 1. Then m ≡ 1 (mod e). If m = 1, then b = 2 and
f = e + 1. If m ≥ e + 1, then b + 1 = 3m + (m − 1)/e ≥ 3e + 4 = p + 3, contradicting b ≤ p + 1.

*f = 3.* A hyperplane through F that contains a further point of A has at least 4 points, hence e + 1 or
2e + 1. If a′ and b′ are the numbers of such hyperplanes of the two sizes, then
a′(e − 2) + b′(2e − 2) = p − 3 = 3e − 2. For b′ = 0 this is (a′ − 3)(e − 2) = 4; for b′ = 1, (a′ − 1)(e − 2) = 2; for
b′ = 2, a′(e − 2) = −(e − 2); for b′ ≥ 3 the left side is at least 6e − 6 > 3e − 2. As e − 2 ≥ 5, none of these has
a solution with a′ ≥ 0. ∎

**Lemma 19.2.** If d = 3, then no three points of A are collinear, and two distinct heavy planes have at most
2 common points of A.

*Proof.* A line is a flat of codimension 2. By Lemma 19.1 a line with three points of A has e + 1 points of
A, which contradicts (S3) because (e + 1)e > 3e = p − 1. Two distinct planes are parallel or meet in a line. ∎

**Lemma 19.3.** d ≤ 3.

*Proof.* Let d ≥ 4 and let K be a flat of codimension 3 that contains two points of A (it exists as
d − 3 ≥ 1); let k := |K ∩ A| ≥ 2. The p² + p + 1 flats F ⊃ K of codimension 2 partition V ∖ K, and each of them
has |F ∩ A| ≥ k ≥ 2, hence |F ∩ A| ∈ {2, e + 1} by Lemma 19.1. In particular k ≤ e + 1.
 If k = e + 1, no F contains a point of A outside K, so A ⊂ K, contradicting that the affine hull of A is V.
 If 3 ≤ k ≤ e, every F has exactly e + 1 − k ≥ 1 points of A outside K, so p − k = (p² + p + 1)(e + 1 − k) > p, which
is absurd.
 If k = 2, every F that contains a point of A ∖ K contains exactly e − 1 such points; so e − 1 divides
p − 2 = 3(e − 1) + 2, hence divides 2, which is false. ∎

---

## 20. Two identities

For every Sidon set A with |A| = p: Σ_{v≠0} ρ(v) = p^{d+1} − p² and Σ_{v≠0} ρ(v)² = p^d(2p² − p) − p⁴ ([SN, §1.1, (S2)],
recalled in [SN2, §12]). Each direction consists of p − 1 vectors v ≠ 0, so

  Σ_{directions} w = Σ_{v≠0} ρ(v)(ρ(v) − p) = p³(p − 1)(p^{d−2} − 1).   (20.1)

Let d = 3 and assume that no three points of A are collinear. An ordered triple of distinct points of A spans
a plane, and a plane is a hyperplane of exactly one direction. On the other hand F₃(u) is the number of
ordered triples of distinct points of A in a common hyperplane of direction u. Hence

  Σ_{directions} F₃ = p(p − 1)(p − 2).   (20.2)

(In general, for a p-point set in F_p^d with Col ordered collinear triples of distinct points,
Σ_{directions} F₃ = (p(p − 1)(p − 2) − Col)·(p^{d−2} − 1)/(p − 1) + Col·(p^{d−1} − 1)/(p − 1): a plane lies in
(p^{d−2} − 1)/(p − 1) hyperplanes and a line in (p^{d−1} − 1)/(p − 1). Only (20.2) is used.)

---

## 21. Proof of Theorem I

By (Ξ3), (Ξ4) we may assume that the affine hull of A is V. By (S3) d ≥ 2 and by Lemma 19.3 d ≤ 3. Suppose d = 3.

*Heavy planes.* By Lemma 18.1 (ii) a heavy plane has e + 1 or 2e + 1 points of A, and by Lemma 19.2 a family of
k heavy planes with s₁, …, s_k points covers at least Σ s_i − k(k − 1) points of A. Two planes of size 2e + 1
would cover 4e > p points; sizes 2e + 1, e + 1, e + 1 would cover 4e − 3 > p; four planes of size e + 1 would
cover 4e − 8 > p (as e ≥ 10). So the heavy planes are at most three of size e + 1, or one of size 2e + 1 and at
most one of size e + 1, and

  Σ_{heavy planes P} |P ∩ A|(|P ∩ A| − 1)(|P ∩ A| − 2) ≤ (2e + 1)(2e)(2e − 1) + (e + 1)e(e − 1) = 9e³ − 3e

(the other alternative gives at most 3(e + 1)e(e − 1) = 3e³ − 3e).

*Triple directions.* By Lemma 18.1 a plane with at least 3 points of A is heavy or has exactly 3 points and
belongs to a triple direction, and a triple direction has F₃ = 2(p − 1) = 6e. Let N₃ be the number of triple
directions. Then Σ_{directions} F₃ = 6e·N₃ + Σ_{heavy planes}, and by (20.2)

  6e·N₃ ≥ p(p − 1)(p − 2) − (9e³ − 3e) = (3e + 1)(3e)(3e − 1) − 9e³ + 3e = 18e³,  so  N₃ ≥ 3e².

*Energy.* By (20.1) with d = 3, Lemma 18.1 (iii) for the triple directions and (18.1) for the other
p² + p + 1 − N₃ directions,

  4p²(p − 1)N₃ − (p² + p + 1 − N₃)·p²(p − 1)/4 ≤ p³(p − 1)²,  i.e.  17N₃ ≤ 5p² − 3p + 1 = 45e² + 21e + 3.

With N₃ ≥ 3e² this gives 6e² ≤ 21e + 3, so e ≤ 3: a contradiction. Hence d = 2. ∎

---

## 22. Proof of Theorem J and of Corollary I–J

For a multiset X of p elements of F_p let p_r(X) := Σ_{x∈X} x^r and let κ(X) be the least r ∈ {1, …, p − 1} with
p_r(X) ≠ 0 (κ(X) = ∞ if there is none), as in [GAP, §1]. By [GAP, Fact 1.2], κ(X + x) = κ(X) for x ∈ F_p.
In this section p ≡ 1 (mod 3) is any prime, e = (p − 1)/3, A ⊂ F_p² is a Sidon set with |A| = p and (Ξ_C). By (S3),
A is not contained in a line, so u·a is not constant on A for u ≠ 0.

**Lemma 22.1.** Let u ≠ 0 with S(u) ≠ 0 and ξ_u = 1. Then κ(u·A) ∈ {e, 2e}.

*Proof.* Let m_j := #{a ∈ A : u·a = c(u) + j}. As in the proof of Lemma 18.1, m is constant on each coset
C_i = g^i C (g a generator of F_p^*), with value a_i. For r ≥ 1 the multiset X := u·A − c(u) has
p_r(X) = Σ_j m_j j^r = Σ_i a_i g^{ir} Σ_{h∈C} h^r, and Σ_{h∈C} h^r = 0 unless e divides r (C is cyclic of order e). So
κ(X) ∈ {e, 2e, 3e, ∞}. By [GAP, Lemma 2], κ(X) = ∞ only if u·a is constant on A, and κ(X) = p − 1 = 3e only if every
m_j = 1, i.e. S(u) = 0. Both are excluded. Finally κ(u·A) = κ(X). ∎

*Proof of Theorem J.* By [GAP, Theorem 1], for every u ≠ 0

  κ(u·A) ∈ {1, 2, …, ⌊(p − 1)/4⌋} ∪ {(p − 1)/2, p − 1}.

Neither e = (p − 1)/3 nor 2e = 2(p − 1)/3 belongs to this set. So by Lemma 22.1 there is no u ≠ 0 with S(u) ≠ 0 and
ξ_u = 1. Hence for every u ≠ 0 either S(u) = 0, and every line u·x = const contains exactly one point of A, or
ξ_u ≠ 1, and every such line contains at most 2 points of A (the first two paragraphs of the proof of
Lemma 18.1, which hold for every p). So no three points of A are collinear, and A is a parabola by
[GAP, Theorem 2, (7) ⇒ (1)]. ∎

*Proof of Corollary I–J.* Put A := A₁. By [SN2, Corollary (nets)], μ + ν = −2, μ ≠ −1, and after translating the
classes the configuration is (A, A, μA, νA) with zero-sum rows; so (E) holds with c = 0 by Proposition P, and A
has (Ξ_H) for H = ⟨−μ, −ν⟩ = C by [SN2, Theorem S (b)]. By Theorem I, A lies in an affine plane Π. A vector u ≠ 0
vanishing on the direction space of Π is constant on A, μA and νA, which is excluded for an embedding by
relations independent modulo constants [SN, §1.4]. So d = 2, and A is a parabola by Theorem J. Write
A = φ(A₀) with A₀ = {(t, t²)} and φ(x) = Lx + t. As (−μ − ν)t = 2t, (E) with c = 0 for A is equivalent to (E) with
c = 0 for A₀, and then χ(μν) = 1 by [SN2, Theorem S (d)]. For (A, A, A, B), B = −3A by [SN, Theorem M (I)]. ∎

---

## 23. Linear images instead of scalar multiples

In this section A ⊂ V is any set with |A| = p (not necessarily a Sidon set). For M ∈ GL(V) let Mᵀ be the
transpose with respect to the dot product, so that S_{MA}(u) = S_A(Mᵀu). For M, N ∈ GL(V) and c ∈ V consider

  (EL) A + A = (−M)A + (−N)A + c as multisets,  equivalently  S(u)² = ψ(u·c)·S(αu)·S(βu) for all u ∈ V,

where α := −Mᵀ, β := −Nᵀ (the second form is the Fourier transform of the first). For M = μ·id, N = ν·id this
is (E). If there is a zero-sum orthogonal array on (A + t₁, A + t₂, MA + t₃, NA + t₄), then (EL) holds with
c = −(t₁ + t₂ + t₃ + t₄): the proof of Proposition P applies verbatim, with μa₃, νa₄ replaced by Ma₃, Na₄.

Let Γ := ⟨α, β⟩ ⊂ GL(V). As transposition is an anti-automorphism, Γ = {gᵀ : g ∈ G} for G := ⟨−M, −N⟩; in
particular Γ and G contain the same scalar matrices.

**Proposition 23.1.** Assume (EL). For all γ ∈ Γ and u ∈ V: S(γu) = 0 if and only if S(u) = 0; and if S(u) ≠ 0,
then S(γu) = ±ζ^j S(u) for some j ∈ F_p.

*Proof.* We use the remark from the proof of Lemma G: in a finite group, a nonempty subset closed under
multiplication by x₁ and by x₂ on a fixed side is closed under ⟨x₁, x₂⟩, because the semigroup generated by
x₁, x₂ is a group. Here it is applied to subsets of V closed under α and β.

Let Z := {u : S(u) = 0}. By (EL), S(αu) = 0 implies S(u) = 0, i.e. α^{−1}Z ⊂ Z; as |α^{−1}Z| = |Z|, αZ = Z. In the same way
βZ = Z. So Z and V ∖ Z are Γ-invariant.

*Absolute values.* On V ∖ Z let x(u) := log |S(u)|; by (EL), 2x(u) = x(αu) + x(βu). Fix an orbit Γu₀ ⊂ V ∖ Z and let
M₀ be the set of its points where x is maximal on the orbit. For u₁ ∈ M₀, x(αu₁) and x(βu₁) are ≤ x(u₁) and
average to x(u₁), so αu₁, βu₁ ∈ M₀. Hence M₀ is closed under α and β, therefore under Γ, and M₀ = Γu₀:
|S(γu)| = |S(u)| for all γ ∈ Γ.

*Valuations.* Let 𝔓 be a nonzero prime ideal of Z[ζ] and y(u) := v_𝔓(S(u)) for u ∈ V ∖ Z. As ψ(u·c) is a unit,
(EL) gives 2y(u) = y(αu) + y(βu), and the same argument shows that y is constant on the Γ-orbits. So for
γ ∈ Γ and u ∉ Z the ideals (S(γu)) and (S(u)) of Z[ζ] are equal.

*Units.* So ε := S(γu)/S(u) is a unit of Z[ζ]. Its conjugates are σ_t(ε) = S(tγu)/S(tu) = S(γ(tu))/S(tu) (γ is
linear), and they have absolute value 1 by the first step applied to tu ∉ Z. By Kronecker's theorem [K], ε
is a root of unity of Q(ζ), i.e. ε = ±ζ^j. ∎

No step uses αβ = βα: the orbits are those of the possibly non-abelian group Γ, and the Galois group enters
only through σ_t(S(γu)) = S(γ(tu)), i.e. through the fact that scalars commute with Γ.

In terms of sets: for g ∈ G and u ∈ V, S_{gA}(u) = S_A(gᵀu) = ±ζ^j S_A(u). With n_i := #{a ∈ A : u·a = i} and
n′_i := #{a ∈ A : u·ga = i} this says: n′_i = n_{i−j} for all i (sign +), or n′_i = 2 − n_{i−j} for all i (sign −; then
all n_i ≤ 2).

**Corollary 23.2.** Assume (EL) and let H₀ := {h ∈ F_p^* : h·id ∈ Γ}. Then A has property (Ξ_{H₀}).

*Proof.* If H₀ = {1} there is nothing to prove (c(u) := 0). Let S(u) ≠ 0. For h ∈ H₀, Proposition 23.1 gives
σ_h(S(u)) = S(hu) = ε_h ζ^{j_h} S(u) with ε_h = ±1 and j_h ∈ F_p, both uniquely determined. Applying σ_h to the relation
for h′ gives ε_{hh′} ζ^{j_{hh′}} = ε_h ε_{h′} ζ^{j_h + h j_{h′}}; so h ↦ ε_h is a homomorphism and j_{hh′} = j_h + h j_{h′}. Exchanging h
and h′, (h − 1) j_{h′} = (h′ − 1) j_h. Fix h₁ ≠ 1 in H₀ and put c := j_{h₁}/(h₁ − 1); then j_h = (h − 1)c for all h ∈ H₀, and
R := ζ^{−c}S(u) satisfies σ_h(R) = ζ^{−hc}·ε_h ζ^{j_h} S(u) = ε_h ζ^{−hc + j_h + c} R = ε_h R. ∎

**Corollary 23.3.** Let a 4-net of prime order p be embedded as a zero-sum orthogonal array on
(A + t₁, A + t₂, MA + t₃, NA + t₄) ⊂ F_p^d by d relations independent modulo constant tuples, with A a Sidon set and
M, N ∈ GL(V). If H₀ ⊇ Q and p ≥ 11, or if H₀ ⊇ C, p ≡ 1 (mod 3) and p ≥ 31, then d = 2 and A is a parabola.

*Proof.* By Corollary 23.2 and Theorem Q or Theorem I, A lies in a 2-dimensional affine subspace; by (S3)
it is the affine hull of A. Let W be its direction space and u ∈ W^⊥ := {u : u·w = 0 for all w ∈ W}. Then
|S(u)| = p, so |S(γu)| = p for γ ∈ Γ by Proposition 23.1; this means that γu is constant on A, i.e. γu ∈ W^⊥. In
particular Mᵀu and Nᵀu are constant on A, so u is constant on A, on MA and on NA. For an embedding by
relations independent modulo constants this forces u = 0 [SN, §1.4]. So W = V and d = 2. A is a parabola by
Theorem Q, or by Theorem J and (Ξ3). ∎

*Examples.* (1) If M = μU₁ and N = νU₂ with U₁, U₂ unipotent, then U_i^{p^k} = 1 for p^k ≥ d, so α^{p^k} = −μ·id and
β^{p^k} = −ν·id; hence H₀ ⊇ ⟨−μ, −ν⟩. (2) For the parabola A = {(t, t²)}, μ + ν = −2 and χ(μν) = 1, the maps
M = diag(1, 1/μ)·U_a, N = diag(1, 1/ν)·U_b with U_a := (1, 0; 2a, 1) satisfy (EL), because U_a A is a translate of A
and diag(1, 1/μ)A = μA; the group Γ is non-abelian in general (§25, part E). (3) If Γ contains few scalars,
Proposition 23.1 still holds, but Theorems Q, I, J do not apply.

---

## 24. Remarks

**24.1** (p = 13, 19 and p = 7). Lemma 19.1 fails as stated for e = 4, 6: the equation for f = 3 has the solutions
(a′, b′) = (5, 0), (2, 1) for p = 13 and (4, 0) for p = 19. So Theorem I is not proved for p = 13, 19; Theorem J holds
for them. For p = 7, C = {±1}; a pair with μ + ν = −2 and ⟨−μ, −ν⟩ = {±1} is (−1, −1), the case excluded in
[SN2], so index 3 does not occur for nets of order 7.

**24.2** (larger index). Let H have index k and order e = (p − 1)/k, with e + 1 > k.
 In F_p^d: the analogue of Lemma 18.1 gives heavy hyperplanes with te + 1 points, 1 ≤ t ≤ k − 1. The count of
Lemma 19.1 excludes flats of codimension 2 with exactly k points of A when e > k² − k, but for more than k
points it leaves the sizes re + 1, 1 ≤ r ≤ k − 2; for k = 3 this is the single value e + 1, which (S3) excludes
on lines. Moreover the value of w on the directions with large fibres depends on the periods of order k.
The proof of Theorem I uses that w = 4p²(p − 1) on triple directions; the bound w ≥ 2p²(p − 1), which follows
from Σ_{t≠0} ρ(tu) = 2p(p − 1) by the Cauchy–Schwarz inequality, would not suffice in §21.
 In F_p²: the argument of §22 shows that a direction with S(u) ≠ 0 and ξ_u = 1 has
κ(u·A) ∈ eZ ∩ ({1, …, ⌊(p − 1)/4⌋} ∪ {(p − 1)/2}). For k ≤ 3 this leaves only κ = (p − 1)/2 with k = 2, the type (G) of
[SN2, Lemma 13.1] (cf. [GAP, Proposition 3.1]). For k ≥ 4 the values e, 2e, …, ⌊k/4⌋e remain and the argument
does not decide.

**24.3** (Theorem Q for small p). If H = F_p^*, the proof of Theorem Q works for every p ≥ 5 (no direction is of
type (G) or (W), so Proposition 13.3 needs no count). For H = Q and p ∈ {5, 7} the count in Proposition 13.3
fails ((3p − 9)/2 ≤ p) and Theorem Q is not proved; [SN2, Theorem S (c)] covers p = 5, 7 because there H = Q
cannot occur (Lemma 13.2).

**24.4** (where the hypotheses are used). Sidon: (S3), the two energy sums in (20.1), the count (20.2) through
Lemma 19.2, and [GAP, Theorems 1, 2] in §22. p ≥ 13: Lemma 18.1 (ii), (iii). p ≥ 31: Lemma 19.1 for f = 3 (e ≥ 7) and
the exclusion of four heavy planes in §21 (e ≥ 10). −1 ∈ C (the θ_i are real) holds automatically. Theorem J
does not use the identities of §20; these are needed for the reduction to the plane, where [GAP] is not
available.

**24.5** (the types in the plane). For d = 2, (20.1) gives Σ_{directions} w = 0; a triple direction has
w = 4p²(p − 1), and a direction with (a₀, a₁, a₂) a permutation of (2, 1, 0) has w = 0 (the three conjugates of R
again have sum 0, and Σ_{t≠0} ρ(tu) = 2ep). By Theorem J neither occurs: all p + 1 directions have S(u) = 0 or
ξ_u ≠ 1, and exactly one has S(u) = 0.

---

## 25. Numerical checks

`check_note3.py` (Python 3 with numpy, single thread, about 15 seconds; exact integer arithmetic except the
cubic periods in part B). It was written independently of the proofs above and of an earlier script by a
different author.

* A: the equations of Lemmas 19.1 and 19.3 and of §21 by brute force for all primes p ≡ 1 (mod 3), p < 700:
  for f ≥ 4 the unique solution is (b, f) = (2, e + 1) (already from p = 13); for f = 3 there are solutions exactly
  for p = 13, 19; the admissible families of heavy planes, the bound 9e³ − 3e and the final inequality for
  p ≥ 31. The list 67, 103, 151, 367. The two statements of Remark 24.2 on flats, for k = 3, …, 6 and p < 500.
* B: for p < 200, all fibre vectors that are constant on the cosets of C: the classification in the proof of
  Lemma 18.1, F₃, and w computed from (12.1): w = 4p²(p − 1) for (3, 0, 0), w = 0 for (2, 1, 0), and (18.1).
  Σθ_i = 0, Σθ_i² = 6p, Σθ_i⁴ = 18p² in floating point.
* C: (20.1) and the general form of (20.2) for random Sidon p-point sets in F_p³ (p = 7, 11, 13) and F_p⁴
  (p = 5, 7), for {(t, t², t³)} (p = 13, 31, 37) and for a parabola.
* D: for p = 31, 37, 43, 61, 67, 73, 103 and up to six pairs (μ, ν) with μ + ν = −2, χ(μν) = 1, ⟨−μ, −ν⟩ ⊇ C: the
  parabola satisfies (E) with c = 0 and has (Ξ_C) with a unique centre c(u) in every direction; one
  direction has S(u) = 0 and the other p have ξ_u ≠ 1 and all fibres ≤ 2 (Theorem J, Remark 24.5).
* E: Proposition 23.1 and Corollary 23.2, by comparing fibre vectors: Example (2) of §23 for p = 7, 11, 13, 17
  (Γ of order up to 272, abelian and non-abelian, all γ ∈ Γ and all u; both signs occur); the same parabola
  inside F_7³ with M, N not preserving a complement of the plane (|Γ| = 12348; Γ preserves W^⊥ as in the proof
  of Corollary 23.3); the set of [SN2, §14, Remark 1] in F₁₃⁴ with two monomial matrices (|Γ| = 648).
* F: for p ≡ 1 (mod 3), p < 200: e, 2e are not in the set of [GAP, Theorem 1]; κ ∈ {e, 2e} for all fibre vectors of
  Lemma 22.1 (also after a translation), κ = p − 1 for the constant one, and κ ∈ {e/2, 3e/2} with all fibres ≤ 2
  for the 26 fibre vectors with ξ_u ≠ 1; κ in all directions of a parabola.

By Theorems I and J no Sidon set satisfies their hypotheses other than the parabola, so the theorems cannot
be tested on other examples; only their ingredients are tested.

---

## 26. Related work

See also [SN, §8], [SN2, §16], [GAP, §8].

* Proposition 23.1 is Lemma G with the scalars −μ, −ν replaced by linear maps. In the theory of difference
  sets a multiplier is by definition any group automorphism that maps the set to a translate, and the
  numerical multipliers are those of the form x ↦ tx; Proposition 23.1 is of this kind for the identity (EL),
  by the same method (equality of ideals from valuations, then Kronecker's theorem; [SN, references BJL,
  P, L]). Corollary 23.2 is the analogue of the theorem of McFarland and Rice [MR] that an abelian
  difference set has a translate fixed by all numerical multipliers: the centre c(u) plays the role of
  that translate, direction by direction.
* Theorem J combines (Ξ_C) with [GAP, Theorems 1, 2], i.e. with Rédei's theorem on lacunary polynomials and
  Segre's theorem on arcs.
* The cubic periods enter Theorem I only through Ση_i = −1 and (12.1).
* We did not find Theorems I, J, the count (20.2) as used in §21, or Proposition 23.1 in the literature on
  nets, Sidon sets, planar functions or multipliers (web and arXiv searches, December 2026; MathSciNet
  was not consulted).

## References

[SN] `sidon-sets-and-4-nets.md` (this repository).
[SN2] `sidon-sets-and-4-nets-2.md` (this repository).
[GAP] `sidon-p-sets-in-the-plane.md` (this repository): Lemma 2 (Rédei), Theorem 1 (gap theorem), Theorem 2 (criteria for a parabola).
[K] L. Kronecker, Zwei Sätze über Gleichungen mit ganzzahligen Coefficienten, J. reine angew. Math. 53 (1857), 173–175.
[MR] R. L. McFarland, B. F. Rice, Translates and multipliers of abelian difference sets, Proc. Amer. Math. Soc. 68 (1978), no. 3, 375–379.
