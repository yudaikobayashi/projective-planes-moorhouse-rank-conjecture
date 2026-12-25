# 1. The code of the plane, net relations and a duality

Throughout, Π is a projective plane of order n, p is a prime with **p ∥ n** (p divides n, p² does not), F = F_p, and m = n/p. The cases of interest are (n, p) = (12, 3), (20, 5), (28, 7), all with m = 4. Nothing in this note uses a particular n except where stated; p = 2 and p = 3 are allowed.

## 1.1 The code

We work on the set 𝓛 of lines of Π (this is the point code of the dual plane, which is again a plane of order n; working on lines is convenient because the nets below are made of lines). For a point P let [P] ∈ F^𝓛 be its pencil (the indicator of the n + 1 lines through P). Let

- C = span of all pencils [P],
- H = span of all differences [P] − [Q].

For f ∈ F^𝓛 and a point P write f[P] = Σ_{ℓ ∋ P} f(ℓ) (the *pencil sum*).

**Proposition 1.1.** dim C = (n² + n + 2)/2, dim H = n(n + 1)/2, C^⊥ = H, H^⊥ = C, and H ⊂ C = H ⊕ ⟨[P]⟩ for any P. Equivalently:

- H = {f : f[P] = 0 for every point P},
- C = {f : f[P] is the same for every point P}.

In particular H ⊂ H^⊥ (H is self-orthogonal).

*Proof.* Let A be the (n² + n + 1) × (n² + n + 1) incidence matrix. Then AAᵀ = nI + J, so |det A| = (n + 1) n^{(n²+n)/2}. Since p ∤ n + 1 and v_p(n) = 1, at most (n² + n)/2 invariant factors of the Smith normal form of A are divisible by p, so rank_p A ≥ (n² + n + 2)/2.
Pencils meet pairwise in one line and [P]·[P] = n + 1 ≡ 1, so ([P] − [Q])·[R] = 0 for all P, Q, R (for R ∉ {P, Q} both terms are 1; for R = P it is 1 − 1 = 0 since [P]·[P] ≡ 1). Hence H ⊂ C^⊥. Also [P] ∉ H, because [P]·[P] = 1 ≠ 0, so dim H = dim C − 1. Thus dim C − 1 ≤ dim C^⊥ = v − dim C with v = n² + n + 1, i.e. dim C ≤ (n² + n + 2)/2. So equality holds, dim H = dim C^⊥ and H = C^⊥. The other statements follow (H^⊥ = C^⊥⊥ = C; f ∈ H^⊥ iff f·[P] = f·[Q] for all P, Q). ∎

These facts are classical (they are in Assmus–Key, *Designs and their Codes*, Ch. 6, as far as we know; we have not checked the book). The proof above is self-contained.

## 1.2 Nets inside the plane and their relation spaces

Fix a line ℓ_∞. The affine plane 𝒜 = Π ∖ ℓ_∞ has n² points and n + 1 parallel classes, indexed by the points of ℓ_∞; call this index set I (|I| = n + 1). For i ∈ I let X_i be the set of the n affine lines of class i. For K ⊂ I, the points of 𝒜 together with the lines of the classes in K form a k-net of order n (k = |K|), which we also call K.

The **relation space** of the net K is

N_K = { g : ∪_{i∈K} X_i → F : Σ_{ℓ ∋ P} g(ℓ) = 0 for every affine point P } ,

the sum being over the k lines of K through P. If M_K is the n² × kn point–line incidence matrix of the net, then N_K is the kernel of M_K, so

rank_p(net K) = kn − dim N_K.

The constant relations (g constant c_i on X_i with Σ c_i = 0) form a subspace of dimension k − 1.

For a relation g let s_i = Σ_{ℓ∈X_i} g(ℓ) (and s_i = 0 for i ∉ K).

**Lemma 1.2** (Dougherty 1996, Theorem 2.3, for the class sums; for nets of prime order p and k ≤ p also Moorhouse 2010, Theorem 3.4)**.** If ∅ ≠ K ⊊ I and g ∈ N_K, then s_i = 0 for every i. Consequently g, extended by 0 to all other lines (including ℓ_∞), lies in H, and

N_K = V_K := { f ∈ H : f vanishes outside ∪_{i∈K} X_i }.

*Proof.* Fix any class j and a line ℓ ∈ X_j and add the relations at the n affine points of ℓ. The line ℓ is counted n times; every affine line of another class meets ℓ in exactly one affine point and is counted once; the other lines of X_j are not counted. So 0 = n g(ℓ) + Σ_{i≠j} s_i = Σ_{i≠j} s_i, since p | n. This holds for every j ∈ I, so all s_i are equal. Some class j ∉ K has s_j = 0, so all s_i = 0. For the extension f: its pencil sum at an affine point is the relation, at the point i of ℓ_∞ it is s_i + f(ℓ_∞) = 0. So f ∈ H. The converse inclusion V_K ⊂ N_K is clear. ∎

(For K = I the s_i are equal but need not vanish; then dim N_I = dim V_I + 1. We do not need K = I.)

Write d(K) = dim N_K = dim V_K for ∅ ≠ K ⊊ I.

## 1.3 Duality

**Theorem 1.3 (duality).** Let p ∥ n and ∅ ≠ K ⊊ I, k = |K|, K^c = I ∖ K. Then

d(K^c) − d(K) = n(n + 1 − 2k)/2.

Equivalently, δ(K) := d(K) − C(k, 2) satisfies **δ(K) = δ(K^c)**.

*Proof.* Let T = ∪_{i∈K^c} X_i (so |T| = (n + 1 − k)n) and consider the restriction map ρ : H → F^T.

- ker ρ: the words of H vanishing on T. Such f vanishes on all lines through a point j ∈ K^c of ℓ_∞ except possibly ℓ_∞, so f(ℓ_∞) = f[j] = 0. Hence ker ρ = V_K, of dimension d(K).
- (im ρ)^⊥ inside F^T: a vector u ∈ F^T (extended by 0) is orthogonal to ρ(H) iff u ∈ H^⊥ = C. A word u ∈ C vanishing outside T has constant pencil sum λ; at a point i ∈ K of ℓ_∞ all lines through i (ℓ_∞ and X_i) lie outside T, so λ = 0 and u ∈ H. So (im ρ)^⊥ = V_{K^c}, of dimension d(K^c).

Hence dim H − d(K) = dim im ρ = |T| − d(K^c), i.e. d(K^c) − d(K) = (n + 1 − k)n − n(n + 1)/2. The identity C(n+1−k, 2) − C(k, 2) = n(n + 1 − 2k)/2 gives the second form. ∎

Without p ∥ n the same argument gives d'(K^c) − d(K) = (n + 1 − k)n − dim H, where d' counts words of C^⊥ (we use only the case p ∥ n).

**Corollary 1.4.** If |K| = n (all classes but one), then dim N_K = C(n, 2). Also d(K) = C(k, 2) for k ≤ 2 and hence for k ≥ n − 1.

*Proof.* A single class has no relation (each point is on one line of it), so δ = 0 for |K| = 1; for two classes the relations are the constants, δ = 0. Apply Theorem 1.3. ∎

So the last step of Moorhouse's conjecture (below) holds inside any plane, without assumption. The case |K| = n is known: Dougherty, *Planes, nets, and codes* (Math. J. Okayama Univ. 38 (1996) 123–143), Theorem 4.1, identifies the relation space of n parallel classes with the dual code of an affine part of the dual plane, and dim N_K = C(n, 2) also follows from p. 128 there and the known p-rank n(n + 1)/2 of an affine plane. We have not found Theorem 1.3 for general K there or in the other papers we read, but it is a direct consequence of self-orthogonality and may well be known. In particular, Dougherty's earlier paper *Nets and their codes* (1993), which studies the code of a net, its hull and their duals, was not consulted (we could not obtain it).

**Checks** (code: [`code/author/chk_dual.py`](../code/author/chk_dual.py), [`code/independent/duality_check.py`](../code/independent/duality_check.py)). From incidence matrices, independently of the proof: PG(2, q) for q = 2, 3, 4, 5, 7, 8, 9, the Hall plane of order 9 and its dual (all K for small n, many K and several points X for order 9; 11253 + 4092 sets K for the Hall plane and its dual). In every case the general duality holds, N_K = V_K' (the C^⊥ version) for 1 ≤ k ≤ n, and for p ∥ n the formula of Theorem 1.3. The general duality was tested on non-Desarguesian planes; the p ∥ n case only on PG(2, p) and AG(2, p), since no other plane with p ∥ n, n ≠ p is known.

## 1.4 Moorhouse's conjecture and the hypothesis we use

The original conjecture (Moorhouse, *Bruck nets, codes, and characters of loops*, Des. Codes Cryptogr. 1 (1991), [Conjecture 1.1](https://ericmoorhouse.org/pub/loop1.pdf)):

> Let N_k be any k-net of order n, and let N_{k−1} be any (k − 1)-subnet thereof. If p is any prime such that p² ∤ n, then rank_p N_k − rank_p N_{k−1} ≥ n − k + 1.

For arbitrary nets this is false for n = 10, p = 2, by the 4-net of Howard and Myrvold (2-rank 34, all 3-subnets of 2-rank 28; their paper not read; we rely on the author's web page and our own recomputation). The revised conjecture (nets completable to affine planes), from [Moorhouse's web page of December 2009](https://ericmoorhouse.org/pub/howard_myrvold.html), reads:

> Let N be a k-net of order n, and assume p is a prime sharply dividing n (i.e. n is divisible by p but not by p²). Assume that N is completable to an (n+1)-net, i.e. an affine plane of order n. Then for every (k−1)-subnet N' of N, we have rank_p(N) − rank_p(N') <= n−k+1.

The sign "<=" is quoted as printed; we read it as a misprint for ≥ (see Remark 1.6). We use:

> **Hypothesis M(n, p).** For every affine plane 𝒜 of order n, every K ⊂ I with 2 ≤ |K| ≤ n and every i ∈ K,
> rank_p(K) − rank_p(K ∖ {i}) ≥ n − |K| + 1.

For p ∥ n this is equivalent to the revised conjecture for n and p: the cases k = 1 and k = n + 1, which it leaves out, are trivial. In terms of relation spaces, since rank_p(K) = kn − dim N_K, the inequality reads

dim N_K − dim N_{K∖{i}} ≤ k − 1.

**Proposition 1.5.** Assume M(n, p), p ∥ n. Then in every affine plane of order n,

**(E)**  dim N_K = C(k, 2) for every K ⊂ I with 1 ≤ k = |K| ≤ n.

*Proof.* Choose a set J ⊃ K with |J| = n and a chain K_1 ⊂ K_2 ⊂ … ⊂ K_n = J with |K_j| = j and K = K_k. Summing the increments, dim N_J ≤ Σ_{j=2}^{n} (j − 1) = C(n, 2), and dim N_J = C(n, 2) by Corollary 1.4. So every increment is exactly j − 1 and dim N_{K_j} = C(j, 2) for every j. ∎

**Remark 1.6 (the sign in the revised conjecture).** Suppose that p ∥ n and that the revised conjecture holds for n and p with the sign ≤ instead of ≥. Then Hypothesis M(n, p) still holds. Let K ⊂ I with 2 ≤ |K| ≤ n and i ∈ K, and choose a chain ∅ = K_0 ⊂ K_1 ⊂ … ⊂ K_n with |K_j| = j that contains K ∖ {i} and K. By Corollary 1.4, rank_p(K_n) = n² − C(n, 2) = n(n + 1)/2, and this is also Σ_{j=1}^{n} (n − j + 1). So the n differences rank_p(K_j) − rank_p(K_{j−1}) have the same sum as their bounds n − j + 1, and if every difference is on the same side of its bound, all are equal to it. For the sign ≥ this is the proof of Proposition 1.5. Moorhouse uses the same argument in the proof of his Theorem 5.1 (1991), with the known value n(n + 1)/2 of the p-rank of an affine plane of order n, p ∥ n, for which he cites Lander, *Symmetric Designs: an Algebraic Approach*, p. 57 (not read; here the value for K_n follows from Proposition 1.1 and Theorem 1.3).

We use (E) only for |K| = 3 and |K| = 4, but proving it for those needs the whole chain up to n classes, i.e. the plane.

## 1.5 First consequences of (E)

For |K| = 3, (E) says dim N_K = 3: besides the 2-dimensional space of constant relations there is one more relation. Equivalently its loop has Z_p as a quotient (rank_p of a 3-net is 3n − 2 − e, where p^e is the largest elementary abelian p-quotient of its loop: Moorhouse 1991, Theorem 4.2; here e ≤ 1). We call such a 3-net **special**; see [`nets.md`](nets.md), §2.1. So under (E) (the last two items are for n = 20 only, as illustrations):

- every 3-subnet of the affine plane is special;
- for n = 20 the 3-net's loop maps onto Z_5 with kernel a normal subloop of order 4; the cosets give 25 Latin subsquares of order 4, each containing an intercalate (a 2 × 2 subsquare), which is a quadrangle with collinear diagonal points, i.e. a Fano subplane. So every point of ℓ_∞ with every 3 classes gives at least 100 Fano subplanes;
- if the 3-net comes from a group of order 20, the group is abelian (Z_20 or Z_2² × Z_5): the abelianisations of D_20, Dic_5 and F_20 are Z_2², Z_4 and Z_4, so they have no Z_5 quotient.

None of this alone gives a contradiction. The contradiction comes from 4-nets: see [`nets.md`](nets.md), [`lemma_x.md`](lemma_x.md) and [`assembly.md`](assembly.md).

Relation with Moorhouse's own consequence: by Theorem 5.1 of the 1991 paper, if the conjecture holds for n, then every projective plane of order n with n squarefree or n ≡ 2 (mod 4) is Desarguesian and n is prime. Its proof uses only nets inside the plane, so the revised conjecture is enough. The orders 12, 20 and 28 are neither squarefree nor ≡ 2 (mod 4), so they are not covered by that statement.
