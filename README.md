# Moorhouse's revised rank conjecture implies that there is no projective plane of order 4p

**Theorem A.** Let p be an odd prime. If Moorhouse's revised p-rank conjecture (2009, for nets completable to affine planes; stated below) holds for p and order 4p, then there is no projective plane of order 4p (12, 20, 28, 44, 52, 68, 76, 92, …).

**Theorem B.** Let m ≥ 2 and let p be a prime with p > 7^{m−1}, or p > 6^{m−1} if m ≤ 6. If the revised conjecture holds for p and order pm, then there is no projective plane of order pm.

**Theorem C** (a weaker hypothesis for every order 4p). Let p be an odd prime and n = 4p. Suppose that for every affine plane of order n, every set K of n − 1 parallel classes and every i ∈ K, rank_p(K) − rank_p(K ∖ {i}) ≥ 2. Then there is no projective plane of order n.

**Theorem D** (the weaker hypothesis for large p). Let m ≥ 2 and let p be a prime with p > max(5m³/4, W(m)), where W(m) is given in the table below (W(m) = 7^{m−1} for m ≥ 31). Suppose that for every affine plane of order pm, every set K of pm − 1 parallel classes and every i ∈ K, rank_p(K) − rank_p(K ∖ {i}) ≥ 2. Then there is no projective plane of order pm.

| m | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 12 | 16 |
|---|---|---|---|---|---|---|---|---|---|---|
| W(m) | 4.8 | 18.0 | 56.4 | 174.5 | 478.1 | 1371.8 | 3845.9 | 11602.4 | 1.91×10⁶ | 2.65×10⁸ |
| Theorem D: p > | 10 | 33.75 | 80 | 174.5 | 478.1 | 1371.8 | **3845.9** | **11602.4** | 1.91×10⁶ | 2.65×10⁸ |
| previous version | 128 | 648 | 2048 | 5000 | 10368 | 117649 | 823543 | 5764801 | 1.98×10⁹ | 4.75×10¹² |

The thresholds are real numbers: p > 174.5 means p ≥ 179; for order 8p, p ≥ 3847; for order 9p, p ≥ 11617. For m ≤ 9, W(m) uses the classical values of the Hermite constants γ_r, r ≤ 8 (we have not checked a primary source for them this time). For 10 ≤ m ≤ 30 it is a conservative value from Minkowski's convex body theorem alone; for m ≤ 9 that version gives 4.8, 19.8, 76.2, 282.9, 1027.7, 3678.2, 13024, 45738. Each W(m) is the maximum over all multiplicity types, computed by two independent programs for m ≤ 20 and by one of them for 21 ≤ m ≤ 30.

The assumption of Theorem C is only the case k = n − 1 of the hypothesis of Theorem A. Inside a plane it is equivalent, by a duality, to "every 3-subnet is special" (its F_p-relation space has dimension 3). The case k = 3, which Moorhouse proved (1991, Theorem 4.2), gives only the upper bound dim ≤ 3. For every order 4p this weaker assumption is enough (Theorem C). Unconditionally, a plane of order 20, if it exists, has on every line at least 374 non-special triples of points among 1330 (n = 12: 78 of 286, n = 28: 1083 of 3654); for order 4p the proportion is asymptotically at least 1/3 (Corollary 6.8 = Corollary 10.5). Whether these bounds are sharp is open. Theorem D has the same assumption and weakens the hypothesis of Theorem B in the same way for other m; for m = 4 (p > 80) it is contained in Theorem C. Orders 8p and 9p are outside Moorhouse's own consequence, and for them Theorem D needs p > 3845.9 and p > 11602.4.

> **Status.** **Not peer reviewed.** All confidence figures are our own estimates after independent re-derivation and re-computation. **Theorems A and C are machine-checked (Lean 4) for every odd prime p; the remaining trust is in the definitions listed in [`lean-orders-4p/README.md`](lean-orders-4p/README.md).** Theorems B and D (general m), the statements about arbitrary nets and the unconditional counts are not formalised; they are proved by hand and by computer, as follows. Confidence in Theorem B: **88%**. Confidence in Theorem D: **90%** (its new steps: the reduction of the independent type to (*) for p > 5m³/4: 94%; (*) impossible for p > W(m): 95%). Confidence in Theorem U for arbitrary 4-nets of order 4p, p ≥ 11 (Lean covers 4-nets inside a projective plane): 92%. Every finite step was done by computer with at least two independent implementations that agree, except the LP for the k = 2 patterns in Theorem U (one implementation, with exact Farkas certificates and an integer re-check); everything else is by hand. The intermediate statements of the hand proofs of Theorem D and of Theorem U for p ≥ 11 were checked by computer on small p, and the values W(m) were computed by two independent programs. The Lean proof takes another route than the notes in several places, so some steps of the notes (Lemma B, Theorem G', the scans for p ≤ 211, the counts for the shapes X and Π in [`notes/theorem_u_4p.md`](notes/theorem_u_4p.md)) are hand proofs or computations that are not machine-checked; Theorems A and C no longer need them.
> Confidence in the unconditional counts (Corollary 10.5: 78, 374, 1083): **95%** given Theorem U (which is machine-checked (Lean 4) inside a plane for n = 12, 20, 28).
> Most derivations and all programs were made by AI (Claude, Anthropic) under the author's direction.

Moorhouse's own consequence of his conjecture (1991, Theorem 5.1) covers planes of squarefree order and of order n ≡ 2 (mod 4). No order 4p is of either kind. Theorem B gives orders outside that consequence exactly when m is not squarefree and m ≢ 2 (mod 4) (m = 4, 8, 9, 12, 16, …). As far as we know these results are not covered by that consequence. We did not find Theorems A–D in the literature we searched (zbMATH Open, the titles of papers citing Moorhouse 1991, and Moorhouse's papers listed below). We have not read every paper on the subject, so we do not claim that they are new.

Several of the lemmas are Moorhouse's or have his results as their prime-order case. Lemma 11.0 (the relation space of a 3-net has dimension 2 + dim Hom(L, F_p)) is Theorem 4.2 of his 1991 paper. For nets of prime order, Lemma 2.1, Lemma 1.2 and Theorem U correspond to Theorems 3.3, 3.4 and 3.8 of his 2010 paper. The class-sum statement of Lemma 1.2 is known for every order: Dougherty, *Planes, nets, and codes* (Math. J. Okayama Univ. 38 (1996) 123–143), Theorem 2.3 (p. 127), proves for p | n that in a linear relation between the lines of a net with a transversal the coefficients of each parallel class sum to 0. His Theorem 4.1 (p. 136) identifies the relation space of n parallel classes with the dual code of an affine part of the dual plane; this is N_K = V_K for |K| = n. The case |K| = n of Corollary 1.4 also follows from that paper (p. 128) and the known p-rank n(n + 1)/2. We did not find the duality for general K (Theorem 1.3) there or in the other papers we read. His earlier paper *Nets and their codes* (1993), of which the 1996 paper generalises some theorems, was not available to us.

## The hypothesis

**The original conjecture** (Moorhouse 1991, [Conjecture 1.1](https://ericmoorhouse.org/pub/loop1.pdf)):

> Let N_k be any k-net of order n, and let N_{k−1} be any (k − 1)-subnet thereof. If p is any prime such that p² ∤ n, then rank_p N_k − rank_p N_{k−1} ≥ n − k + 1.

Here rank_p is the F_p-rank of the point–line incidence matrix. The paper notes that one may assume p ∥ n, and that the conjecture is posed for any net, completable to an affine plane or not. In this generality it is **false** for n = 10, p = 2: Howard and Myrvold found a 4-net of order 10 with 2-rank 34 whose 3-subnets have 2-rank 28, a difference of 6 instead of at least 7. We recomputed these ranks from the Latin squares on [Moorhouse's web page](https://ericmoorhouse.org/pub/howard_myrvold.html). According to that page this 4-net does not extend to a 5-net, so it does not lie in an affine plane.

**The revised conjecture** (nets completable to affine planes), from [Moorhouse's web page of December 2009](https://ericmoorhouse.org/pub/howard_myrvold.html):

> Let N be a k-net of order n, and assume p is a prime sharply dividing n (i.e. n is divisible by p but not by p²). Assume that N is completable to an (n+1)-net, i.e. an affine plane of order n. Then for every (k−1)-subnet N' of N, we have rank_p(N) − rank_p(N') <= n−k+1.

We quote the sign "<=" as printed. We read it as a misprint for ≥, since the page calls the statement a special case of the original conjecture. The sign makes no difference here: with either sign, for all k, every difference is equal to n − k + 1 ([`notes/codes.md`](notes/codes.md), Remark 1.6). The Howard–Myrvold net is not a counterexample to the revised conjecture, and we know of none.

What we use is:

> **Hypothesis M(n, p).** For every affine plane of order n, every set K of its parallel classes with 2 ≤ |K| ≤ n, and every i ∈ K:
> rank_p(K) − rank_p(K ∖ {i}) ≥ n − |K| + 1.

For p ∥ n this is equivalent to the revised conjecture for p and n: the two cases left out, k = 1 and k = n + 1, are trivial (the difference is n, and is at least 0).

**This is not an easier form of the existence problem.** By Theorem A, for (n, p) = (12, 3) and (20, 5) the revised conjecture is equivalent to the non-existence of a projective plane of order n: if there is no plane, it holds vacuously.

## How the proof goes

Let Π be a projective plane of order n = pm, with p an odd prime, p ∥ n and m ≥ 2. Let 𝒜 be the affine plane obtained by removing a line. Each set of parallel classes of 𝒜 forms a net. N_K is the space of F_p-relations of the net K: functions on its lines whose sum over the lines through each point is 0. So rank_p(K) = n|K| − dim N_K.

1. **Codes and duality** ([`notes/codes.md`](notes/codes.md)). Since p ∥ n, H = C^⊥ ⊂ C and dim H = n(n + 1)/2. From this we get a duality, dim N_{K^c} − dim N_K = n(n + 1 − 2k)/2 (Theorem 1.3). So dim N_K = C(n, 2) when K has n classes, with no assumption. The hypothesis bounds each increment by k − 1, and these bounds add up to exactly C(n, 2). So every increment equals its bound, and **dim N_K = C(|K|, 2) for all |K| ≤ n** (Proposition 1.5).
2. **Special 3-nets and types of 4-nets** ([`notes/nets.md`](notes/nets.md)). Every 3-subnet then has a nonconstant relation (its loop maps onto Z_p), and every 4-subnet has dim N = 6. The four 3-net relations of a 4-subnet either span a plane (*coherent type*) or a 3-space (*types I and II*). By Lemma 2.3, two fixed classes have at most min(p, m) − 1 further classes that are pairwise coherent. The proof restricts the net to a "box" that is a net of order m.
3. **Lemma X: every 4-subnet is of coherent type.**
   - [`notes/lemma_x.md`](notes/lemma_x.md): Moorhouse's lemma on exponential sums of 4-net relations (2010, Lemma 3.5) holds for every order. In types I and II it forces a rigid structure (*) (Proposition 3.2, by hand). For n = 12, 20 and 28, a linear program and an explicit search rule out (*).
   - [`notes/order_4p.md`](notes/order_4p.md): a Bessel-inequality bound, Lemma B (|ĝ_i(ζ^t)|² ≤ m²/3), and a pigeonhole argument, Theorem G', exclude (*) for every p > 7^{m−1}. For m = 4 this leaves p ≤ 211. Of these, p ≥ 23 fail Lemma B outright, and p = 11, 13, 17, 19 are settled by a scan with exact LP certificates. §5.5 gives a second, elementary proof for m = 4 and p ≥ 17; this is the one checked in Lean.
4. **Assembly** ([`notes/assembly.md`](notes/assembly.md)). Fix two classes. By Lemma X all n − 1 other classes are pairwise coherent, but Lemma 2.3 allows at most min(p, m) − 1 of them. This is a contradiction.

The chain needs only p ∥ n and m ≥ 2. It does not need p ≥ 5.

**Theorem C** ([`notes/theorem_u.md`](notes/theorem_u.md), [`notes/theorem_u_4p.md`](notes/theorem_u_4p.md)). The hypothesis was used to get two facts: every 3-subnet is special, and every 4-subnet has dim N = 6. For n = 4p the second is not needed. **Theorem U:** a 4-net of order 4p whose four 3-subnets are special is of coherent type, whatever dim N is. For prime order this is Moorhouse 2010, Theorem 3.8 (four cyclic 3-subnets imply Desarguesian); Theorem U is the analogue for order 4p. Besides types I and II (handled as in step 3) there is only one more type, where the four 3-net relations are independent (dim N ≥ 7). For n = 12, 20, 28, Fourier supports force either a "linear" pattern, which yields (*) in every direction at once and is impossible, or, for n = 28 only, two patterns that are excluded by Cauchy–Davenport and by an LP with exact certificates. For p ≥ 11 ([`notes/theorem_u_4p.md`](notes/theorem_u_4p.md)) the support patterns are not used. If one coordinate plane of the independent type has k = 1, the argument of §7 gives (*), which Theorem 5.4 excludes. Otherwise the pair distributions h_s are controlled by arithmetic: the ramification of p in the field of r² forces the degree of h_s mod p to be 0 or k/2, a discrete Fourier transform on H excludes k/2, and the constant case leaves three explicit shapes (a doubled cross, two parallel pairs, four lines), which a count of the lines of the fourth class excludes. Then, with only "every 3-subnet is special", step 4 goes through. Theorem U also gives an unconditional statement about nets: for p ≥ 5, no net of order 4p has classes 1, 2 and four more classes such that all 16 of its 3-subnets containing 1 or 2 are special (order 12: three more classes, 9 subnets).

**Theorem D** ([`notes/theorem_d.md`](notes/theorem_d.md), [`notes/thresholds.md`](notes/thresholds.md)). Theorem U holds for every m ≥ 2 when p > max(5m³/4, W(m)). A first version (§7) needed p > max(m⁵, 8m⁴, 7^{m−1}). Types I and II give (*) as before, and Theorem G' excludes (*) in this range. For the independent type, the Fourier transform of each pair distribution lives on the origin and k lines through it. Vanishing moments, the valuation of the exponential sums at the prime above p, and a norm bound give k < 2.74m² (no flatness is assumed). Then integrality forces every pair distribution to be a sum of at most m lines. A geometric count excludes k ≥ 2 (for p > m⁵), and for k = 1 a cyclotomic divisibility argument turns the independent type into (*). §9 lowers both parts of the threshold. The arithmetic of §8 shows that h_s is constant mod p for every m; then a variance count gives the sum-of-lines shape already for p > m², and a count of the lines of class 4 on planes with exact multiplicities excludes k ≥ 2 for p > 5m³/4 (p ≤ m³/4 for k even, by a complete-mapping argument; p ≤ 11m³/9 for k odd). And (*) is excluded for p > W(m): the pigeonhole box of Theorem G' is replaced by a short vector of the lattice Z^r + Z·((y_j − y_0)/p)_j, measured in the quadratic form Σ g_j x_j², which with Lemma B gives a contradiction. For m = 5 a scan with exact certificates (7 ≤ p ≤ 31) and Lemma B alone (37 ≤ p ≤ 179) show that (*) is impossible for every p ≥ 7. With Proposition 6.7 this gives Theorem D, and also an unconditional statement: in this range no net of order pm has classes 1, 2 and m more classes such that all 3-subnets containing 1 or 2 are special. Theorem 9.5 also lowers the threshold of Theorem B to p > W(m).

**Counting non-special triples** ([`notes/counts.md`](notes/counts.md)). Without any hypothesis, Theorem U limits how many triples of points on a line of a plane of order 4p can be special. For two points u, v of the line, the points j with {u, v, j} special split into coherence classes of size at most min(p, m) − 1 (Lemma 2.3), and two of them are coherent exactly when all four triples of {u, v, j, j'} are special. A double count of pairs of points against 4-sets of points (Theorem 10.3) gives at least 78, 374, 1083 non-special triples on every line for n = 12, 20, 28 (27–30% of all triples), and asymptotically at least one third. We do not know whether these bounds are attained.

## Confidence

| part | method | confidence |
|---|---|---|
| codes, duality, hypothesis ⇒ dim N_K = C(k, 2) | by hand; duality also checked on PG(2, q), q ≤ 9, and on the Hall plane of order 9 and its dual | 97–99% |
| special 3-nets, types, coherent classes | by hand | 97% |
| Moorhouse's Lemma 3.5 for any order; structure (*) | by hand; support patterns enumerated by three programs (two independent) | 95–99% |
| n = 12, 20, 28: shapes of the multiplicities (LP), coordinates and search | computer, at least two independent implementations; exact Farkas certificates for 12 and 28; CP-SAT, CaDiCaL and a separate DFS; controls of orders 25 and 9 find genuine 4-nets | 95–99% |
| Lemma B, Theorem G' | by hand | 95% |
| m = 4, 11 ≤ p ≤ 211 | computer, two implementations; exact certificates | 95%; not machine-checked, no longer needed for Theorems A and C |
| (*) impossible for m = 4, p ≥ 17: two values and a square ([`notes/order_4p.md`](notes/order_4p.md), §5.5) | by hand; 17 ≤ p ≤ 131 by a table | machine-checked (Lean 4) inside a projective plane |
| **Theorem A** (all 4p) | | machine-checked (Lean 4) |
| **Theorem B** | | **88%** |
| Theorem U: the independent type (support patterns, linear patterns, n = 28 patterns with k = 2, 3) | by hand; support patterns by two independent programs; LP, CP-SAT and exact Farkas certificates | n = 12, 20, 28: machine-checked (Lean 4) inside a projective plane |
| the case k = n − 1 ⇔ all 3-subnets special; net statement; counts | by hand | 95% |
| Theorem U for m = 4, p ≥ 11: degree of h_s mod p is 0 or k/2, degree k/2 impossible (DFT on H), shapes X, Π, IV excluded by a count | by hand; intermediate statements checked by computer for small p | 92% for arbitrary nets; inside a projective plane: machine-checked (Lean 4), partly by another route |
| **Theorem C** (all n = 4p, case k = n − 1 only) | | machine-checked (Lean 4) |
| independent type ⇒ (*) for p > max(m⁵, 8m⁴): bound on k, sum-of-lines shape, k ≥ 2 excluded, k = 1 reduced | by hand; valuation bound and sum-of-lines shape checked by computer for p ≤ 17 | 95% |
| independent type ⇒ (*) for p > 5m³/4: h_s constant mod p, sum-of-lines shape for p > m², k ≥ 2 excluded by counts | by hand | 94% |
| (*) impossible for p > W(m) (shortest lattice vector + Lemma B) | by hand; W(m) over all multiplicity types by two independent programs (m ≤ 20; one program up to m = 30) | 95% (m ≤ 9) |
| m = 5: (*) impossible for every p ≥ 7 | computer, two implementations; exact Farkas certificates for 29,958 quadruples (p ≤ 31); Lemma B alone for 37 ≤ p ≤ 179 | 97% |
| **Theorem D** (Theorem U for every m and p > max(5m³/4, W(m)), case k = n − 1 only) | | **90%** |
| unconditional counts: at least 78, 374, 1083 non-special triples on every line (n = 12, 20, 28; Cor. 10.5) | by hand from Theorem U and Lemma 2.3; numbers by exact computation, two independent programs | 95% (given Theorem U) |

Theorems A and C are machine-checked (Lean 4) for every odd prime p; the remaining trust is in the definitions listed in [`lean-orders-4p/README.md`](lean-orders-4p/README.md). The percentages in the table refer to the hand proofs and the separate computations. We have compared Hypothesis M with the text of the 1991 paper and of the 2009 web page (see above). Details are in [`notes/assembly.md`](notes/assembly.md), §4.2.

## Contents

- [`notes/codes.md`](notes/codes.md): the code of the plane (Prop. 1.1), relation spaces of nets (Lemma 1.2), the duality (Theorem 1.3), the hypothesis and (E) (Prop. 1.5).
- [`notes/nets.md`](notes/nets.md): relations of 3-nets (Lemma 2.1), orthogonality inside a plane (Lemma 2.2, not needed for the main theorems), coherent classes (Lemma 2.3), types of 4-nets (Prop. 2.5), models.
- [`notes/lemma_x.md`](notes/lemma_x.md): Moorhouse's Lemma 3.5 for any order (Lemma 3.1), structure (*) (Prop. 3.2), the computations for n = 12, 20, 28 (Props. 3.3–3.6), Lemma X for these orders (Theorem 3.7).
- [`notes/order_4p.md`](notes/order_4p.md): homometry (Lemma 5.1), Lemma B (5.2), Theorem G' (5.3), Lemma X for all 4p (Theorem 5.4), Theorems A and B, a second proof for p ≥ 17 (§5.5).
- [`notes/theorem_u.md`](notes/theorem_u.md): the three types without dim N = 6 (Lemma 6.1), support patterns of the independent type (Prop. 6.2), linear patterns (Prop. 6.3), n = 28 (Lemma 6.4), Theorem U (6.5), the net statement (Cor. 6.6), the case k = n − 1 (Prop. 6.7), Theorem C for n = 12, 20, 28, unconditional counts (Cor. 6.8, proved in §10).
- [`notes/theorem_u_4p.md`](notes/theorem_u_4p.md): Theorem U for every order 4p: the case k = 1 (§8.1), the degree of h_s mod p (Lemma 8.1), degree k/2 excluded (Prop. 8.2), the constant case (Prop. 8.3), Theorem U (8.4), the net statement (Cor. 8.5), Theorem C for every odd p; a control sieve (§8.6).
- [`notes/theorem_d.md`](notes/theorem_d.md): the independent type for large p: a bound on k (Lemmas 7.1–7.3, Prop. 7.4), the sum-of-lines shape (Prop. 7.5), k ≥ 2 excluded (Prop. 7.6), reduction to (*) (Lemma 7.7, Thm. 7.8), Theorem U for every m (7.9), the net statement (Cor. 7.10), the first form of Theorem D.
- [`notes/thresholds.md`](notes/thresholds.md): lower thresholds: h_s constant mod p for every m (Lemma 9.1), the sum-of-lines shape for p > m² (Prop. 9.2), k ≥ 2 excluded (Prop. 9.3), the independent type gives (*) for p > 5m³/4 (Thm. 9.4), (*) impossible for p > W(m) (Thm. 9.5), Theorem U and the net statement in the new range (Thm. 9.7, Cor. 9.8), Theorem D, m = 5 for every p ≥ 7 (Prop. 9.9).
- [`notes/counts.md`](notes/counts.md): counting non-special triples: (F1)–(F4) (Lemma 10.1), a local count (Prop. 10.2), the global count (Thm. 10.3), 78 / 374 / 1083 (Cor. 10.5), asymptotics and sharpness.
- [`notes/homologies.md`](notes/homologies.md): a homology group of order n − 1 makes the 3-nets on its axis non-special (Prop. 11.1); so a plane of order 24 with a homology of order 23 would contradict the assumption of Theorem C for p = 3 (Cor. 11.2). §11.3: other collineations fixing three points of a line (elements of order p, Lemma 11.3; of order prime to p, Lemma 11.5; a bound of p − 2 special third points per pair, Prop. 11.6; counts for order 20, Cor. 11.7) and the relations forced in 11-nets of order 20 (Remark 11.9). They only force non-special triples and exclude no collineation group.
- [`notes/assembly.md`](notes/assembly.md): the chain (Theorem 4.1), Theorems A, B, C and D, a table of methods and confidence, other orders, numbering.
- [`code/author/`](code/author/): the author's programs and logs.
- [`code/independent/`](code/independent/): the independent re-implementations and checks.
- [`lean-orders-4p/`](lean-orders-4p/): a Lean 4 / Mathlib proof of Theorems A and C for every order 4p, p an odd prime, with Lemma X and Theorem U for 4-nets inside a projective plane of order 4p; all computer steps are checked inside the Lean kernel. The theorems are conditional on the hypothesis, as above: they do not prove that planes of these orders do not exist.

## Literature: what we read

- **G. E. Moorhouse**, *p-Ranks of Nets* (slides), [ericmoorhouse.org/slides/quasigp.pdf](https://ericmoorhouse.org/slides/quasigp.pdf). **Read.** It restates the 1991 conjecture for p ∥ n, with its consequence for squarefree n and n ≡ 2 (mod 4), and lists cases where it is known.
- **G. E. Moorhouse**, *Codes of nets and projective planes*, Contemp. Math. 523 (2010), [ericmoorhouse.org/pub/4nets.pdf](https://ericmoorhouse.org/pub/4nets.pdf). **Read.** It treats only nets of prime order. We use its Lemma 3.5, after checking that the proof works for any order, and quote its Conjecture 1.3 for the word "any". Its Theorems 3.3, 3.4 and 3.8 are the prime-order counterparts of our Lemma 2.1, Lemma 1.2 and Theorem U.
- **G. E. Moorhouse**, *Bruck nets, codes, and characters of loops*, Des. Codes Cryptogr. 1 (1991) 7–29, [ericmoorhouse.org/pub/loop1.pdf](https://ericmoorhouse.org/pub/loop1.pdf) (the author's version). **Read in part**: the introduction with Conjecture 1.1, the definition of the code and the p-rank (§2), Theorem 4.2 (the p-rank of a 3-net; this is our Lemma 11.0) and Corollary 4.3 (§4), and Theorem 5.1 with the rank argument in its proof (§5).
- **G. E. Moorhouse**, *On codes of Bruck nets and projective planes*, in *Coding Theory, Design Theory, Group Theory* (Marshall Hall Conference), Wiley, 1993, 237–242, [ericmoorhouse.org/pub/dp.pdf](https://ericmoorhouse.org/pub/dp.pdf). **Read in part**: the introduction. Its "Main Conjecture" is the 1991 conjecture stated for p ∥ n, with "any (k − 1)-subnet" explained as omitting one of the k parallel classes.
- **G. E. Moorhouse**, *Codes of nets with translations*, in *Advances in Finite Geometries and Designs*, Oxford Univ. Press, 1991, 327–336, [ericmoorhouse.org/pub/james.pdf](https://ericmoorhouse.org/pub/james.pdf). **Read.** Its Theorem 5 restates Theorem 4.2 of the 1991 paper above, and its Theorem 1.9 the consequence for squarefree n and n ≡ 2 (mod 4).
- **G. E. Moorhouse**, *Ranks of nets*, Quasigroups and Related Systems 14 (2006) 61–72, [ericmoorhouse.org/pub/qrs.pdf](https://ericmoorhouse.org/pub/qrs.pdf). **Read.** Several proofs of the 3-net theorem (its Theorem 3.1 is the statement for any order), and 4-nets of prime order.
- **G. E. Moorhouse**, *The Howard–Myrvold 4-net of order 10*, web page, revised December 2009, [ericmoorhouse.org/pub/howard_myrvold.html](https://ericmoorhouse.org/pub/howard_myrvold.html). **Read.** Source of the revised conjecture and of the Latin squares of the counterexample.
- **L. Howard, W. Myrvold**, *A counterexample to Moorhouse's conjecture on the rank of nets*, Bull. Inst. Combin. Appl. 60 (2010) 101–105. **Not read**; we rely on the author's web page (Moorhouse, above) and our own recomputation of the ranks.
- **E. F. Assmus Jr., J. D. Key**, *Designs and their Codes*, Cambridge Univ. Press, 1992, Ch. 6. **Not read.** The facts we need (Prop. 1.1) are proved in [`notes/codes.md`](notes/codes.md) without it.
- **S. T. Dougherty**, *Planes, nets, and codes*, Math. J. Okayama Univ. 38 (1996) 123–143, [PDF](https://www.math.okayama-u.ac.jp/mjou/mjou1-46/mjou_pdf/mjou_38/mjou_38_123.pdf). **Read.** Its Theorem 2.3 contains the class-sum statement of Lemma 1.2 for every order divisible by p, and its Theorem 4.1 the case |K| = n of N_K = V_K. It does not contain Theorem 1.3 for general K.
- **S. T. Dougherty**, *Nets and their codes* (1993). **Not consulted**: we could not obtain it and saw only the zbMATH review (0788.51015). It studies the code of a net, its hull and their duals, so the duality (Theorem 1.3) may be there.
- **R. Peeters**, *On the p-ranks of net graphs* (1995), and **Assmus–Drisko** (1999). **Not read** (reviews only). **L. Howard**, thesis (2009). **Not read** (not accessible).

No PDF of these works is included in this repository.

## License

Text: CC BY 4.0. Code: MIT. See [`LICENSE`](LICENSE) and [`code/LICENSE`](code/LICENSE).
