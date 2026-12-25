# 4. Assembly of the proof

## 4.1 The theorems

**Hypothesis M(n, p)** ([`codes.md`](codes.md), §1.4). For every affine plane of order n, every set K of parallel classes with 2 ≤ |K| ≤ n and every i ∈ K,
rank_p(K) − rank_p(K ∖ {i}) ≥ n − |K| + 1,
where rank_p is the F_p-rank of the point–line incidence matrix of the net formed by the classes in K.

For p ∥ n this is equivalent to Moorhouse's revised conjecture (nets completable to affine planes; his web page of December 2009) for n and p; see [`codes.md`](codes.md), §1.4.

**Theorem 4.1 (the chain).** Let n = pm with p an odd prime, p ∥ n and m ≥ 2. Suppose Lemma X holds for (p, m), that is: every 4-net of order n whose four 3-subnets are special over F_p and which has dim N = 6 is of coherent type. If Hypothesis M(n, p) holds, then there is no projective plane of order n.

*Proof.* Suppose Π is a projective plane of order n. Remove a line and let 𝒜 be the affine plane, with n + 1 parallel classes.

1. By Proposition 1.5 ([`codes.md`](codes.md)), (E) holds: dim N_K = C(|K|, 2) for all K with 1 ≤ |K| ≤ n. This uses the duality Theorem 1.3 for |K| = n, which needs the whole plane and p ∥ n.
2. In particular every 3-subnet of 𝒜 is special, and every 4-subnet has dim N = 6 ([`nets.md`](nets.md), §2.1, §2.4).
3. Fix two classes 1, 2 and a third class j_0. For every other class j, the 4-subnet {1, 2, j_0, j} is of coherent type by Lemma X. By Proposition 2.5(b), the classes j_0 and j are then coherent with respect to 1, 2.
4. Coherence is an equivalence relation, so all n − 1 classes other than 1, 2 are pairwise coherent with respect to 1, 2. Lemma 2.3 ([`nets.md`](nets.md)) gives n − 1 ≤ min(p, m) − 1. This is false, because n − 1 = pm − 1 ≥ 2p − 1 > p − 1. ∎

Step 4 would already work with min(p, m) + 1 classes besides 1 and 2. The whole plane is needed only to obtain (E) for 3 and 4 classes.

The chain uses only p ∥ n and m ≥ 2. It does not need p ≥ 5: the remark on isotropy after Lemma 2.2 and the generalized Hadamard model in §2.5 do need p ≥ 5, but they are not part of the chain.

**Theorem A.** Let p be an odd prime. If Hypothesis M(4p, p) holds, then there is no projective plane of order 4p (12, 20, 28, 44, 52, 68, 76, 92, …).

*Proof.* Lemma X holds for (p, 4): for p = 3, 5, 7 by Theorem 3.7 ([`lemma_x.md`](lemma_x.md)), and for all odd p by Theorem 5.4 ([`order_4p.md`](order_4p.md)). Apply Theorem 4.1. ∎

**Theorem B.** Let m ≥ 2 and let p be a prime with p > 7^{m−1}, or p > 6^{m−1} if m ≤ 6. If Hypothesis M(pm, p) holds, then there is no projective plane of order pm.

*Proof.* Here p > m, so p ∥ pm and p is odd. Lemma X holds by Theorem 5.3. Apply Theorem 4.1. ∎

Theorem B goes beyond Moorhouse's own consequence exactly when m is not squarefree and m ≢ 2 (mod 4) ([`order_4p.md`](order_4p.md), §5.4).

**Theorem C (weaker hypothesis, every order 4p).** Let p be an odd prime and n = 4p. If, for every affine plane of order n, every set K of n − 1 parallel classes and every i ∈ K, rank_p(K) − rank_p(K ∖ {i}) ≥ 2 (only the case |K| = n − 1 of Hypothesis M(n, p)), then there is no projective plane of order n.

*Proof.* See [`theorem_u.md`](theorem_u.md), §6.6 (n = 12, 20, 28), and [`theorem_u_4p.md`](theorem_u_4p.md), §8.5 (every 4p). Inside a plane the case |K| = n − 1 is equivalent, by the duality, to "every 3-subnet is special" (Proposition 6.7), so the chain above runs without the cases |K| ≤ n − 2 that gave dim N = 6. What replaces them is Theorem U (Theorem 6.5 for p = 3, 5, 7, Theorem 8.4 for every odd p): Lemma X holds without the assumption dim N = 6. ∎

**Theorem D (weaker hypothesis, p large).** Let m ≥ 2 and let p be a prime with p > max(5m³/4, W(m)), where W(m) is the threshold of [`thresholds.md`](thresholds.md), §9.4 (W(m) = 4.8, 18.0, 56.4, 174.5, 478.1, 1371.8, 3845.9, 11602.4 for m = 2, …, 9; the Minkowski value W_M(m) for 10 ≤ m ≤ 30; 7^{m−1} for m ≥ 31). For example m = 5: p > 174.5; m = 6: p > 478.1; m = 7: p > 1371.8; **m = 8: p > 3845.9; m = 9: p > 11602.4**. (Thresholds are real numbers: p > 174.5 means p ≥ 179.) If, for every affine plane of order n = pm, every set K of n − 1 parallel classes and every i ∈ K, rank_p(K) − rank_p(K ∖ {i}) ≥ 2, then there is no projective plane of order pm.

*Proof.* See [`thresholds.md`](thresholds.md), §9.5 (a first form with p > max(m⁵, 8m⁴, 7^{m−1}) is in [`theorem_d.md`](theorem_d.md), §7.6). As for Theorem C, with Theorem 9.7 (Theorem U for every m in this range) in place of Theorem 6.5. ∎

Theorem 9.5 also lowers the threshold of Theorem B to p > W(m) (§9.5, remark); for m = 5, Lemma X holds for every prime p ≥ 7 (Proposition 9.9).

For m = 4, Theorem C covers every odd p, so it contains the case m = 4 of Theorem D (p > 80).

## 4.2 What is proved how

| step | statement | method | confidence |
|---|---|---|---|
| Prop. 1.1 | dim C, H = C^⊥, H ⊂ H^⊥ | by hand (Smith normal form) | 99% |
| Lemma 1.2, Thm. 1.3 | class sums vanish; duality δ(K) = δ(K^c) | by hand; checked on PG(2, q), q ≤ 9, and on the Hall plane of order 9 and its dual | 98% |
| Prop. 1.5 | M(n, p) ⇒ (E) | by hand | 97% |
| Lemma 2.1, Prop. 2.5 | balanced components; types coherent / I / II_v | by hand | 97% |
| Lemma 2.3 | pairwise coherent classes ≤ min(p, m) − 1 | by hand; the bound is attained for n = 20 and n = 12 | 97% |
| Lemma 3.1 | Moorhouse's Lemma 3.5 for any order | by hand, compared with the paper | 99% |
| Prop. 3.2 | types I, II ⇒ structure (*); no type I for p = 3 | by hand; support patterns enumerated by three programs (two independent) for p = 3, 5, 7 | 95% |
| Prop. 3.3 | shapes of g: J − x^u (n = 20), J + x^u (n = 12), none (n = 28) | computer: LP and integer versions, two independent implementations; exact Farkas certificates for n = 12 and 28 | 97–99% |
| Props. 3.4–3.6 | coordinates; contradiction in every case (256 for n = 20, 16 for n = 12) | coordinates by hand; search by several encodings (two independent per order), CP-SAT, CaDiCaL and a DFS without SAT solver; controls of order 25 and 9 find genuine 4-nets | 95–97% |
| Lemma 5.1, 5.2, Thm. 5.3 | homometry, Lemma B, Theorem G' | by hand | 95% |
| Thm. 5.4 | Lemma X for m = 4, all odd p | 11 ≤ p ≤ 19: two scans (independent one without normalisation of g_2..g_4, exact Farkas certificates); 23 ≤ p ≤ 211: Lemma B alone; p ≥ 223: Theorem G' | 95%; not machine-checked, no longer needed for Theorems A and C |
| Prop. 5.5, Thm. 5.8 | (*) impossible for m = 4, p ≥ 17 (two values and a square) | by hand; 17 ≤ p ≤ 131 by a table | machine-checked (Lean 4) inside a projective plane |
| Theorem 4.1 | assembly | by hand | 97% |
| Lemma 6.1 | types I, II without dim N = 6 | by hand (§3.2 read with the span of the t_i) | |
| Prop. 6.2 | support patterns of the independent type, p = 3, 5, 7 | computer, two independent implementations | |
| Prop. 6.3, §6.5 | linear patterns ⇒ (*) in every direction; contradiction for n = 12, 20, 28 | by hand; multisets enumerated; Prop. 3.3 for n = 28 | |
| §6.5, n = 28 | patterns with k = 3 (flat; Cauchy–Davenport) and k = 2 (49 crosses, 147 parallel pairs) | by hand; enumeration, LP, CP-SAT, exact Farkas certificates | |
| Theorem 6.5 (U) | four special 3-subnets ⇒ coherent, n = 12, 20, 28 | | machine-checked (Lean 4) inside a projective plane |
| Cor. 6.6, Prop. 6.7 | net statement; the case \|K\| = n − 1 ⇔ all 3-subnets special | by hand | 95% |
| Lemmas 7.1–7.3, Prop. 7.4 | moments, valuation, lower bound for E; k < 2.74m² for p > 8m⁴ | by hand; Lemmas 7.2, 7.3 checked by computer for p ≤ 17 | |
| Prop. 7.5 | sum-of-lines shape for p > 8m⁴ | by hand; checked by computer for p ≤ 13 | |
| Prop. 7.6, Lemma 7.7, Thm. 7.8 | k ≥ 2 excluded for p > m⁵; the independent type gives (*) | by hand | 95% |
| Thm. 7.9, Cor. 7.10 | Theorem U and the net statement for every m, p > max(m⁵, 8m⁴, 7^{m−1}) | by hand | 90% |
| §8.1 | m = 4, p ≥ 11: the case k_l = 1 gives (*), excluded by Theorem 5.4 | by hand | |
| Lemma 8.1 | degree of h_s mod p is 0 or k/2 (0 if k is odd or k = 2) | by hand; checked by computer for p ≤ 17 | 97% |
| Prop. 8.2 | degree k/2 impossible (leading coefficients ±a, DFT on H) | by hand; ±1 system checked for 11 ≤ p < 400, k ≤ 18 | 96% |
| Prop. 8.3 | constant case: shapes X, Π, IV, excluded by a count | by hand; k = 2 shapes enumerated without flatness for p = 11, 13 | 93% |
| Thm. 8.4, Cor. 8.5 | Theorem U and the net statement for every order 4p | by hand | 92% (p ≥ 11, arbitrary nets); Theorem U inside a projective plane: machine-checked (Lean 4) for every p, partly by another route |
| Lemma 9.1, Prop. 9.2 | h_s constant mod p for every m; sum-of-lines shape for p > m² | by hand | 95% |
| Prop. 9.3, Thm. 9.4 | k ≥ 2 excluded (p ≤ m³/4 for k even, ≤ 11m³/9 for k odd); the independent type gives (*) for p > 5m³/4 | by hand | 94% |
| Thm. 9.5 | (*) impossible for p > W(m) (shortest lattice vector; Hermite constants for r ≤ 8, or Minkowski only) | by hand; W(m) computed over all multiplicity types by two independent programs (m ≤ 20; one program up to m = 30) | 95% (m ≤ 9) |
| Prop. 9.9 | m = 5: (*) impossible for every p ≥ 7 | 7 ≤ p ≤ 31: two scans, exact Farkas certificates (29,958 quadruples); 37 ≤ p ≤ 179: Lemma B alone; p ≥ 179: Thm. 9.5 | 97% |
| Thm. 9.7, Cor. 9.8, Theorem D | Theorem U, the net statement and Theorem D for p > max(5m³/4, W(m)) | by hand | 90% |
| Lemma 10.1, Prop. 10.2 | (F1)–(F4); every 6 classes contain ≥ 4 non-special triples, every 7 classes ≥ 7 | by hand; minima and attainment by computer, two independent programs | 96% |
| Thm. 10.3, Cor. 10.5 (= Cor. 6.8) | a plane of order 12, 20, 28 has ≥ 78, 374, 1083 non-special triples on every line (unconditional; sharpness open) | by hand; exact computation, two independent programs | 95% (given Theorem U) |
| Thm. 12.1 (Theorem V), Cor. 12.4, 12.5 | n = 20: three special 3-subnets with a common class have dependent relations; diamond-free links; ≥ 532 non-special triples on every line | by hand; LP with exact certificates, integer search (three programs); local maxima by three programs | 95%; Cor. 12.5: 93% |
| Thm. 12.7 (Theorem V for every 4p), Cor. 12.10, 12.11 | the same for every order 4p, p an odd prime; ≥ 2/5 of the triples on every line are non-special (115, 532, 1462, 5676 for n = 12, 20, 28, 44) | p ≥ 11: by hand (§8 read in one coordinate plane); p = 3, 5, 7: by hand and computer | p ≥ 11: 94%, p = 7: 94%, p = 5: 95%, p = 3: 93%; Cor. 12.11: 92% |

**Overall confidence.** Theorems A and C are machine-checked (Lean 4) for every odd prime p; the remaining trust is in the definitions listed in [`lean-orders-4p/README.md`](../lean-orders-4p/README.md). The Lean proof does not use Lemma B, Theorem G', the scans of Theorem 5.4 or the counts for the shapes X and Π of Proposition 8.3; these are hand proofs or computations, not machine-checked, and no longer needed for Theorems A and C. Theorem B: 88% (the chain is formalised for general m, but Proposition 3.2 for general m, Lemma B and Theorem G' are hand proofs). Theorem D: 90%. These are our own estimates after independent re-derivation and re-computation; the work is not peer reviewed. Hypothesis M has been compared with the text of the 1991 paper and of the 2009 web page ([`codes.md`](codes.md), §1.4). For Theorems B and D, the main remaining uncertainty is the hand argument of Proposition 3.2.

**Known results.** Whether planes of order 12, 20, 28, 44, … exist is open. Theorem A is conditional on the hypothesis, so it does not conflict with any known result. The hypothesis is consistent with the examples we computed: the product net of order 12 and group nets of order 20 (§2.5, §3.6).

## 4.3 Other orders

The method applies to n = pm with p an odd prime, p ∥ n and m ≥ 2. Lemma X is then a finite computation: the LP of §3.3, followed by a search as in §3.4–3.6 if shapes of g remain. For fixed m, Theorem 5.3 settles all p > 7^{m−1}, and Theorem 9.5 all p > W(m).

- m = 4: done for all odd p (Theorem A), and also with only the case |K| = n − 1 of the hypothesis, for all odd p (Theorem C).
- Every m ≥ 2: with only the case |K| = n − 1, p > max(5m³/4, W(m)) (Theorem D, §9.5); for m = 8: p > 3845.9, for m = 9: p > 11602.4. With the full hypothesis, p > W(m) (Theorem B with Theorem 9.5).
- m = 5: (*) is impossible for every p ≥ 7 (Proposition 9.9); order 5p is squarefree, so this is a side remark.
- Squarefree orders (15, 21, 35, …): the LP also leaves no shape for (5, 3), (7, 3), (7, 5). The author did all three; the independent check, with certificates, covers (5, 3) and (7, 3). Moorhouse's own consequence already covers these orders, so they are only a side remark (logs `qlp_*.log`, [`qcheck_small.log`](../code/independent/qcheck_small.log)).
- Not done: the orders not covered by Moorhouse's consequence with m ≠ 4, for example 24 (p = 3, m = 8), 40 (5, 8), 45 (5, 9), 48 (3, 16), and m = 8, 9 with p ≤ W(m) (m = 8: 11 ≤ p ≤ 3845). A scan as in §5.3 does not reach that far for m = 8 (about p⁶/8! orbits), and Lemma B does not prune a search, since it is not inherited by subsets. When m ≥ p the shapes of g multiply. The author's search for n = 24 did not finish.

A guess suggested by the LP data (p = 3, 5, 7 and several m): q exists only when g_i ≡ ±x^{u_i} modulo J, i.e. only when m ≡ ±1 (mod p). This is unproved.

## 4.4 Numbering

The working notes behind this repository used other labels ("theory3" to "theory9" are the derivations; reviews A–L are the independent re-checks). Correspondence:

| here | working notes |
|---|---|
| Prop. 1.1 | theory3 §1 and review A (Smith normal form proof) |
| Lemma 1.2 | review A, "hole 1" (ε_K = 0 for K ≠ I); the working notes' "k ≢ 1 (mod 5)" is not needed |
| Theorem 1.3, Cor. 1.4 | theory3 §4.2 (duality) |
| Prop. 1.5 | theory3 §4.3 (the increment was written there as ≤ \|K\|; corrected to k − 1) |
| Lemma 2.1 | theory3 §6.1 (each value m times), review of theory4 §3 |
| Lemma 2.2 | theory3 §6.1 |
| Lemma 2.3, Remark 2.4 | theory3 §6.2 (Lemma 6.2) |
| Prop. 2.5 | theory3 §6.3 and review B, hole 1 |
| §2.5 | theory3 §6.4 |
| Lemma 3.1 | theory4 §1 (Moorhouse 2010, Lemma 3.5) |
| Prop. 3.2 | theory4 §2 (structure (*)), with review C's completion of "A_4 is one point" and review D's proof that type I does not occur for p = 3 |
| Prop. 3.3 | theory4 §4.1 and §5 |
| Props. 3.4–3.6 | theory4 §4.2–4.3 and §5 |
| Theorem 3.7 | theory4 §4.4 and §5 (Lemma X) |
| Lemma 5.1, 5.2, Thm. 5.3 | theory4 §5b–5c (homometry, Lemma B, Theorem G'), with review E's two completions (ρ² ≥ 1 branch; ĝ_i(ζ^t) ≠ 0 when p ∤ m) |
| Thm. 5.4 | theory4 §5c (order 4p) |
| Theorem 4.1, A, B | theory4 §4.4, §5, §5c |
| Lemma 6.1 | theory5 §4 (remark on types I, II) |
| §6.2, Prop. 6.2 | theory5 §1, §2 |
| Prop. 6.3 | theory5 §3 |
| §6.5 | theory5 §4, §5, with review F's correction (flatness only for ⟨H, −1⟩ = F_p^*; k = 2 redone without it, parallel pairs excluded by LP) |
| Theorem 6.5, Cor. 6.6, Theorem C (n = 12, 20, 28) | theory5 §0, §4 (Theorem U, corollaries 1, 2) |
| Cor. 6.8 | theory5 §4, improved in review F (67 → 133 for n = 20); replaced by Cor. 10.5 |
| §7.1 | theory6 §1 (replaces the flatness assumption of theory5 §1.1) |
| Lemmas 7.1–7.3, Prop. 7.4 | theory6 §2 (Lemmas 6.1–6.3, Prop. 6.4), with review G's sharper bound k < 2.74m² |
| Prop. 7.5 | theory6 §3, with review G's remark that p > 2m suffices for k \| m |
| Prop. 7.6 | theory6 §4 |
| Lemma 7.7 | theory5 §7.0 (Lemma Z) |
| Thm. 7.8, 7.9, Cor. 7.10, Theorem D | theory6 §5 (Theorem 6, Theorem U for general m, corollary) |
| §8.1 | theory5 §7.1 (the case k = 1), with review H |
| Lemma 8.1 | theory7 §1 (Lemma 7.1), with review I's remark that integrality gives j ≤ k − 2, so k = 2 gives j = 0 |
| Prop. 8.2 | theory7 §5, from review H's correction of theory5 §7.2 (flatness only for ⟨H, −1⟩ = F_p^*; the degree argument and the DFT on H) |
| Prop. 8.3 | theory7 §2 (generalising theory5 §7.3 to the parallel pair), with review I's completion of the case (11, 5) and simplification of the count for Π; it replaces review H's Bessel inequality and LP for the parallel pair |
| Thm. 8.4, Cor. 8.5, Theorem C (every 4p) | theory7 §0, theory5 §7.4 |
| §8.6 | theory7 §3–§4 (one-direction sieve; Lemma 7.3 there), with review I's two corrections |
| Lemma 9.1, Prop. 9.2 | theory8 §1 (using theory7 Lemma 7.1 and §5 for general m) |
| Prop. 9.3, Thm. 9.4 | theory8 §2 (Theorem 8.1) |
| Thm. 9.5, W(m) | theory8 §3 (Theorem 8.2), with review J's points: base point at the largest multiplicity, "the worst type is a set" only computed (m ≤ 30) |
| Thm. 9.7, Cor. 9.8, Theorem D (§9.5) | theory8 §0, §4 |
| Prop. 9.9 | theory8 §6 (m = 5 scan), re-done in review J with exact certificates |
| Lemma 10.1, Prop. 10.2 | theory9 §2 ((F1)–(F4), Prop. 9.1), re-checked in review K |
| Thm. 10.3, Cor. 10.5 | review K's improvement of theory9 §2 (Prop. 9.4, which gave 69 / 321 / 911; here Remark 10.4), re-checked in review L |
