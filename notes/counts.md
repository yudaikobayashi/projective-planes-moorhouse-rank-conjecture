# 10. Counting non-special triples

Theorem C says that a projective plane of order 4p cannot have all its 3-subnets special. This note makes that quantitative, without any hypothesis: in a plane of order 12, 20 or 28, at least about 27–30% of the triples of points on every line are not special (Corollary 10.5, which replaces the earlier counts 58 / 133 / 366 of Corollary 6.8). The bound tends to one third of all triples as the number of classes grows. **These are earlier bounds:** Corollary 12.11 ([`theorem_v.md`](theorem_v.md)) gives at least 2/5 of all triples for every order 4p (115, 532, 1462, 5676 for n = 12, 20, 28, 44).

Everything here is a statement about nets. Apart from Theorem U it uses only Proposition 2.5(b) and Lemma 2.3 ([`nets.md`](nets.md)); the plane enters only through the number N = n + 1 of classes.

## 10.1 Setting

Let 𝒩 be a net of order n = pm, p an odd prime, p ∤ m, m ≥ 2, with a set Ω of N ≥ 4 classes. A triple of classes is **special** if the corresponding 3-subnet is special over F_p, and a set of classes is **complete** if all its triples are special. Put

c := min(p, m) − 1 (c = 2 for n = 12; c = 3 for n = 4p, p ≥ 5),

and assume

**(U)** every complete set of 4 classes is a 4-net of coherent type (§6.1).

For n = 12, 20, 28 this is Theorem U (Theorem 6.5), and for every n = 4p it is Theorem 8.4; no assumption on dim N is needed. For distinct u, v ∈ Ω let

N(u, v) := {j : {u, v, j} is special}, d_uv := |N(u, v)|, e_uv := N − 2 − d_uv,

so e_uv is the number of non-special triples through the pair {u, v}. On N(u, v), coherence with respect to u, v ([`nets.md`](nets.md), §2.3) is an equivalence relation; write j ~ j'.

**Lemma 10.1.** Let u, v ∈ Ω be distinct and j, j', j'' ∈ N(u, v) distinct.
(F1) If {u, v, j, j'} is complete, then j ~ j'.
(F2) If j ~ j', then {u, j, j'} and {v, j, j'} are special. Hence j ~ j' if and only if {u, v, j, j'} is complete.
(F3) Every equivalence class of ~ has at most c elements.
(F4) If j, j', j'' are pairwise coherent, then {j, j', j''} is special.

*Proof.* (F1) By (U) the 4-net is of coherent type, and by Proposition 2.5(b) (which holds without dim N = 6, §6.1) j and j' are coherent with respect to u, v.
(F2), (F4) As in the proof of Lemma 2.3, write the relations of the coherent classes as λ_k a(L_u P) + μ_k b(L_v P) + γ_k(L_k P) = 0 with λ_k, μ_k ∈ F_p^*, where a, b, γ_k are non-constant; by Lemma 2.3(i) the ratios μ_k/λ_k are distinct. For (F2) subtract μ_j times the relation of j' from μ_{j'} times the relation of j: the result (λ_jμ_{j'} − λ_{j'}μ_j) a + μ_{j'}γ_j − μ_jγ_{j'} = 0 has a non-zero coefficient at the non-constant a, so it is a non-constant relation of {u, j, j'}, which is therefore special. The same with v. The converse is (F1). For (F4) the three vectors (λ_k, μ_k) ∈ F_p² are dependent, Σ κ_k (λ_k, μ_k) = 0, and any two of them are independent, so every κ_k ≠ 0. Then Σ κ_k γ_k(L_k P) = 0 for every point P is a non-constant relation of {j, j', j''}.
(F3) A class of ~ is pairwise coherent, so Lemma 2.3 applies. ∎

(F2) and (F4) are used only for Proposition 10.2; Theorem 10.3 uses only (F1) and (F3). For n = 12 (c = 2), (F4) has no case.

## 10.2 A local count

From Lemma 10.1:

(a) If {x, y, z, w} and {x, y, z, w'} are complete (w ≠ w'), then {x, y, z, w, w'} is complete. Indeed, with respect to x, y we have z ~ w and z ~ w' by (F1), so w ~ w'; (F2) gives {x, w, w'} and {y, w, w'}, and (F4) gives {z, w, w'}. The other seven triples lie in the two given sets.
(b) There is no complete set of c + 3 classes: fixing two of them, the other c + 1 would be pairwise coherent by (F1), against Lemma 2.3. (This is Corollary 6.6, which needs even less.)

**Proposition 10.2.** Under (U), every 6 classes contain at least 4 non-special triples and every 7 classes at least 7. For c = 2 every 5 classes contain at least 2. These values are attained by hypergraphs satisfying (a) and (b); for 7 classes, for example, by the 7 lines of a Fano plane.

*Proof.* Let W be a set of 5 classes that is not complete. Two complete 4-subsets of W share 3 classes, so by (a) W would be complete; hence W has at most one complete 4-subset. Each of the other four 4-subsets contains a non-special triple, and each triple of W lies in two 4-subsets of W, so W contains at least 2 non-special triples. This is the case of 5 classes for c = 2, where W cannot be complete by (b).
Let now |W| = 6. Two complete 5-subsets of W would share 4 classes S; with W = S ∪ {a, b}, (a) applied to the 4-sets in S ∪ {a} and S ∪ {b} shows that every triple {a, b, s}, s ∈ S, is special, so W would be complete, against (b) (for c = 2 there is no complete 5-set at all). So at least five 5-subsets of W are not complete, each with at least 2 non-special triples, and each triple of W lies in three 5-subsets: at least ⌈10/3⌉ = 4. For 7 classes: seven 6-subsets with at least 4 each, each triple in four of them: at least 7. Attainment was found by computer (§10.4). ∎

Averaging over all sets of 6 classes gives at least (4/20)·C(N, 3) = C(N, 3)/5 non-special triples (266 for N = 21, 58 for N = 13, 731 for N = 29). The global count below is stronger.

## 10.3 A global count

Let μ be the number of non-special triples, s := C(N, 3) − μ the number of special ones, and P := C(N, 2).

**Theorem 10.3.** Under (U),

P · h(3s/P) ≤ 3μ(N − 3), where h(d) := d(d − c)/2 + (N − 2 − d)(N − 3 − d).

*Proof.* Let X be the number of pairs ({u, v}, {j, j'}) of disjoint pairs of classes with j, j' ∈ N(u, v) and j ≁ j'.

*Lower bound.* Fix {u, v}. By (F3) the classes of ~ on N(u, v) have sizes a_i ≤ c, so there are at most Σ C(a_i, 2) ≤ (c − 1)d_uv/2 coherent pairs, and at least C(d_uv, 2) − (c − 1)d_uv/2 = d_uv(d_uv − c)/2 non-coherent ones. So X ≥ Σ_{uv} d_uv(d_uv − c)/2.

*Upper bound.* An element ({u, v}, {j, j'}) of X is a 4-set Q = {u, v, j, j'} with a split {u, v} | {j, j'}. By (F1) Q is not complete; since {u, v, j} and {u, v, j'} are special, {u, j, j'} or {v, j, j'} is not. If Q contains exactly k non-special triples, the number of splits of Q with this property is x(k) = 0, 3, 1, 0, 0 for k = 0, 1, 2, 3, 4. (k = 1: the three pairs not inside the non-special triple T, and then T is on the other side. k = 2: the two triples share a pair {a, b}; the only pair inside neither is the remaining one, with {a, b} on the other side. k ≥ 3: every pair lies in a non-special triple.) In each case x(k) ≤ 3k − 2·C(k, 2) (the right-hand side is 0, 3, 4, 3, 0; equality for k = 0, 1, 4). Write k_Q for the number of non-special triples in Q. Each non-special triple lies in N − 3 sets Q, so Σ_Q k_Q = μ(N − 3). Two distinct non-special triples lie in a common Q exactly when they share a pair {u, v}, and then Q is their union; so Σ_Q C(k_Q, 2) = Σ_{uv} C(e_uv, 2). Hence

X ≤ Σ_Q x(k_Q) ≤ 3μ(N − 3) − Σ_{uv} e_uv(e_uv − 1).

*Combination.* Together, Σ_{uv} h(d_uv) ≤ 3μ(N − 3), with e_uv = N − 2 − d_uv. The function h is a quadratic with leading coefficient 3/2, hence convex, and Σ_{uv} d_uv = 3s since each special triple contains three pairs. Jensen's inequality gives P·h(3s/P) ≤ Σ_{uv} h(d_uv). ∎

**Remark 10.4.** Dropping the term Σ e_uv(e_uv − 1) gives the first form P·(3s/P)(3s/P − c)/2 ≤ 3μ(N − 3), with μ ≥ 69, 321, 911 for n = 12, 20, 28. That form is never attained for these N: equality would need every 4-set to contain at most one non-special triple, so no two non-special triples could share a pair, which allows at most C(N, 2)/3 of them (70 for N = 21).

**Corollary 10.5.** Let Π be a projective plane of order n ∈ {12, 20, 28} and ℓ a line of Π, and call a triple of points of ℓ special if the corresponding 3-subnet of Π ∖ ℓ is special. Then at least

- **78** of the C(13, 3) = 286 triples (27.3%) for n = 12,
- **374** of the C(21, 3) = 1330 triples (28.1%) for n = 20,
- **1083** of the C(29, 3) = 3654 triples (29.6%) for n = 28

are not special. Applied to the dual plane, the same holds for the triples of lines through any point.

*Proof.* Theorem 10.3 with N = n + 1 and c = 2, 3, 3. The left-hand side is convex in s and the right-hand side 3(C(N, 3) − s)(N − 3) is linear, so the admissible s form an interval [0, s_max]; exact computation gives s_max = 208, 956, 2571. ∎

All three are earlier bounds: [`theorem_v.md`](theorem_v.md) gives **115** for n = 12, **532** for n = 20 and **1462** for n = 28 (Corollaries 12.5 and 12.11).

**Asymptotics.** Write σ = s/C(N, 3) and t = 1 − σ. Since 3C(N, 3)/P = N − 2, for fixed c and N → ∞ the inequality becomes σ²/2 + t² ≤ t, i.e. (3t − 1)(t − 1) ≤ 0, so t ≥ 1/3 − o(1). By Theorem 8.4, (U) holds with c = 3 for every n = 4p, p ≥ 5, so in a plane of order 4p the proportion of non-special triples on a line is at least 1/3 − o(1) as p → ∞ (Corollary 12.11 improves this to 2/5 for every p). The proof of Theorem 10.3 uses only (U) and Lemma 2.3, so it applies wherever Theorem U is available (for example in the range of Theorem 9.7, with c = m − 1); we have not computed those bounds.

**Is the bound sharp?** No: for n = 4p it is improved by Corollary 12.11. For other orders pm this is open. Equality in Theorem 10.3 would require every 4-set of classes to contain 0, 1 or 4 non-special triples, all d_uv to be equal, and every N(u, v) to be split by ~ into classes of size exactly c. We do not know whether such a configuration exists, let alone inside a plane. The bound is a counting consequence of Theorem U; it goes in the direction "many non-special triples" and does not by itself bring a contradiction closer.

## 10.4 Checks and confidence

| step | statement | method |
|---|---|---|
| Lemma 10.1 | (F1)–(F4) | by hand, from Theorem U, Prop. 2.5(b), Lemma 2.3 |
| Prop. 10.2 | 6 classes: ≥ 4, 7 classes: ≥ 7 (c = 2: 5 classes ≥ 2) | by hand; the minimum and its attainment by computer, two independent programs |
| Thm. 10.3 | the counting inequality | by hand; x(k) checked by computer over all 16 configurations |
| Cor. 10.5 | 78, 374, 1083 | exact rational computation, two independent programs |

Programs:

- Author: [`count_bound.py`](../code/author/count_bound.py) → `count_bound.log` (the first form, Remark 10.4: 69, 321, 911). [`local_counts.py`](../code/author/local_counts.py) `t c` → `local_counts.log` (CP-SAT, optimal for t ≤ 7: minima 2 (t = 5, c = 2), 4 (t = 6), 7 (t = 7)).
- Independent, written without reading the author's programs: [`count_check.py`](../code/independent/count_check.py) → `count_check.log` (both forms of Theorem 10.3 for every s, exact; Proposition 10.2 by exhaustive search over the sets of missing triples). [`count_check2.py`](../code/independent/count_check2.py) → `count_check2.log` (a second program, written without reading `count_check.py`: x(k) over all configurations of a 4-set, s_max = 208, 956, 2571, the admissible s form an interval, and the first form again).

**Confidence.** Lemma 10.1 and Proposition 10.2: 96%. Theorem 10.3 and Corollary 10.5 as consequences of (U): **95%**. As statements about planes they also rest on Theorem U for 4-nets inside a projective plane: machine-checked (Lean 4) for n = 12, 20 and 28. These are our own estimates after independent re-derivation and re-computation; not peer reviewed.

The re-checks found no gap. They corrected two points of wording, adopted above: "j ≁ j' ⇒ Q is not complete" is exactly the contrapositive of (F1), and the bound needs only (F1) and (F3); equality x(k) = 3k − 2C(k, 2) holds for k = 0 as well as k = 1, 4. The improvement from the first form (69 / 321 / 911) to Theorem 10.3 (78 / 374 / 1083) was found during the first re-check and confirmed by a second.
