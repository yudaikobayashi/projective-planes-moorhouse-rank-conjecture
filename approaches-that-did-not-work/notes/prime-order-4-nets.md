# Moorhouse's inequality for 4-nets of prime order, by hand for all primes: where it stopped

> One of the approaches that did not work; see the [README](../README.md) of this folder. The pseudo-models PM1–PM10 it refers to are defined [there](../README.md#pseudo-models). Programs: [`../code/k4-prime-order/`](../code/k4-prime-order/). English summary of three working logs (2026-12-27). The partial theorems that survived independent re-checking (Lemma D, Theorem N, Lemma A, Theorems M, S, I, J) are published, with proofs, in the [notes of this repository](../../notes/) (`sidon-sets-and-4-nets*.md`, `sidon-p-sets-in-the-plane.md`, `beyond-sidon.md`); they are not repeated here. Labels: [hand], [comp], [rec] earlier records, [lit].

**Status.** Not peer reviewed, not formalised. Derivations and programs were made by AI (Claude, Anthropic). This direction was closed on 2026-12-27 with an estimated 3 % chance of a proof for all primes; it does not touch order 20 (the order-4p non-existence needs the conjecture for k ≥ 5 at order 4p).

## 1. The open case [lit, rec]

Moorhouse 2010 (Theorems 1.6, 3.9; read): for a 4-net of prime order p with at least one cyclic 3-subnet, d = dim(relations/constants) ≤ 3 with equality iff Desarguesian. Open: s = 0 (no cyclic 3-subnet), p ≥ 13, d ≥ 3. A relation places the lines of class i at points A_i ⊂ F_p^d with a₁ + a₂ + a₃ + a₄ = 0 at every point of the net; Z = all zero-sum 4-tuples ⊇ net; in the Sidon case |Z| = 2p² − p.

## 2. Pseudo-solutions (PM10)

* A₁ = A₂ = A₃ = A₄ = A with A = −A (e.g. {(t, t³, t⁵)}): satisfies all exponential-sum identities (R), homometry and T2, but is no net. Any argument that uses only (R) and direction theorems cannot exclude s = 0, d ≥ 3. The Howard–Myrvold counterexample of order 10 has this "all classes equal" shape.
* Real joint distributions: the one-relation statements (★K) "K ≤ 2p − 1" and (★T) "a relation takes no value three times" are false over the reals; at p = 17, 11 of 14 sampled distributions with a triple value pass the value-level LP. So statements about one relation were abandoned.
* A = −A = 3A (orbit unions of the scalar group ⟨3, −1⟩) satisfies the identities of the 3 + 1 type (§3) — so that case needs the Sidon property essentially.

## 3. What was reached, and the exact stopping points

| # | angle | outcome | stopped at |
|---|---|---|---|
| 1 | LP duals of (★T), (★K) by hand | abandoned | §2 |
| 2 | identities obtained by summing Z over a line | **Lemma D**: minimal Z with fibres ≤ 2 is a "double net" N ∪ N′ sharing one transversal and the relation space | Latin property enters only at pairs with r = 1; fibres ≥ 3 have no U |
| 3 | contradiction from the double net | none | N′ has the same relations and the same Z; all counts agree |
| 4 | rigidity from triangles of differences | **Theorem N** (± translates impossible), Lemma A (arc rigidity, p ≥ 7) | accidental zero-sum triples (≈ p³ for d = 3) |
| 9 | closure of forced coincidences | seeds of size 2 start no chain | too weak |
| 13 | double nets in terms of A₁..A₄ only (blocks, involutions ι_kl, graph Θ, orientation condition) | all conditions satisfiable | classification of Sidon sets with equal difference sets |
| 15 | the tensor Σ a₁⊗a₂⊗a₃ | it is alternating (correction of an earlier "symmetric part" statement in the same log) | cancels between N and N′ |
| 16 | enumeration | p = 7, 11, 13: the only zero-sum Sidon p-set in F_p² is the parabola; p = 7, d = 3: 9,872 framed sets, the only equal-difference partner is ±A | d = 3 only for p = 7 |
| 17 | multipliers (Galois action, prime ideal valuations) | **Theorem M**: type 3 + 1 has d = 2 when −3 generates the squares mod p (later Theorems S, I, J extend to index ≤ 3) | multipliers exist only when three classes are translates |
| 18 | type 3 + 1 for all p via moment polynomials | case of q with a multiple linear factor open | function identities stop being polynomial identities above degree p |
| 19 | p-rank of the centroid 2-(p, 3, 2) design | only d ≤ (p − 1)/2 | Gram matrix 4(pI − J) |

The full list of 19 angles plus the later ones is in this folder's README (rows K1–K19, N1–N4).

**What separates d = 2 from d = 3 was not found** except in the 3 + 1 case ("A is not in a plane" and "one point can be cut out by a polynomial of degree ≤ (p − 3)/2").

## 4. Later extension (same day) and why it stops for index ≥ 4

The property (P_H) (for all u with S(u) ≠ 0 there are a centre and a sign character of H = ⟨−μ, −ν⟩) is the whole information of the identity (E); the smaller H, the weaker it is ({(t, t², t³)} is "centrally symmetric" in every direction for H = {±1}). For index [F_p* : H] ≥ 4 the counting identities (pairs, triples, energy, the 3-AP identity (T)) are, on average over directions, indistinguishable from a Poisson model (fibre statistics ≈ k), so piling up indices 4, 6, … one by one does not lead to a uniform argument [est, not a proof]. Remaining primes for type 3 + 1 below 400: 61, 73 (index 6), 193 (12), 271, 307 (9), 313 (4). Projecting F_p³ to the plane keeps (E) but loses Sidon; what remains is a "2-(p, 3, 2) design with centroids", for which no tool is known.

## 5. Restart conditions

A new tool for double nets other than type 3 + 1 (cross-class multipliers, e.g. under the assumption that classes are images of each other under linear maps), or for the non-Sidon case; a lower bound for the p-rank of the centroid design; or a rational expression of the centre γ(u) valid for e ≥ √p.
