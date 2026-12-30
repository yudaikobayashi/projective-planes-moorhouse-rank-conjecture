# The net tools of 2026-12-27 applied to planes of order 4p: what they give and what stops them

> One of the approaches that did not work; see the [README](../README.md) of this folder. The pseudo-models PM1–PM10 it refers to are defined [there](../README.md#pseudo-models). Programs referred to below are in [`../code/plane-from-nets/`](../code/plane-from-nets/). This note is reproduced from the working record with file paths adapted; its content is unchanged unless marked *[edited]*.
> *[edited]* References: `codes.md` and `stages-…-top-stage.md` (VS1–VS5) are in the [notes of this repository](../../notes/); Propositions B, L, P ("`extendability-and-the-stages.md`"), Theorem M ("`the-violating-5-nets-are-maximal.md`") and Theorem 9 ("`odd-frobenius-orders-and-the-group-free-form.md`") are from working notes on the counterexample family, summarised in the README of [moorhouse-rank-conjecture-counterexamples-odd-primes](https://github.com/yudaikobayashi/moorhouse-rank-conjecture-counterexamples-odd-primes); Theorem 9 and Proposition B were published there later, in [group-free-form-prime-two-and-order-21.md](https://github.com/yudaikobayashi/moorhouse-rank-conjecture-counterexamples-odd-primes/blob/main/notes/group-free-form-prime-two-and-order-21.md) and [centre-class-formula-and-excess.md](https://github.com/yudaikobayashi/moorhouse-rank-conjecture-counterexamples-odd-primes/blob/main/notes/centre-class-formula-and-excess.md).

**Status.** Not peer reviewed, not formalised, not independently re-checked. Hand proofs below; the finite statements were computed (§7). Derivations and programs were made by AI (Claude, Anthropic). **No non-existence result is obtained.** Nothing here is claimed to be new; §2, §3 and §5 are short consequences of the notes cited.

Notation as in `codes.md`, `stages-of-the-dihedral-family-and-the-top-stage.md` (VS3), `extendability-and-the-stages.md` (Propositions B, P) and `odd-frobenius-orders-and-the-group-free-form.md` (Theorem 9): 𝒜 an affine plane of order n = pm, p ∥ n, I its n + 1 classes, P its points, F = F_p, C_i ⊂ F^P the span of the lines of class i, C_T = Σ_{j∈T} C_j, N_K the relation space, d(K) = dim N_K, δ(K) = d(K) − C(|K|, 2), inc_T(i) = d(T ∪ i) − d(T), W_i(T) ⊂ F^{X_i} the space of i-components of the relations of T ∪ i.

## 0. Summary

| | statement | kind |
|---|---|---|
| §1 | In a plane, Theorem 9(a) (inc_T(i) = dim(C_i ∩ C_T) = n − dim σ_i(C_T^⊥)) is the duality W_i(M) = W_i(T)^⊥ of Proposition P(a); it gives no further condition. | remark |
| Prop. 1 (§2) | For every prime p ≥ 5 there is a p² × p(p+1) matrix M′ over Z_(p) with M′ᵀM′ = MᵀM, M′M′ᵀ = pI + J and all class row sums 1 (M the incidence matrix of AG(2, p)) whose F_p-relation spaces satisfy the duality but have d = 2 on most triples of classes. So "every 3-subnet is special" (the hypothesis of Theorem C) does not follow from the Gram identities, the class structure and p-integrality, even for m = 1. The only axiom this model lacks is that each C_i is closed under the entrywise product. Computed for p = 5, 7. | barrier, computed |
| Prop. 2 (§3) | The *generic profile* (d(K) = |K| − 1 for |K| ≤ n/2) is consistent with everything linear. In it the middle stage k = n/2 + 1 holds with **equality** and all stages k ≥ n/2 + 2 fail. The weakest statement that excludes it is G\*: some n/2 classes carry a non-constant relation ⟺ some n/2 + 1 classes have p-rank ≤ n(n−1)/2 + n/2 (200 for n = 20, 72 for n = 12). | reduction |
| Prop. 3 (§4) | Relations of K over Z/n ⟷ integer functions on the points that are rational combinations of the lines of K (constant line sums on every class outside K). The second moment of such a function is the self-orthogonality of the code; nothing more. | reformulation |
| Prop. 4 (§5) | A net with a transversal has no map onto a complete affine plane of order s unless s² | n. So the quotient AG(2, 4) that produces the stage-5 failures of the dihedral family cannot occur for 5 classes of a plane of order 4p. | lemma (known cases: Prop. T, Theorem M) |
| Prop. 5 (§6) | For an arbitrary point set S of the projective plane: dim V_S + #(lines missing S) = dim H + dim V′_S. | checked on PG(2,5), PG(2,7) |
| §8 | 20 ideas and where each stops. None survives. | table |

## 1. Theorem 9 inside a plane

For T ⊂ I ∖ {i} and M = I ∖ (T ∪ i), Proposition P(a) gives inc_T(i) + inc_M(i) = n and W_i(M) = W_i(T)^⊥. Theorem 9(a) says inc_T(i) = n − dim σ_i(C_T^⊥). Since σ_i(C_T^⊥) = W_i(T)^⊥ (proof of Theorem 9(a)), the two statements together say σ_i(C_T^⊥) = W_i(M): the i-profiles of the point functions orthogonal to the lines of T are exactly the i-components of the relations of the complementary classes. Indeed, for any K ≠ ∅, I,

N_K ≅ C_{K^c}^⊥ / C_I^⊥ (modulo the class-constant line sums),  Ψ ↦ (line sums of Ψ on the classes of K),

because Σ_{i∈I} s_i(L_i(P)) = nΨ(P) + ΣΨ for every function Ψ on P with line sums s_i. This is Theorem 1.3 of `codes.md` written on points. So Theorem 9 adds no constraint in a plane.

For a non-special triple {a, b, i} and M its complement: C_M^⊥ = C_I^⊥ ⊕ ⟨L_a − L_b, L_a − L_i⟩ (one line from each class), and σ_i(C_M^⊥) = ⟨1⟩; for a special triple there is one more dimension, with σ_i-image ψ_i. So the hypothesis of Theorem C is: for every triple, C_M^⊥ is strictly larger than C_I^⊥ ⊕ ⟨L_a − L_b, L_a − L_i⟩.

## 2. A p-local pseudo-plane with non-special triples

Let M be the n² × n(n+1) point–line matrix of an affine plane of order n, p ∥ n, G = MᵀM (blocks nI on a class, J between classes). Let v ∈ Z^P with (i) Σ_P v_P = 0, (ii) every line sum s(L) of v divisible by p, (iii) v·v = pu with p ∤ u. Put O = I − 2vvᵀ/(v·v) and M′ = OM = M − (2/(v·v)) v sᵀ.

**Proposition 1.** (a) M′ has entries in Z_(p); M′ᵀM′ = G; M′M′ᵀ = nI + J; every class block of M′ has row sums 1.
(b) The F_p-relation spaces N′_K = ker(M′_K mod p) satisfy Lemma 1.2 and the duality of Theorem 1.3 of `codes.md`.
(c) For AG(2, 5) and AG(2, 7) and v a lift of a random polynomial of degree ≤ p − 2: d′ = 2 on 12 or 14 of the 20 triples (p = 5), on 48 or 50 of the 56 triples (p = 7), where δ′ = −1 on all 70 quadruples and the same on the complements. In AG(2, p) itself δ ≡ 0.
(d) An integer matrix with the properties (a) is a 0/1 matrix, i.e. an affine plane. The span of a class of M′ modulo p is not closed under the entrywise product (dimension of C_i + C_i∗C_i is 9 or 10 instead of 5, p = 5).

*Proof.* (a) O is orthogonal, O𝟙 = 𝟙 by (i), and v_P s(L)/(v·v) ∈ Z_(p) by (ii), (iii). M′M′ᵀ = O(nI + J)Oᵀ. M′𝟙_{X_i} = O𝟙 = 𝟙. (b) The proofs of Proposition 1.1, Lemma 1.2 and Theorem 1.3 use the Gram identities and the Smith form over Z_(p) only: a relation f gives Gf ≡ 0, which is the class-sum statement, and C′^⊥ ⊂ C′ of codimension 1 follows from the determinant. (d) Column sums are 𝟙ᵀM′ = n and column norms are n, so Σ c(c − 1) = 0 over a column; integers with this property are 0 or 1. (Ryser's theorem on integral normal solutions is the classical form; not re-read.) The rest is computation. ∎

(v exists: the dual of the line code of AG(2, p) consists of the polynomials of degree ≤ p − 2; lifts can be adjusted by multiples of p to get (i) and (iii).)

**Consequences.** 1. The top stage (rank increment ≥ 2 at k = n − 1) is not a consequence of C^⊥ ⊂ C, dim C = (n² + n + 2)/2, the class structure and integrality at p. In the list of the README (§2) this is pseudo-model 1 in a p-local form with classes.
2. Independently, an argument for the top stage that does not use m ≥ 2 would show that every 3-subnet of every plane of prime order is cyclic, which with Moorhouse 2010, Theorem 3.8 (as quoted in the repository; the last implication to the plane was not re-derived here) is the open question on planes of prime order. This is pseudo-model 4.
3. So a proof must use that each C_i is a subalgebra of F^P (0/1 columns), for at least three classes together, and the cofactor m. The known arguments of this kind are Moorhouse's theorem for 3-nets and the exponential sums behind Theorems U and V; both bound the number of special triples from above.

Remark (85 %). A single reflection changes each d(K) by at most 1: N′_K = {f : M_K f ≡ c (t_K·f) v}, t = s/p, c = 2/u.

## 3. The generic profile and the weakest statement that excludes it

Let n be even. Call the function d(K) = |K| − 1 for 1 ≤ |K| ≤ n/2 (only class-constant relations), extended by the duality to |K| ≥ n/2 + 1, the *generic profile*. For n = 20: p-ranks 19k + 1 for k ≤ 10 classes and 190 + k for k ≥ 11; for n = 12: 11k + 1 for k ≤ 6 and 66 + k for k ≥ 7.

**Proposition 2.** (a) For |T| = n/2 and M = I ∖ (T ∪ i), also |M| = n/2 and e_T(i) = −e_M(i): at the middle stage k = n/2 + 1 a failure for (T, i) is a strict inequality for (M, i).
(b) In the generic profile: inc_T(i) = 1 for |T| ≤ n/2 − 1, = n/2 for |T| = n/2 (equality in Moorhouse's inequality), = n − 1 for |T| ≥ n/2 + 1 (excess n − 1 − |T|). All triples are non-special. Theorems U, V, Lemma 2.3 and the counts of the repository are vacuous for it.
(c) The following are equivalent for a plane of order n: (i) the profile is not generic; (ii) some n/2 classes carry a non-constant relation; (iii) some n/2 + 1 classes have p-rank ≤ n(n − 1)/2 + n/2; (iv) for some class i and some n/2 + 1 other classes T, a difference of two lines of class i is not in C_T.

*Proof.* (a) VS3(1). (b) Direct from the duality: d(K) = d(K^c) + n(2k − n − 1)/2. (c) Monotonicity of W_i(T) in T and the duality. ∎

So every argument through ranks alone has to prove G\* := (ii) first, and G\* is still far from "all triples special". G\* asks for a structure in an arbitrary plane; ten classes of a net of order 20 look independent to every local count (pseudo-model 3), and the only forced relations are those that the dimension of C forces, which appear exactly from n/2 + 1 classes on. [multiclass-relations-z4-and-special-triples.md](multiclass-relations-z4-and-special-triples.md) §1 reached the same place from the other side ("a k-net whose (k−1)-subnets have no relation has at most … relations"); what is added here is that the middle stage is exactly tight, so the first stage whose proof would help is k = n/2 + 2, i.e. nets with 12 classes of order 20 (8 classes of order 12), of which no example is known.

Correction of a figure in the brief: for n = 20, dim C = 211 and dim C^⊥ = 210, so C/C^⊥ has dimension 1 (spanned by 𝟙), not 2.

## 4. Relations as integer point functions

**Proposition 3.** Let K ⊂ I, ∅ ≠ K ≠ I.
(a) If Ψ : P → Z has the same sum c on every line of every class outside K, then (s_i mod n)_{i∈K} is a relation of K over Z/n up to a constant: Σ_{i∈K} s_i(L_i(P)) = nΨ(P) + ΣΨ − |K^c| c.
(b) Every F_p-relation f of K arises so: for integer lifts f̃_i, Ψ = (Σ_{i∈K} f̃_i∘L_i)/p is integral, has constant line sums outside K, and s_i = m f̃_i + const on class i.
(c) n ΣΨ² = (ΣΨ)²/n + Σ_{i∈I} Σ_{L∈X_i} (s_i(L) − ΣΨ/n)² for every real Ψ (the classes give an orthogonal decomposition of the functions on P). For Ψ as in (b) the integrality of ΣΨ² is f·f ≡ 0 (mod p), i.e. H ⊂ H^⊥; the parity ΣΨ² ≡ ΣΨ is automatic for m = 4.

So the functions of (a) are the integer points of the rational span of the lines of K, and N_K measures the index of the lattice of the lines in its saturation. Third moments need the triple correlations of three classes and are not determined. This is the lattice level (pseudo-models 1 and 5); it is recorded because it puts the 5-part and the 4-part of n = 20 in one object, but the two parts separate by the Chinese remainder theorem ([multiclass-relations-z4-and-special-triples.md](multiclass-relations-z4-and-special-triples.md) §4).

## 5. No complete quotient

**Proposition 4.** Let 𝒩 be a net of order n with a transversal, s ≥ 2, and φ a map from the points of 𝒩 to the points of an affine plane 𝔅 of order s such that s + 1 classes of 𝒩 are mapped to the s + 1 classes of 𝔅, lines to lines, n/s lines onto each line. Then s² | n.

*Proof.* For a transversal t let w(Q) = |t ∩ φ^{-1}(Q)|. Each line of 𝔅 is the image of n/s lines, each meeting t once, so every line sum of w is n/s. A function on an affine plane with all line sums equal is constant, so w = n/s². ∎

For n = 4p: no 5 classes of a plane fibre over AG(2, 4), and for p = 3 no 4 classes fibre over AG(2, 3) (this is Proposition T of `moorhouse_multiclass`; the quotient of order 4 is the one of Theorem M of `the-violating-5-nets-are-maximal.md`). The five classes {∞, 1, 2, 3, 4} of the counterexamples of order 4p map onto AG(2, 4); so that mechanism for a stage-5 failure is absent from planes. By Proposition P(c) a plane of order 4p must still contain failing pairs; they are of the group-free kind dim(C_i ∩ C_T) > |T| (as in the Howard–Myrvold net), for which no structure theory exists. No contradiction follows.

With a non-trivial elation g of 𝒜 (centre i on the axis ℓ_∞): (1 − g)N_K ⊂ N_{K∖i} for i ∈ K. This is the group-free shadow of the operator ∂ of the dihedral family (VS2(2)); without a collineation there is no such operator, since the perspectivities between two lines of class i depend on the centre. For g of order p and the generic profile it is consistent (rank 9 onto the constants for n = 20).

## 6. Arbitrary point sets

For a set S of points of Π let V_S (V′_S) be the space of the words of H supported on the lines meeting S (missing S).

**Proposition 5.** dim V_S + #(lines missing S) = dim H + dim V′_S.

*Proof.* As Theorem 1.3: restrict H to the lines missing S; the kernel is V_S, and the orthogonal space of the image consists of the words of C on these lines, which have pencil sum 0 at a point of S and so lie in H. ∎

For S ⊂ ℓ_∞ this is Theorem 1.3. For three non-collinear points the lines through them form a 3-net of order n − 1 on the points off the triangle, and p ∤ n − 1, so no relation is forced. No set S is known that must carry a non-constant word in every plane.

## 7. Computations

One thread, a few seconds each.

| program | output | content |
|---|---|---|
| `pseudo_model.py p trials 1` | `pseudo_model_5.out`, `pseudo_model_7.out` | Proposition 1: exact identities over Q, p-integrality, d′(K) for all K, duality |
| `schur_check.py 5` | `schur_check_5.out` | Proposition 1(d): the class spans of M′ are not closed under the entrywise product |
| `general_duality.py p` | (printed; 0 violations of 300 for p = 5, 7) | Proposition 5 on PG(2, 5), PG(2, 7), random S |

## 8. The ideas and where they stop

PM1–PM5 are the pseudo-models of the README (1 rational/p-local, 2 p-adic twin, 3 local random, 4 m = 1, 5 type II integer solutions).

| # | idea | verdict | stopped by |
|---|---|---|---|
| 1 | Theorem 9(a) for nets inside the plane | equals Proposition P(a) | duality (tautology) |
| 2 | sums of increments over chains, with supermodularity | formal functions d_0, d_1 satisfy all of it | Prop. P(d), VS3; PM1 |
| 3 | top stage ≥ 2 from C^⊥ ⊂ C | false in the p-local pseudo-plane (Prop. 1) | PM1 (p-local), PM4 |
| 4 | use that C_i is a subalgebra: products of relations | only f·f = 0; every identity obtained by multiplying and summing follows from the pointwise relation | no new identity |
| 5 | integer carry function Ψ, exact second moment, integrality, parity | self-orthogonality again; parity automatic for m = 4 | PM1, PM5 |
| 6 | Z/n-relations, saturation of the line lattice | 5-part and 4-part separate | closed entrance (Z/4 note) |
| 7 | G\*: a non-constant relation on n/2 classes | no existence principle | PM3; the "lower bound for special" wall |
| 8 | bound the essential relations at k = n/2 + 1 | the generic profile has equality there | tight; needs k ≥ n/2 + 2 |
| 9 | exponential sums and Parseval over all n + 1 classes | only characters of weight ≤ 2 are determined | closed (multiclass note §2); PM1 |
| 10 | group-free H¹ for (C_i ∩ C_T)/⟨1⟩ via perspectivities | transport depends on the centre; no operator | PM3 |
| 11 | ∂ from an elation; Theorem 9(b) for a semiregular group | consistent with the generic profile; bound trivial | needs a collineation |
| 12 | the mechanism of the counterexamples inside a plane | complete quotient impossible (Prop. 4); failures in a plane are elsewhere | no contradiction |
| 13 | 4-side: no 5 classes over AG(2, 4) | improves a bound that needs the unproved Theorem U′ | closed entrance (Z/4 note) |
| 14 | pencils of non-collinear point sets | duality holds (Prop. 5), nothing forced | PM1 |
| 15 | vectors ψ^{ab} of the special pairs at a point: isotropic, disjoint pairs orthogonal | bounds special triples from above only | upper side |
| 16 | order 20: C/C^⊥, discriminant; 20 = 4² + 4 (Bruck's bound with equality for subplanes of order 4) | C/C^⊥ is 1-dimensional; the subplanes appear only on the special side | PM1; upper side |
| 17 | special triple = word of weight 3(n − m) on three pencils; weights | enumerator not determined | closed (order10_as_theory) |
| 18 | stage 4 for all 4-nets of order 20 | may be provable (no transport obstacle for p = 5), but does not touch the generic profile | detour |
| 19 | special ⟺ a non-constant f with (f(L(x, y))) of rank ≤ 2 | Moorhouse's 3-net theorem restated | nothing new |
| 20 | i-profiles of transversals in σ_i(C_T^⊥) | inside a plane the known transversals are lines (trivial profiles); others are Rédei-type sets whose existence is not forced | Prop. L |

## 9. Confidence

Proposition 1(a), (b), (d): 97 % (exact arithmetic for p = 5, 7; proof two lines). 1(c): computed, one program. Proposition 2: 97 %. Proposition 3: 95 %. Proposition 4: 97 %. Proposition 5: 98 % (300 random sets for each of p = 5, 7). Remark after Proposition 1: 85 %.

## 10. Assessment

Reaching the non-existence of a plane of order 20 from this entrance: below 1 %. The rank theory of nets, including today's group-free form, is a theory of the p-local lattice plus upper bounds for special triples; non-existence needs a lower bound (G\* at least), and nothing here produces one.
