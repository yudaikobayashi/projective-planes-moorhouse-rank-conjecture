# Approaches that did not work: Moorhouse's rank conjecture, nets, lattices and invariants

What was tried in December 2026 to prove the hypothesis of Theorem A or Theorem C of this repository, or the case k = 4 of the conjecture for all primes, and why each attempt stopped; and attempts to get non-existence from the integral lattice of the incidence matrix or from a new invariant. For readers who want to know whether an idea has already been tried.

All results obtained on special triples bound them from above. The hypothesis needs them from below.

**Not peer reviewed, not formalised. Derivations and programs were made by AI (Claude, Anthropic). Most items were examined once.** Nothing in this folder proves or disproves the existence of a plane, and nothing outside this folder depends on it.

Labels in the notes: [lit] read in a primary source; [rec] taken from earlier working records; [comp] computed; [hand] hand argument, not independently re-checked unless stated; [est] estimate; [mem] from memory, not checked.

## Pseudo-models

We call *pseudo-model* an object that is not a projective plane of order n but shares a large part of the structure of one. An argument that a pseudo-model satisfies cannot prove non-existence. Before working on an idea, check that it uses a property that each of them lacks. The numbering is that of the working records; those not needed here are left out.

| | pseudo-model | definition | what it passes | how to kill it |
|---|---|---|---|---|
| PM1 | rational / p-local equivalent | a rational matrix A with A Aᵀ = AᵀA = nI + J (exists whenever Bruck–Ryser holds); more strongly, p-adic integral solutions for every p (the genus of the lattice) | everything functorial in A over Q or Z_p: Hasse invariants, Hermitian forms, Smith forms locally, characteristic polynomials, ranks of linear functors, local lattice invariants | use integrality *globally* (classes, positions of entries), not only locally |
| PM2 | p-adic twin | for p ∤ n: PG(2, q) with q a prime, q ≡ n (mod p^k) (Dirichlet), for any k | every identity "f(n) ≡ 0 (mod p^j)" or "f(n) ∈ Z_(p)" that is derived for all planes from the axioms by counting (any denominator); with a collineation, the twin can be chosen with the same fixed structure (order 18: p = 7, 19) | use the arithmetic of the prime divisors of n, an inequality, or a congruence to a modulus at which n has no prime-power neighbour (modulo 16: n ≡ 6, 10, 12, 14; modulo 9: n ≡ 6) |
| PM2′ | twin on the side p ∣ n | PG(2, p^a) for p^a ∥ n | the local structure of the p-adic code of the plane | couple information at two different primes |
| PM3 | local random model | the first-moment ("expected number") model of a plane: conditions on configurations of small radius | every condition of radius r as long as the expected number of solutions is ≫ 1. Calibrations: Glynn-type counting acts only at about n + 1 to n + 2 points; the order-10 searches die where the expected count drops below 1; for order 18 with a collineation of order 19 the border is at 4 rows | global quantities, or a computation that goes past the border (which is what the order-10 search did) |
| PM4 | the case m = 1 | for n = pm with p ∥ n: the same argument applied with m = 1, i.e. to a plane of prime order p, where planes exist | every argument that does not use m > 1. Such an argument would prove something false, or prove that all planes of prime order are Desarguesian. Neighbouring sizes play the same role (n = 2 for order 10: Fano plane, [8, 4, 4] code; m = 3 for GH(4m; EA(4)), see PM9) | use m > 1 essentially, or be empty for prime orders |
| PM5 | Type II integral solutions | integral A with A Aᵀ = nI + J that are not incidence matrices after sign changes (Ryser; Hall–Ryser for n = 10; Johnsen 1966). Exist for n = 2, 4, 8, 10, 12, 18, 20, 26, 50; for n = 12, 20 a simple construction from a Hadamard matrix of order n | the row lattice, integrality, positivity of rows, everything that uses A only through A Aᵀ | the 0/1 property of columns: the extended column code doubly even, the 2-adic quadratic form q_w (normality) |
| PM7 | quantum model | pairs of entangled quantum Latin squares (AME(4, n) states); quantum versions of planes (synchronous games) | everything not using commutativity of entries. Entangled quantum Latin squares exist for order 6 (Rather et al.); without entanglement, orthogonal quantum Latin squares of order 6 do not exist (Ball–Simoens), so this passes only in the entangled form. For synchronous games the statement is from the working records and was not checked | arguments that use commutativity |
| PM9 | GH(12; EA(4)) | the generalized Hadamard matrix of order 12 over Z₂², which exists | every invariant of GH(4m; EA(4)) derived for all odd m (relevant because a (C, ℓ)-transitive plane of order 20 gives a GH(20; EA(4))) | use m = 5 |
| PM10 | symmetric pseudo-solutions for 4-nets | for 4-nets of prime order: all four classes equal to one centrally symmetric set A = −A in F_p^d (e.g. {(t, t³, t⁵)}); also real (non-integral) joint value distributions | all exponential-sum identities, homometry, direction theorems; one-relation statements about values | use the Latin property / Sidon property essentially |

## Methods

91 rows. Columns: *why it stopped*; *stopped by*: a pseudo-model (previous section) or the kind of fact ("automatic" = holds in every plane-like object for a formal reason; "restatement" = equivalent to the original problem; "size" = beyond computation; "wrong direction" = gives upper bounds where lower bounds are needed); *odds*: the subjective estimate recorded at the time that the direction leads to non-existence ("—" = none recorded). "This row only" means that no note describes the idea further. The identifiers are those of the working records.

### Nets inside a plane, order 4p

| id | method | aim | why it stopped | stopped by | odds | note |
|---|---|---|---|---|---|---|
| H1 | "Extends to a plane ⇒ special" from arguments that do not use m | hypothesis of Theorem C | would prove that planes of prime order are Desarguesian | PM4 | < 1 % | [multiclass-relations-z4-and-special-triples](notes/multiclass-relations-z4-and-special-triples.md) |
| H2 | Mann's transversal argument with values in Z₅ | forbid or force special 3-nets | the sum is 0 for odd p; group 3-nets extend | no obstruction | < 1 % | [multiclass-relations-z4-and-special-triples](notes/multiclass-relations-z4-and-special-triples.md) |
| H3 | All stages with k ≤ n/2 + 1 classes (the half that is a statement on nets) | force special triples | consistent with "no special triple at all" | wrong direction | < 1 % | [multiclass-relations-z4-and-special-triples](notes/multiclass-relations-z4-and-special-triples.md) |
| H4 | Lifting to Z/25, Smith form of a plane of order 20 | new invariants | the chain of Lander has one step | PM1 | < 1 % | [multiclass-relations-z4-and-special-triples](notes/multiclass-relations-z4-and-special-triples.md) |
| H5 | Collineation groups acting on relation spaces (order 20) | force special triples | groups force only "not special" | wrong direction | < 1 % | [multiclass-relations-z4-and-special-triples](notes/multiclass-relations-z4-and-special-triples.md) |
| M1 | Structure theory of relations that essentially involve k ≥ 4 classes | an upper bound to compare with the forced rank | transport from prime order for k ≤ 5; "relation ⇒ special triple" is false for k = 4, p ≥ 7 | PM4 (transport) | < 1 % | [multiclass-relations-z4-and-special-triples](notes/multiclass-relations-z4-and-special-triples.md) |
| M2 | Value distributions of a relation, p = 3, k = 4 (order 12) | exclude 4-class relations in a plane | four types remain with a transversal | not decided | < 1 % | [multiclass-relations-z4-and-special-triples](notes/multiclass-relations-z4-and-special-triples.md) |
| M3 | Vertex type: difference matrices over Z_p attached to cliques | rules for special triples | bounds special triples from above; 115/286 is not improved | wrong direction | < 1 % | [multiclass-relations-z4-and-special-triples](notes/multiclass-relations-z4-and-special-triples.md) |
| M4 | Z/4 in the role of F_p (4 exactly dividing n) | a lower-bound principle without the m = 1 obstruction | needs a principle forcing Z₂²-special 3-nets; none known | open step | — | [multiclass-relations-z4-and-special-triples](notes/multiclass-relations-z4-and-special-triples.md) |
| M5 | Coherence theorem for four Z₂²-special 3-subnets | conditional theorem n ≡ 4 (mod 8) | one exponential-sum identity is not enough | open step | — | [multiclass-relations-z4-and-special-triples](notes/multiclass-relations-z4-and-special-triples.md) |
| M6 | Euclidean weights modulo 8 of Z/4-relations | extra congruence | follows from the class sums modulo 4 | automatic | — | [multiclass-relations-z4-and-special-triples](notes/multiclass-relations-z4-and-special-triples.md) |
| P1 | Group-free form of the increment formula, applied inside a plane | new rank conditions | equals the duality of the net and its complement | restatement | < 1 % | [nets-tools-applied-to-planes](notes/nets-tools-applied-to-planes.md) |
| P2 | Sums of increments along chains, supermodularity | force one large increment | explicit formal functions satisfy everything | PM1 | < 1 % | [nets-tools-applied-to-planes](notes/nets-tools-applied-to-planes.md) |
| P3 | Top-stage increment ≥ 2 (hypothesis of Theorem C) from C^⊥ ⊂ C | non-existence for all orders 4p | false for the reflected matrices (Proposition 1 of the note) | PM1 (p-local), PM4 | < 1 % | [nets-tools-applied-to-planes](notes/nets-tools-applied-to-planes.md) |
| P4 | Products of relations (the class spans are algebras) | a non-linear identity | only f·f = 0; the rest follows from the pointwise relation | nothing new | < 1 % | [nets-tools-applied-to-planes](notes/nets-tools-applied-to-planes.md) |
| P5 | Integral carry function of a relation, second moment, parity | integrality obstruction | self-orthogonality again; parity automatic for m = 4 | PM1, PM5 | < 1 % | [nets-tools-applied-to-planes](notes/nets-tools-applied-to-planes.md) |
| P6 | Relations over Z/n, saturation of the line lattice | combine the 5-part and the 4-part | the parts separate (Chinese remainder theorem) | PM1 | < 1 % | [nets-tools-applied-to-planes](notes/nets-tools-applied-to-planes.md) |
| P7 | G*: some n/2 classes carry a non-constant relation | exclude the generic rank profile | no principle produces a relation | PM3 | < 1 % | [nets-tools-applied-to-planes](notes/nets-tools-applied-to-planes.md) |
| P8 | Bound the essential relations at k = n/2 + 1 | contradiction at the middle stage | the generic profile has equality there; needs k ≥ n/2 + 2 | tight | < 1 % | [nets-tools-applied-to-planes](notes/nets-tools-applied-to-planes.md) |
| P9 | Exponential sums and Parseval over all n + 1 classes | rigidity for k ≥ 5 | only characters of weight ≤ 2 are determined | PM1 | < 1 % | [nets-tools-applied-to-planes](notes/nets-tools-applied-to-planes.md) |
| P10 | Group-free H¹ through perspectivities | replace the operator given by a group | the transport depends on the centre | PM3 | < 1 % | [nets-tools-applied-to-planes](notes/nets-tools-applied-to-planes.md) |
| P11 | The operator given by an elation; semiregular groups | force relations | consistent with the generic profile; needs a collineation | hypothesis not forced | < 1 % | [nets-tools-applied-to-planes](notes/nets-tools-applied-to-planes.md) |
| P12 | The mechanism of the counterexamples of order 4p, inside a plane | a failing stage | the complete quotient AG(2,4) is impossible in a plane (Proposition 4 of the note) | no contradiction | < 1 % | [nets-tools-applied-to-planes](notes/nets-tools-applied-to-planes.md) |
| P13 | 4-side: no 5 classes over AG(2,4) | use 4 exactly dividing n | improves a bound that rests on an unproved statement | open step | < 1 % | [nets-tools-applied-to-planes](notes/nets-tools-applied-to-planes.md), [multiclass-relations-z4-and-special-triples](notes/multiclass-relations-z4-and-special-triples.md) |
| P14 | Pencils of non-collinear point sets | duality for other sets | the duality holds, nothing is forced | PM1 | < 1 % | [nets-tools-applied-to-planes](notes/nets-tools-applied-to-planes.md) |
| P15 | Vectors attached to the special pairs at a point (isotropic, orthogonal for disjoint pairs) | count special triples | bounds them from above only | wrong direction | < 1 % | [nets-tools-applied-to-planes](notes/nets-tools-applied-to-planes.md) |
| P16 | Order 20: the discriminant C/C^⊥; 20 = 4² + 4 | order-specific structure | C/C^⊥ is 1-dimensional; subplanes occur only on the special side | PM1, wrong direction | < 1 % | [nets-tools-applied-to-planes](notes/nets-tools-applied-to-planes.md) |
| P17 | A special triple as a word of weight 3(n − m) | weight enumerator | not determined | size | < 1 % | [nets-tools-applied-to-planes](notes/nets-tools-applied-to-planes.md) |
| P18 | Stage 4 for all 4-nets of order 20 | part of the conjecture | does not touch the generic profile | detour | < 1 % | [nets-tools-applied-to-planes](notes/nets-tools-applied-to-planes.md) |
| P19 | Special ⇔ a non-constant f with (f(L(x, y))) of rank ≤ 2 | linear-algebra criterion | Moorhouse's theorem on 3-nets restated | restatement | < 1 % | [nets-tools-applied-to-planes](notes/nets-tools-applied-to-planes.md) |
| P20 | Profiles of transversals | restrict further classes | the known transversals are lines; others are not forced | hypothesis not forced | < 1 % | [nets-tools-applied-to-planes](notes/nets-tools-applied-to-planes.md) |

### Nets of prime order, k = 4

| id | method | aim | why it stopped | stopped by | odds | note |
|---|---|---|---|---|---|---|
| K1 | Turn the LP certificates for one relation into a hand proof | all primes | the triple-value statement passes the LP at p = 17; false over the reals | PM10 | 3 % (all primes) | [prime-order-4-nets](notes/prime-order-4-nets.md) |
| K2 | Sum relation identities over the solutions Z on a line | structure of extremal Z | gives Lemma D (double net); the Latin property enters only at pairs with r = 1 | partial result | — | [prime-order-4-nets](notes/prime-order-4-nets.md) |
| K3 | Contradiction from the double net | exclude d = 3 | the second net has the same relations and the same Z | symmetric | — | [prime-order-4-nets](notes/prime-order-4-nets.md) |
| K4 | Rigidity from triangles of differences | exclude Sidon sets | gives Theorem N; accidental zero-sum triples (about p³ for d = 3) stop the general case | partial result | — | [prime-order-4-nets](notes/prime-order-4-nets.md) |
| K5 | Rigid families that are not Sidon | the same | no contradiction with p² non-trivial additive quadruples | PM10 | — | [prime-order-4-nets](notes/prime-order-4-nets.md) |
| K6 | Third and fourth moments | bounds | the Latin property gives lower bounds only | wrong direction | — | [prime-order-4-nets](notes/prime-order-4-nets.md) |
| K7 | Gram matrices of fibre functions | rank bounds | inner products known only for u′ = ±u | empty | — | [prime-order-4-nets](notes/prime-order-4-nets.md) |
| K8 | p-rank and lattice index of the incidence matrix of Z | bound d | the inequality has the wrong direction; restates d | wrong direction | — | [prime-order-4-nets](notes/prime-order-4-nets.md) |
| K9 | Closure under forced coincidences | bound d by seeds | two seeds start no chain | too weak | — | [prime-order-4-nets](notes/prime-order-4-nets.md) |
| K10 | Extend by a fifth class when a type-0 relation exists | apply Moorhouse's theorem | the relations of the net do not pass to the new 4-subnets | no transfer | — | [prime-order-4-nets](notes/prime-order-4-nets.md) |
| K11 | Local analysis of the pencil in the reduction to one relation | exclude d = 3 | self-consistent; restates d ≥ 3 | restatement | — | [prime-order-4-nets](notes/prime-order-4-nets.md) |
| K12 | Low-degree algebraic families, webs | classification | no handle for degree ≳ p^{1/8} | too weak | — | [prime-order-4-nets](notes/prime-order-4-nets.md) |
| K13 | Write double nets through the four sets A_i only | reduce to sets | all conditions can hold; reduces to sets with equal difference sets | open step | 5 % | [prime-order-4-nets](notes/prime-order-4-nets.md) |
| K14 | Two class-wise orthogonal pairs of squares | the same | orthogonality is automatic | nothing new | — | [prime-order-4-nets](notes/prime-order-4-nets.md) |
| K15 | The tensor Σ a₁⊗a₂⊗a₃ (alternating) | an invariant separating d = 2, 3 | cancels between the two nets | nothing new | — | [prime-order-4-nets](notes/prime-order-4-nets.md) |
| K16 | Complete enumeration for small p | pattern | p ≤ 13 for d = 2 (only parabolas); only p = 7 for d = 3 | size | — | [prime-order-4-nets](notes/prime-order-4-nets.md) |
| K17 | Multipliers (Galois action and valuations) for type 3 + 1 | exclude type 3 + 1 | gives Theorem M under a condition on p; needs three translate classes | partial result | — | [prime-order-4-nets](notes/prime-order-4-nets.md) |
| K18 | Type 3 + 1 for all p through moment polynomials | the same | the case of a multiple factor is open | open step | 25 % (type 3 + 1 only) | [prime-order-4-nets](notes/prime-order-4-nets.md) |
| K19 | p-rank of the 2-(p, 3, 2) design of centroids | bound d | d ≤ (p−1)/2 only | too weak | — | [prime-order-4-nets](notes/prime-order-4-nets.md) |
| N1 | Index of ⟨3, −1⟩ at least 4 (Sidon type 3 + 1, after Theorems S, I, J) | all primes | the counting identities cannot be told from a Poisson model as the index grows | PM3 (analogue) | — | [prime-order-4-nets](notes/prime-order-4-nets.md) |
| N2 | Four classes that are different scalar multiples of one set | multipliers | the valuation identity has no maximum principle | too weak | — | [prime-order-4-nets](notes/prime-order-4-nets.md) |
| N3 | General 4-tuples of sets | a fourth identity across classes | the orthogonal array conditions are exhausted by three identities | free | — | [prime-order-4-nets](notes/prime-order-4-nets.md) |
| N4 | Pseudo-solutions A_i = A = −A of the exponential-sum identities | (test object) | satisfy all of them without being a net | PM10 | — | [prime-order-4-nets](notes/prime-order-4-nets.md) |

### Integral lattice classes

| id | method | aim | why it stopped | stopped by | odds | note |
|---|---|---|---|---|---|---|
| L1 | Theta series of degree 1 (also with w, shadows, Elkies' characterisation of Z^N) | recognise Z^N among the unimodular overlattices of the row lattice | linear functionals of the type distribution; the same information as MacWilliams and Gleason | restatement | < 1 % | [lattices-and-invariants](notes/lattices-and-invariants.md) |
| L2 | Siegel–Weil, mean representation number | existence or non-existence from the mean | the mean is 10^−508 for n = 10 and already 10^−7 for n = 7, where planes exist | PM3 | < 0.5 % | [lattices-and-invariants](notes/lattices-and-invariants.md) |
| L3 | Kneser neighbours | walk in the genus | is switching of codes: a search, not an invariant | restatement | < 0.5 % | [lattices-and-invariants](notes/lattices-and-invariants.md) |
| L4 | Hecke operators and theta series of degree ≥ 2 on the genus | joint distribution of two words | no computation and no theory in rank 111; the same as genus-2 weight enumerators | size | < 2 % | [lattices-and-invariants](notes/lattices-and-invariants.md) |
| L5 | Theta series with spherical coefficients | use the coordinates of Z^N | the coordinates are the unknown matrix A | circular | — | [lattices-and-invariants](notes/lattices-and-invariants.md) |
| L6 | Partial completion: k columns plus an arbitrary unimodular lattice | an intermediate relaxation | the local conditions are automatic for pairwise 1-intersecting (n+1)-sets | automatic | — | [lattices-and-invariants](notes/lattices-and-invariants.md) |

### Invariants designed against the pseudo-models

| id | method | aim | why it stopped | stopped by | odds | note |
|---|---|---|---|---|---|---|
| S1 | Signs of perspectivities, parity of the ensemble | parity obstruction | the F₂-linear conditions (Francetić–Herke–Wanless) leave about 2^{C(n,2)} types | known, free | < 0.5 % | [lattices-and-invariants](notes/lattices-and-invariants.md) |
| S2 | Second Stiefel–Whitney class of the bundle of perspectivities | spin lift | zero on every 2-cycle; no closing relation in an abstract plane | free | — | [lattices-and-invariants](notes/lattices-and-invariants.md) |
| S3 | Lift of the Latin square relation to the double cover of S_{n²} | the same | no canonical lift of row permutations | free | — | [lattices-and-invariants](notes/lattices-and-invariants.md) |
| S4 | Character sums over sharply 2-transitive sets | other characters than the sign | statistics determined by two points reduce to one bit | known | — | [lattices-and-invariants](notes/lattices-and-invariants.md) |
| S5 | Permanents and immanants of A | arithmetic conditions | only lower bounds, or dependence on the identification of points with lines | free | — | [lattices-and-invariants](notes/lattices-and-invariants.md) |
| S6 | Integrality of compound matrices Λ^k(A), Cauchy–Binet | intermediate integral conditions | follows from the integrality of A | restatement | — | [lattices-and-invariants](notes/lattices-and-invariants.md) |
| S7 | A second anticommuting frame in the Clifford algebra; integral spinor lattices | new local invariants | determined by local double cosets: Smith form plus the spinor class below | PM1 | — | [lattices-and-invariants](notes/lattices-and-invariants.md) |
| S8 | β = Dickson invariant of A on 1^⊥ plus the sign of det A (n odd) | a sign obstruction for odd n | always 0: a 2-adic local theorem | PM1, PM2 | — | [lattices-and-invariants](notes/lattices-and-invariants.md) |
| S9 | Spinor class S(g) of the similitude of Z^{N,1} attached to A | next invariant after the Smith form | every rational similitude has one; no global relation between the local parts | PM1 | — | [lattices-and-invariants](notes/lattices-and-invariants.md) |
| S10 | ε_{p,p′}: comparison of the orientations that two primes p, p′ exactly dividing n put on the point set | an invariant that is empty for prime powers | well defined, but takes both values on 2-(23,11,5) designs; no second evaluation | free | < 0.5 % | [lattices-and-invariants](notes/lattices-and-invariants.md) |
| S11 | Relative orientation of points and lines | obstruction to correlations or polarities | equals the sign of det A for every p | automatic | — | [lattices-and-invariants](notes/lattices-and-invariants.md) |
| S12 | Reciprocity law for the class of units c | a product formula between primes | says only that c is a global rational number | PM1 | — | [lattices-and-invariants](notes/lattices-and-invariants.md) |
| S13 | Hecke operator T_n for O(N,1), automorphic forms | a trace formula | average over the genus, or a restatement | restatement | — | [lattices-and-invariants](notes/lattices-and-invariants.md) |
| S14 | Fourier coefficient of index nI + J of the N-th power of a Riemann theta function of degree N | a second evaluation | AᵀA written as a sum over rows | restatement | — | [lattices-and-invariants](notes/lattices-and-invariants.md) |
| S15 | Derived category of the bipartite quiver, Euler form, Coxeter transformation | integral class of the Euler form | indefinite, so the class is determined by the genus | PM1 | — | [lattices-and-invariants](notes/lattices-and-invariants.md) |
| S16 | Krein parameters of the coherent configuration on antiflags | feasibility conditions | parameters are polynomials in n | polynomial in n | — | [lattices-and-invariants](notes/lattices-and-invariants.md) |
| S17 | Hasse invariants of the eigenspaces of derived schemes | Hilbert-symbol conditions | only the Bruck–Ryser shape is compatible with prime orders | polynomial in n | — | [lattices-and-invariants](notes/lattices-and-invariants.md) |
| S18 | Non-negativity and integrality of the number of k-arcs | an inequality failing for one n | counts of ≤ 9-point configurations; later computed, see rows E1 and E2 | PM3 | — | [lattices-and-invariants](notes/lattices-and-invariants.md) |
| S19 | Tutte polynomial, characteristic polynomial, Chow ring, Kazhdan–Lusztig polynomial of the matroid | feasibility | determined by the line sizes | polynomial in n | — | [lattices-and-invariants](notes/lattices-and-invariants.md) |
| S20 | Homomorphism counts, quantum isomorphism | distinguish or exclude | counts of local configurations | PM3 | — | [lattices-and-invariants](notes/lattices-and-invariants.md) |
| S21 | A plane as the link of a vertex in an Ã₂ building | L² invariants, property (T), zeta | every plane is a link; conditions fall on lattices, not on n | hypothesis not forced | < 1 % | [lattices-and-invariants](notes/lattices-and-invariants.md) |
| S22 | Universal (non-commutative) group of the incidence structure | non-abelian invariants | any two points are collinear, so it is abelian: Smith form | PM1 | — | [lattices-and-invariants](notes/lattices-and-invariants.md) |
| S23 | Group of projectivities (contains A_{n+1} if non-Desarguesian) | restrictions | says only "as free as possible" | free | — | [lattices-and-invariants](notes/lattices-and-invariants.md) |
| S24 | Entropy, non-Shannon inequalities, representation of U_{2,n+1} | exclude the parameters | the cone does not see integrality | PM1 | — | [lattices-and-invariants](notes/lattices-and-invariants.md) |
| S25 | Congruences for the number of labelled planes | show the number is 0 | a congruence cannot show 0 | wrong type | — | [lattices-and-invariants](notes/lattices-and-invariants.md) |
| S26 | Mass formula, mean over the genus | expected number of representations | an average says nothing about one class | PM3 | — | [lattices-and-invariants](notes/lattices-and-invariants.md) |
| S27 | Any argument that does not use that the entries commute | (test) | entangled quantum Latin squares of order 6 exist | PM7 | — | [lattices-and-invariants](notes/lattices-and-invariants.md) |
| S28 | Pseudo-planes with entries in Z[ω] | (test) | not decided whether they exist for n = 6, 10 | not decided | 0 % for non-existence | [lattices-and-invariants](notes/lattices-and-invariants.md) |
| S29 | Harmonic weight enumerators (Bachoc), three-point structure | non-linear forcing | not tried; without symmetry the unknowns multiply | size | < 1 % | [lattices-and-invariants](notes/lattices-and-invariants.md) |
| S30 | A law that uses "n is not a prime power" directly (n ≡ 2 mod 4 ⇒ n = 2, and similar) | an all-n theorem | cannot come from the row lattice, because Type II solutions exist for n = 10 | PM5 | — | [lattices-and-invariants](notes/lattices-and-invariants.md) |

### Other entrances

| id | method | aim | why it stopped | stopped by | odds | note |
|---|---|---|---|---|---|---|
| X12 | Quantum planes and synchronous games of order 6; a quantum Bruck–Ryser theorem | non-existence for operators | for one definition quantum = classical, for the entangled one order 6 exists; Bruck–Ryser does not transfer | PM7 | about 2 % | this row only |

## Directions that went furthest

### Relations on many classes of nets of order 4p (Moorhouse's rank conjecture)

*Tried.* By Theorem A of this repository, Moorhouse's revised rank conjecture at order 4p implies non-existence, and by Theorem C it suffices that every triple of points on a line is *special* (its 3-subnet carries a non-constant F_p-relation). The aim was an upper bound on the space of relations that essentially involve k ≥ 4 classes, to collide with the forced rank.
*How far.* Lemma F (fibration: a k-net of order pm mapping onto a k-net of order p has the same relation space; re-checked, 97 %), and a transport principle: for k ≤ m + 1 every statement about relation spaces of k-nets of order 4p contains the same statement for prime order p. Order 12 was classified for one 4-class relation with p = 3 (7 value-distribution types). Real nets of order 12 (5 MOLS over Z₃ × Z₂²) have no essentially multi-class relations.
*Stopped.* (i) Transport makes the target false for k = 4, p ≥ 7 as a statement about nets (4-nets of order 7 and 11 with a non-constant relation and no special 3-subnet exist), so anything specific to m = 4 needs k ≥ 6. (ii) For k ≥ 5 the joint distribution of a relation is not determined by exponential sums of weight ≤ 2 (triple correlations of 3-nets). (iii) Every result obtained bounds special triples *from above* (Theorems U, V; 115/286 non-special for n = 12, 2/5 for n = 20); a contradiction needs a lower bound. The estimate for "dim N ≤ 6 for 4-nets of order 4p" fell from 15 % to about 2 %.
*Restart if* a net of order 20 with ≥ 12 classes (or of order 12 with ≥ 8) not built from a group is found, or a principle forces a relation on n/2 classes (statement G\*, below). → [notes/multiclass-relations-z4-and-special-triples.md](notes/multiclass-relations-z4-and-special-triples.md)

### Net tools applied to planes: the hypothesis of Theorem C

*Tried.* Use the rank theory of nets (duality of relation spaces, the group-free Theorem 9 of [the counterexamples repository](https://github.com/yudaikobayashi/moorhouse-rank-conjecture-counterexamples-odd-primes)) inside a plane of order 4p to force every triple to be special.
*How far.* Theorem 9 is the duality W_i(M) = W_i(T)^⊥ and adds nothing in a plane. The *generic profile* d(K) = |K| − 1 is consistent with everything linear; the weakest statement excluding it is G\*: some n/2 classes carry a non-constant relation.
*Stopped.* Proposition 1: for every p ≥ 5 there is a p-local pseudo-plane M′ (rational, p-integral, same Gram identities and class row sums as AG(2, p), duality satisfied) in which most triples are not special. So the hypothesis of Theorem C does not follow from self-orthogonality, dimension counts and p-integrality — even for m = 1. The only axiom M′ lacks is that each class span is closed under the entrywise product. Estimate below 1 %.
*Restart if* a principle produces a lower bound on special triples (G\*). → [notes/nets-tools-applied-to-planes.md](notes/nets-tools-applied-to-planes.md)

### Moorhouse's inequality for 4-nets of prime order, by hand for all primes

*Tried.* Moorhouse (2010) proved d ≤ 3 for 4-nets of prime order with a cyclic 3-subnet; open: no cyclic 3-subnet, p ≥ 13. Nineteen angles were tried, from LP duals and line sums to multipliers and moment polynomials.
*How far.* Lemma D (minimal zero-sum sets with fibres ≤ 2 are "double nets"), Theorem N, Lemma A, Theorem M (type 3 + 1 has d = 2 when −3 generates the squares mod p), later extended to index ≤ 3 (Theorems S, I, J) — re-checked and published. Enumeration: for p = 7, 11, 13 the only zero-sum Sidon p-set in F_p² is the parabola; for p = 7, d = 3 the only equal-difference partner is ±A.
*Stopped.* The symmetric pseudo-solutions PM10 satisfy every exponential-sum identity; a double net N ∪ N′ has the same relations and counts as N; multipliers exist only when three classes are translates; for index ≥ 4 the counting identities look like a Poisson model. Nothing was found that separates d = 2 from d = 3 outside the 3 + 1 case. Closed at an estimated 3 %; it would not reach order 20 anyway (k ≥ 5 is needed there).
*Restart if* a tool for double nets other than type 3 + 1, a lower bound for the p-rank of the centroid 2-(p, 3, 2) design, or a rational expression of the centre γ(u) for large e appears. → [notes/prime-order-4-nets.md](notes/prime-order-4-nets.md)

### The integral lattice class

*Tried.* Treat existence as a class problem: integral solutions of A Aᵀ = nI + J ⇔ unimodular overlattices of L_n isomorphic to Z^N; a plane ⇔ a q_w-isotropic Lagrangian with 2N norm-1 vectors. Distinguish classes in the genus by theta series, shadows, Siegel mass, Kneser neighbours, Hecke operators.
*How far.* Clean formulation (normal ⇔ w characteristic; for p ∥ n a Lagrangian exists ⇔ Bruck–Ryser; for n = 6 the genus is empty). For n = 10 the genus has about 10^1502 overlattices; Z^111 occurs (Hall–Ryser) but not with w characteristic.
*Stopped.* The viewpoint is in the literature (Ryser, Hall–Ryser, Johnsen 1966, Goldhaber 1960). Degree-1 theta series are linear functionals of the type distribution, the same as MacWilliams; averages (Siegel–Weil) say nothing (mean 10^−508 for n = 10 but already 10^−7.3 for n = 7, where planes exist); Kneser neighbours are a search; degree ≥ 2 has no handle in rank 111. The analysis produced PM5.
*Restart if* a way to count Type II solutions of order 10 against the 2^{−54} share of q_w-isotropic Lagrangians is wanted (an estimate, not a proof). → [notes/lattices-and-invariants.md](notes/lattices-and-invariants.md) §1–§3

### An invariant designed to defeat all pseudo-models

*Tried.* Write down what an invariant must have to be violated by every pseudo-model, then search for one (30 candidates, S1–S30).
*How far.* Two candidates were computed. β (odd n): sign det A = (−1)^{rank₂((A + I) on even-weight vectors)} for every ordering — true in all tested planes, and proved, but it is a local 2-adic theorem, so automatic. ε_{p,p′} (two primes exactly dividing n): the relative orientation of the codes C_p and C_p′ — meets the specification formally.
*Stopped.* ε takes both values on symmetric 2-(23, 11, 5) designs, so positivity does not fix it, and without a second evaluation it constrains nothing. The candidates fall into "functors of A" (PM1, PM2), "uses orientations only" (automatic or free) and "restatement". To beat all pseudo-models one has to use the 0/1 property of columns as a count, globally — and the only tool of that shape is the weight distribution.
*Restart if* a relation between ε and the parity of Francetić–Herke–Wanless (orientation on lines) is found for n ≡ 2 (mod 4) (< 0.5 %). → [notes/lattices-and-invariants.md](notes/lattices-and-invariants.md) §4–§7

## Where the records disagree

The later record is used.

* "dim N ≤ 6 for every 4-net of order 4p" was first estimated at 15 %, later lowered to about 2 % for all p.
* The Z/4 rank of 3-nets was first written d_R = 2 + a/2; the re-check corrected it to 2 + (a + a₄)/2 (the first form holds only without a Z/4 quotient). The re-check also corrected a causal wording.
* In the 4-net work, a statement about a "symmetric part" of the tensor Σ a₁⊗a₂⊗a₃ was corrected later in the same log: the tensor is alternating.
* For n = 20, C/C^⊥ in one brief was stated to be 2-dimensional; the computation gives 1.
* An earlier log stated that violations of the rank conditions "do not propagate upward" in nets of order 4p; this was later found to be overstated.

## Literature

Only what the records mark as read in the primary text is listed as read.

**Read (full text or the parts stated).** Johnsen, Pacific J. Math. 17 (1966), pp. 97–98. Goldhaber, Canad. J. Math. 12 (1960), p. 126. Francetić, Herke, Wanless, arXiv:1703.04764. Kaplan, Kimport, Lawrence, Peilen, Weinreich, arXiv:1612.05246 (Glynn's algorithm). Moorhouse 1991, 1993, 2010 (2010: Theorems 1.6, 3.9). K. Thas, arXiv:2206.06815, §8. Ball, Simoens, arXiv:2603.02334 (introduction).

**Not read (abstract only, through a secondary source, or from memory).** Ryser 1952 and Hall–Ryser 1954 (through Johnsen; the originals were not obtained, so nothing here depends on their exact statements). Lander 1983. Verheiden 1978 (abstract). Glynn 1988 (through Kaplan et al.). Gill–Wanless 2022 and Dukes–Howard 2014 (abstracts). Rather et al. 2022 (through Ball–Simoens).

## Files

* `notes/`: the notes linked above.
* `code/`: small check programs and recorded outputs; see [code/README.md](code/README.md).
* The same kind of record in other repositories: [orders 12 and 10, counts of configurations, even order](https://github.com/yudaikobayashi/projective-plane-order-12-additive-loop-not-group/tree/main/approaches-that-did-not-work); [order 20, GH(20; EA(4))](https://github.com/yudaikobayashi/projective-plane-order-20-solvable-collineation-group/tree/main/approaches-that-did-not-work); [order 18](https://github.com/yudaikobayashi/projective-plane-order-18-collineation-constraints/tree/master/approaches-that-did-not-work); order 11: [§7 here](https://github.com/yudaikobayashi/projective-plane-order-11-collineations#7-approaches-that-did-not-work) and [§8 here](https://github.com/yudaikobayashi/projective-plane-order-11-group-triangle-net#8-approaches-that-did-not-work).
* Licence: text CC BY 4.0, code MIT (`code/LICENSE`).
