# Lean formalisation of Theorems A and C for every order 4p

**For every odd prime p: if the inequalities of Hypothesis M(4p, p) hold for one projective plane of order 4p with one
line removed, we get a contradiction.** The same holds with only the case |K| = n − 1 of the
hypothesis. In Lean 4 / Mathlib (`MC/Order4pFinal.lean`, namespace `MC.ProjectivePlane`):

```lean
theorem theoremA_4p_final {p : ℕ} [Fact p.Prime] {pl : ProjectivePlane P L (4 * p)} {a : L}
    (hp : p ≠ 2) (hM : pl.HypM a (ZMod p)) : False
theorem theoremC_4p_final {p : ℕ} [Fact p.Prime] {pl : ProjectivePlane P L (4 * p)} {a : L}
    (hp : p ≠ 2) (hM : pl.HypMn1 a (ZMod p)) : False
```

These are Theorem A and Theorem C of this repository, with Lemma X
([`notes/lemma_x.md`](../notes/lemma_x.md)) and Theorem U ([`notes/theorem_u.md`](../notes/theorem_u.md),
[`notes/theorem_u_4p.md`](../notes/theorem_u_4p.md)) for 4-nets inside a projective plane of order 4p.
There is no hypothesis other than `HypM` (or `HypMn1`).
No `sorry`, no `native_decide`, no new axioms (`#print axioms` shows only `propext`,
`Classical.choice`, `Quot.sound`). Not peer reviewed.

**What this is not.** The theorems are conditional. They say that no projective plane of order 4p
(p an odd prime), with a line `a`, satisfies the hypothesis `HypM` (or the weaker `HypMn1`) below. `HypM`
follows from Moorhouse's revised conjecture (nets completable to affine planes,
[web page of December 2009](https://ericmoorhouse.org/pub/howard_myrvold.html)). As far as we know the
revised conjecture is open, and it is not an axiom here. (The original conjecture of 1991, for
arbitrary nets, is false for n = 10, p = 2; see the main [README](../README.md).) The non-existence of a projective plane of
order 12, 20, 28, 44, … is **not** proved.

## What is proved

For `pl : ProjectivePlane P L n` and a line `a : L`:

| | n = 12, p = 3 | n = 20, p = 5 | n = 28, p = 7 |
|---|---|---|---|
| Theorem A: `(hM : pl.HypM a (ZMod p)) : False` | `theoremA_12_final` | `theoremA_20_final` | `theoremA_28_final` |
| Theorem C: `(hM : pl.HypMn1 a (ZMod p)) : False` | `theoremC_12_final` | `theoremC_20_final` | `theoremC_28_final` |
| Lemma X (Theorem 3.7): `pl.LemmaXHyp a (ZMod p)` | `lemmaX_12` | `lemmaX_20` | `lemmaX_28` |
| Theorem U (Theorem 6.5): `pl.TheoremUHyp a (ZMod p)` | `theoremU_12` | `theoremU_20` | `theoremU_28` |

| | n = 44, p = 11 | n = 52, p = 13 |
|---|---|---|
| Theorem A | `theoremA_44_final` | `theoremA_52_final` |
| Theorem C | `theoremC_44_final` | `theoremC_52_final` |
| Lemma X | `lemmaX_44` | `lemmaX_52` |
| Theorem U | `theoremU_44` | `theoremU_52` |

| | every odd prime p | every prime p ≥ 17 |
|---|---|---|
| Theorem A | `theoremA_4p_final` | |
| Theorem C | `theoremC_4p_final` | |
| Lemma X | | `lemmaX_4p_f` |
| Theorem U | | `theoremU_4p_f` |

(all in the namespace `MC.ProjectivePlane`). The only hypothesis is `HypM` (or `HypMn1`); Lemma X and Theorem U have none. Theorem U says that in every projective plane of the
given order, a 4-subnet of `Π ∖ a` whose four 3-subnets are special over F_p is of coherent type.
Lemma X is the same statement for 4-subnets with dim N = 6.

**Theorem V for p ≥ 7** (Theorem 12.7 of [`notes/theorem_v.md`](../notes/theorem_v.md)), for 4-nets inside a
projective plane of order 4p (`MC/V7.lean`):

```lean
theorem theoremV_4p_ge7 (hp : 7 ≤ p) {pl : ProjectivePlane P L (4 * p)} {a : L} {κ : Fin 4 → P}
    (hκ : Function.Injective κ) (ha : ∀ q, pl.inc (κ q) a) {t : Fin 4 → L → ZMod p} {i j k l : Fin 4}
    (D : Dist i j k l)
    (ht : ∀ q, q ≠ l → t q ∈ pl.rel a (ZMod p) (sub3 κ q) ∧ t q ∉ pl.CC a (ZMod p)) :
    ∃ s u : ZMod p, s ≠ 0 ∧ u ≠ 0 ∧ pl.AllConstp a κ (w3 t i j k s u)
```

`κ` are four points of `a` (the four classes), `Dist i j k l` says that i, j, k, l are distinct, and
`sub3 κ q` is the 3-subnet without the class `κ q`. If the three 3-subnets containing the class `κ l` have
non-constant relations t_i, t_j, t_k, then some t_i + s t_j + u t_k with s, u ≠ 0 is constant on every
class. Nothing is assumed about the 3-subnet without `κ l`. The cases p = 3 and p = 5 of Theorem V, nets
that do not lie in a plane, and the counts that follow from Theorem V are not formalised.

- `MC.ProjectivePlane.theoremA`, `MC.ProjectivePlane.theoremC` (`MC/Rank.lean`): the chain of
  [`notes/assembly.md`](../notes/assembly.md) for a general order n = pm, with `LemmaXHyp` /
  `TheoremUHyp` as hypotheses. These two hypotheses are proved for every n = 4p, p an odd prime.

## The proof for p ≥ 17

A word w(s, u) = t_i + s t_j + u t_k of a coordinate plane has four components, one on each class. As
for p ≥ 11 below, their multiplicity functions are constant mod p, so they are μ + pG_q with
G_q : F_p → ℕ, ΣG_q = ν := 4 − μ, and μ is common to the four classes (`word_type`). The cases are:

- **ν = 1** (shape IV, all components 3 + pδ): excluded by the count of
  [`notes/theorem_u_4p.md`](../notes/theorem_u_4p.md), §8.4 (5)(6) (`shapeIV_false`, `MC/ShapeIV.lean`).
- **ν = 2**: excluded for every p > 10 by one explicit second-moment inequality (`tabKill2`,
  `MC/TabGen.lean`). This replaces the counts for the shapes X and Π in §8.4.
- **ν = 3**: excluded by §8.4 (2) (`no_nu3`). With k the number of directions s, integrality gives
  kν ≡ 4 (mod p), and Parseval with N ≤ 4 gives kν(p − ν) ≤ 16(p − 1) (`pars`). For p ≥ 17 this forces
  kν = 4, which is impossible.
- **ν = 4** (the structure (*) of Proposition 3.2, if the components are not constant): excluded by a
  new argument, "two values and a square" (`star_false`, `MC/Range.lean`), written out in
  [`notes/order_4p.md`](../notes/order_4p.md), §5.5. The components are lifted to integers so that their
  sum takes at most two values v, v + p on the points. This forces p² − Q to be a perfect square, where Q
  is a sum of six squared distances. For 17 ≤ p ≤ 131 a table checked in the kernel gives a scaling for
  which it is not a square (`MC/RangeTab.lean`, `MC/RangeDec.lean`); for p ≥ 137 a pigeonhole argument
  gives a scaling for which the sum takes only one value (`MC/RangeLarge.lean`).

So all components are concentrated at one point, i.e. the word is constant, and constant words in two
coordinate planes give the coherent type.

An earlier version of this folder had only `theoremA_4p` and `theoremC_4p` (`MC/Order4p.lean`), which for
p ≥ 17 assume two finite statements, `TabKill p 3` and `TabConc p`. The final theorems do not need them.
We have not proved these two statements as such. `theoremA_4p` and `theoremC_4p` are still used, for
p ≤ 13, where the assumptions are empty.

## The computer steps

The SAT and LP steps of the notes are checked inside the Lean kernel, from certificates or by a
finite check. The certificate checkers are written in Lean and their soundness is proved. CaDiCaL
and drat-trim were used only to produce the certificates; no external tool is trusted.

**n = 12**

- Proposition 3.6 (SAT): `MC.prop36 : MC.Prop36`, a closed finite statement
  (`MC/Prop36Def.lean`). An LRAT-style certificate (`MC/Cert36.lean`: 328 clauses of the CNF, 148
  lemmas) is checked by a small RUP checker written in Lean (`MC/Sat.lean`), run with
  `decide +kernel`. The soundness of the checker (`MC.Sat.check_sound`) and the fact that every
  clause used follows from the hypotheses of `Prop36` (`MC/Prop36.lean`) are proved in Lean.
- Proposition 3.3 for (p, m) = (3, 4) (LP): `MC.LP.lp_main`. For p = 3 the LP reduces to the
  non-negativity of a function determined by the marginals; `lp_table` checks all 15⁴ quadruples
  with `decide +kernel`.
- Proposition 6.2 (support patterns) and §6.5 for p = 3 are proved without computation.

**n = 20**

- Proposition 3.5 (SAT): `MC.Star5.prop35`, about the finite statement `MC.Star5.Star`
  (`MC/Star5Def.lean`). 16 certificates (`MC/Star5CertA.lean`, `MC/Star5CertB.lean`).
- Proposition 6.2 for p = 5 (support patterns): `MC.Pat5.pattern`. One certificate
  (`MC/Pat5Cert.lean`: 1330 clauses, 1919 lemmas).
- Both use a faster RUP checker, `MC/Rup.lean` (clauses as bit masks), run with `decide +kernel`;
  its soundness is `MC.Rup.check_sound`.
- Proposition 3.3 for (p, m) = (5, 4): `MC.LP5.lp_main`; the finite check `lp_table` is run in the
  kernel. No linear program is solved.

**n = 28**

- No SAT solver, no linear program and no certificate from an external tool. `MC.Tab7.tab7`
  (`MC/Tab7.lean`) replaces Proposition 3.3 for (7, 4) and the computations of §6.5: four
  multiplicity functions that are constant mod 7 and satisfy the convolution identities, homometry
  and the second-moment inequalities are all concentrated at one point, or all of the form 3 + 7δ.
  The kernel checks two tables (`shift_table`, `main_table`): 29 homometry classes up to
  translation, 3563 cases, 157 of which satisfy the convolution identities; 10 moment inequalities
  exclude all but the two shapes.
- Two small finite facts about F_7 (`coset7b`, `no_flat7` in `MC/TheoremU28.lean`), also with
  `decide +kernel`.

**n = 44 and n = 52**

- `MC.Tab11.tabHyp : TabHyp 11` and `MC.Tab13.tabHyp : TabHyp 13`, the analogues of `tab7`, by two
  tables each with `decide +kernel`. For p = 11: 79 homometry classes up to translation, 8294 cases,
  304 of which satisfy the convolution identities. For p = 13: 112 classes, 18031 cases, 487 of
  which satisfy the identities. In both cases 10 moment inequalities exclude all but the two shapes
  (one point, or 3 + pδ). That the tables imply `TabHyp p` is proved for general p
  (`MC.TabP.tabHyp_of`). No external solver.

**n = 4p, p ≥ 17**

- `tabOK p` for the 26 primes 17 ≤ p ≤ 131 (`MC/RangeDec.lean`), with `decide +kernel`: for all a, b a
  scaling r of {0, 1, a, b} as in ν = 4 above exists. That this implies the condition `FP` is proved for
  general p (`MC.RangeTab.FP_of_tab`). An independent Python check of the same statement is
  [`range4p.py`](../code/independent/range4p.py).
- Nothing else for p ≥ 17 is computed: no linear program, no SAT, no floating point.

## Differences from the proofs in the notes

Theorem U, Lemma X and Theorems A and C are as in the notes, but the proofs take a different, mostly shorter, route. The
file headers describe each step.

For p = 3 the proofs avoid exponential sums: Lemma 2.1 is a point count, rule (R) comes from the
multiplicativity of a norm form, and the type II case has essentially one parameter case instead
of 16.

For p = 5:

- Types I, II and the independent type are not distinguished. The rules (F1), (F2), (R) hold for
  all words Σ δ_j t_j whether or not the four relations t_j are dependent, so Proposition 6.2 covers
  all types at once. Theorem U is proved directly, and Lemma X is a special case of it.
- Instead of exponential sums there is a multiplicative map from Z[C_5] to Z[τ], τ² = 1 − τ
  (`MC/Ring5.lean`), given by the autocorrelation. It yields rule (R) and the homometry of
  Lemma 5.1.
- Proposition 3.3 follows from second-moment inequalities, one violated inequality for each
  excluded quadruple, instead of an LP.
- Proposition 3.5 is normalised to κ_1 = λ_1 = 1, which leaves 16 cases instead of 256.

For p = 7 the proof does not follow §6.3–§6.5 of the notes. It uses no support patterns
(Proposition 6.2), no LP, no Galois argument (Lemma 6.4) and no Cauchy–Davenport, and, as for
p = 5, it does not distinguish the types.

- It works in one coordinate plane δ_l = 0 at a time, with the words
  w(s, u) = t_i + s t_j + u t_k. The set A of the coefficients s for which t_i + s t_j is not
  balanced on the class k is a coset of a proper subgroup of F_7^* (by (R) and (F2)), so |A| ≤ 3.
- For the multiplicities h_s of these words on that class (s ∈ A), integrality of the pair counts
  gives the congruence Σ_{s∈A} h_s(x + sy) ≡ (|A| − 1)m (mod 7), with m = 4. So h_s is constant
  mod 7 for |A| ≤ 2 and affine mod 7 for |A| = 3. In the last case a comparison of the words
  w(s, u) and w(s', (s'/s)u) shows that h_s is flat, and no non-constant affine h is flat.
- Then `tab7`, i.e. second-moment inequalities, leaves two shapes, and the same congruence forces
  |A| = 1 and a constant word. Constant words in two coordinate planes give the coherent type.
- Z[C_7] is not mapped to a real subfield as for p = 5. Lemma 3.1 (rule (R)) and Lemma 5.1
  (homometry) use the exponential sums Σ a_u ζ_p^u and the irreducibility of the cyclotomic
  polynomial. This part (`MC/CycP.lean`, `MC/NetP.lean`) is proved for a general prime p.

For p ≥ 11 the proof continues the route for p = 7:

- That the h_s (s ∈ A) are constant mod p is proved for every p by `MC.DegP.fam_const`, which replaces
  Lemma 8.1 and Proposition 8.2. The degree of h_s mod p is defined by differences, and no
  valuations are used: homometry gives a common degree J and |A| ≤ 2J, and the top-degree identities
  contradict a discrete Fourier transform on the ratios of A.
- For p = 11 and 13 the words are then classified by `TabHyp p`, a table. For p ≥ 17 they are classified
  as described [above](#the-proof-for-p--17).
- The remaining shape is |A| = 4 with all components 3 + pδ (shape IV). For p ≡ 3 (mod 4) there are not enough
  4-th roots of unity. For p ≡ 1 (mod 4), p ≥ 13, it is excluded by the count of §8.4 (5)(6), as in the
  notes (`MC.ProjectivePlane.shapeIV_false`).

So the following steps of the notes are hand proofs or separate computations that Lean does not check,
and Theorems A and C no longer need them: Lemma B (5.2), Theorem G' (5.3) and the scans of Theorem 5.4;
the valuation arguments of Lemma 8.1 and Proposition 8.2; the counts for the shapes X and Π and the
case k_l = 1 (§8.1) of Theorem 8.4.

**Not formalised:** everything for Theorems B and D (general m), the statements about arbitrary nets
(here every 4-net lies in a projective plane), Theorem V for p = 3 and p = 5, and the unconditional counts
([`notes/counts.md`](../notes/counts.md)).

## Definitions to trust

- `ProjectivePlane P L n` (`MC/Plane.lean`): finite types of points and lines, unique line through
  two points, unique point on two lines, `n + 1` points on a line and lines through a point,
  `n² + n + 1` points and lines.
- `InK a K ℓ` (`MC/Affine.lean`): `ℓ ≠ a` and `ℓ` passes through a point of `K`. Here `a` is the
  line removed, a parallel class of `Π ∖ a` is a point of `a`, and `K` is a set of points of `a`.
- `incMap`, `netRank` (`MC/Rank.lean`): `netRank a F K` is the rank over `F` of the map sending a
  function on lines to the function on the points off `a` that sums it over the lines of the net
  `K` through the point, i.e. the rank of the point–line incidence matrix of the net.
- `HypM a F` (`MC/Rank.lean`): for every set `K` of points of `a` with `2 ≤ |K| ≤ n` and every
  `i ∈ K`, `netRank K − netRank (K ∖ i) ≥ n − |K| + 1`. This is Hypothesis M(n, p) of the main
  [README](../README.md) for the affine plane `Π ∖ a`.
- `HypMn1 a F` (`MC/Rank.lean`): for every `K` with `|K| = n − 1` and every `i ∈ K`,
  `netRank K − netRank (K ∖ i) ≥ 2`.
- For the intermediate statements: `rel`, `CC` (`MC/Affine.lean`), `CoherentType`, `LemmaXHyp`,
  `TheoremUHyp` (`MC/Assembly.lean`).

The hypotheses are not contradictory in themselves: `check/vacuity.py` evaluates the same
definitions on PG(2, 3), PG(2, 5), PG(2, 7), where they all hold (`check/vacuity.log`).

## Files

- `MC/Plane.lean`, `Affine.lean`, `Code.lean`, `Rank.lean`, `Theorems.lean`, `Assembly.lean`,
  `Main.lean`: planes, relations, duality, the chain, `theoremA` and `theoremC` for general n.
- `MC/Sat.lean`, `Prop36Def.lean`, `Cert36.lean`, `Prop36.lean`: Proposition 3.6.
- `MC/LP.lean`, `Z3Attr.lean`: Proposition 3.3 for (3, 4).
- `MC/Count.lean`: point counts in the nets of `Π ∖ a`, used for all orders.
- `MC/Net4.lean`, `Struct.lean`, `TypeII.lean`, `LemmaX.lean`: Lemma X for n = 12.
- `MC/TheoremU.lean`: Theorem U for n = 12 and the two final theorems for n = 12.
- `MC/Z5Attr.lean`, `Z5.lean`, `Ring5.lean`, `LP5.lean`: arithmetic of F_5, the map to Z[τ],
  Proposition 3.3 for (5, 4).
- `MC/Rup.lean`: the RUP checker for n = 20.
- `MC/Pat5Def.lean`, `Pat5Lam.lean`, `Pat5Cert.lean`, `Pat5.lean`: Proposition 6.2 for p = 5.
- `MC/Star5Def.lean`, `Star5CertA.lean`, `Star5CertB.lean`, `Star5.lean`: Proposition 3.5.
- `MC/Net20.lean`, `Struct20.lean`: counting in the nets for n = 20, and the step from a labelled
  4-net to Proposition 3.5.
- `MC/TheoremU20.lean`: Theorem U, Lemma X and the two final theorems for n = 20.
- `MC/CycP.lean`: Z[C_p] and F_p[C_p] for a general prime p: exponential sums, homometry
  (Lemma 5.1), units of F_p[C_p].
- `MC/NetP.lean`: counting in the nets for general p and n: Lemma 2.1, (F2), Lemma 3.1, the
  second-moment inequality.
- `MC/Tab7.lean`: words with multiplicities constant mod 7.
- `MC/TheoremU28.lean`: Theorem U, Lemma X and the two final theorems for n = 28.
- `MC/DegP.lean`: degrees mod p by differences; a family h_s as above is constant mod p.
- `MC/TabP.lean`: the word table `TabHyp p`, and its proof from two Boolean tables.
- `MC/TheoremU4p.lean`: the route of `TheoremU28.lean` for general p, assuming `TabHyp p`; complete for
  p ≡ 3 (mod 4).
- `MC/ShapeIV.lean`: shape IV excluded for p ≥ 13; Theorem U, Lemma X, Theorems A and C for every
  p > 10, assuming `TabHyp p`.
- `MC/Tab11.lean`, `Tab13.lean`: `TabHyp 11`, `TabHyp 13`.
- `MC/Order44.lean`, `Order52.lean`: the final theorems for n = 44 and n = 52.
- `MC/TabGen.lean`: `TabKill`, `TabConc`, the reduction of `TabHyp p` to them, and `TabKill p 2` for every
  p > 10.
- `MC/Order4p.lean`: `theoremA_4p`, `theoremC_4p` (superseded; used for p ≤ 13).
- `MC/HomG.lean`: the G_q have the same autocorrelation.
- `MC/Range.lean`: the structure (*) excluded for m = 4, given a suitable scaling (`FP`).
- `MC/RangeTab.lean`, `RangeDec.lean`: such a scaling exists for 17 ≤ p ≤ 131 (tables).
- `MC/RangeLarge.lean`: such a scaling exists for p ≥ 137 (pigeonhole).
- `MC/Order4pFinal.lean`: the case ν = 3, Theorem U and Lemma X for p ≥ 17, and the final theorems
  `theoremA_4p_final`, `theoremC_4p_final`.
- `MC/V7.lean`: Theorem V for p ≥ 7.
- `cert/`: how the certificate for n = 12 was made (`gen36.py` writes the CNF and converts the
  LRAT proof to `MC/Cert36.lean`; `p36.cnf`, `p36.drat`, `p36.lrat`), and controls. Not needed for
  the build.
- `cert20/`: how the certificates for n = 20 were made. `pat.py`, `pat_unsat.py`, `genpat.py` for
  Proposition 6.2; `s35.py`, `gens35.py` for Proposition 3.5; the CNF, DRAT and LRAT files; and
  `lp_moment.py`, a Python version of the moment check of Proposition 3.3. Not needed for the build.
- `cert28/gen7.py`: generates the tables `groups` and `certs` of `MC/Tab7.lean`. Not needed for the
  build.
- `cert4p/`: `genp.py p` generates the tables of `MC/Tab11.lean` and `MC/Tab13.lean` (about 10 minutes
  for p = 13); `scan.py p` is a numerical search (needs NumPy) in which `TabKill p 2`,
  `TabKill p 3` and `TabConc p` had no exception for p ≤ 23. It is not used by the final theorems. Not
  needed for the build.
- `check/`: independent Python checks of the statements formalised for n = 12, and of the
  hypotheses on small planes (`vacuity.py`). Not needed for the build.

## Build

```
lake exe cache get
lake build
lake env lean AxiomCheck.lean
```

The certificate files `Star5CertA.lean`, `Star5CertB.lean`, `Pat5.lean` and the table in `LP5.lean`
take from under one to about three minutes each, `Tab11.lean` about 80 seconds and `Tab13.lean` about
200 seconds, `RangeDec.lean` about four minutes.

Toolchain `leanprover/lean4:v4.37.0-rc1`, Mathlib `v4.37.0-rc1`.
