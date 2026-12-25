# Lean formalisation of Theorems A and C for order 12

Lean 4 / Mathlib proofs of Theorem A and Theorem C of this repository for n = 12, p = 3, including
Lemma X ([`notes/lemma_x.md`](../notes/lemma_x.md)) and Theorem U
([`notes/theorem_u.md`](../notes/theorem_u.md)) for this order.
No `sorry`, no `native_decide`, no new axioms (`#print axioms` shows only `propext`,
`Classical.choice`, `Quot.sound`). Not peer reviewed.

**What this is not.** The theorems are conditional. They say that no projective plane of order 12,
with a line `a`, satisfies the hypothesis `HypM` (or the weaker `HypMn1`) below. Moorhouse's
conjecture itself is open, and it is not an axiom here. The non-existence of a projective plane of
order 12 is **not** proved.

## What is proved

- `MC.ProjectivePlane.theoremA_12_final` (Theorem A, n = 12):
  `(hM : pl.HypM a (ZMod 3)) : False` for `pl : ProjectivePlane P L 12` and `a : L`.
- `MC.ProjectivePlane.theoremC_12_final` (Theorem C, n = 12):
  `(hM : pl.HypMn1 a (ZMod 3)) : False`.
- `MC.ProjectivePlane.lemmaX_12 : pl.LemmaXHyp a (ZMod 3)` (Lemma X, Theorem 3.7 for n = 12) and
  `MC.ProjectivePlane.theoremU_12 : pl.TheoremUHyp a (ZMod 3)` (Theorem U for n = 12): in every
  projective plane of order 12, a 4-subnet of `Π ∖ a` whose four 3-subnets are special over F_3
  is of coherent type.
- `MC.ProjectivePlane.theoremA`, `MC.ProjectivePlane.theoremC` (`MC/Rank.lean`): the chain of
  [`notes/assembly.md`](../notes/assembly.md) for a general order n = pm, with `LemmaXHyp` /
  `TheoremUHyp` as hypotheses. Only for n = 12 are these two hypotheses proved.

The computer steps of the notes are checked inside the Lean kernel; no external tool is trusted.

- Proposition 3.6 (SAT): `MC.prop36 : MC.Prop36`, a closed finite statement
  (`MC/Prop36Def.lean`). An LRAT-style certificate (`MC/Cert36.lean`: 328 clauses of the CNF, 148
  lemmas) is checked by a small RUP checker written in Lean (`MC/Sat.lean`), run with
  `decide +kernel`. The soundness of the checker (`MC.Sat.check_sound`) and the fact that every
  clause used follows from the hypotheses of `Prop36` (`MC/Prop36.lean`) are proved in Lean.
  CaDiCaL and drat-trim were used only to produce the certificate.
- Proposition 3.3 for (p, m) = (3, 4) (LP): `MC.LP.lp_main`. For p = 3 the LP reduces to the
  non-negativity of a function determined by the marginals; `lp_table` checks all 15⁴ quadruples
  with `decide +kernel`.
- Proposition 6.2 (support patterns) and §6.5 for p = 3 are proved without computation.

For p = 3 the proofs avoid exponential sums: Lemma 2.1 is a point count, rule (R) comes from the
multiplicativity of a norm form, and the type II case has essentially one parameter case instead
of 16. The file headers describe each step.

**Not formalised:** p ≥ 5, i.e. Lemma X and Theorem U for n = 20, 28 and the other orders 4p, and
everything for Theorems B and D.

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
- `MC/Count.lean`, `Net4.lean`, `Struct.lean`, `TypeII.lean`, `LemmaX.lean`: Lemma X for n = 12.
- `MC/TheoremU.lean`: Theorem U for n = 12 and the two final theorems.
- `cert/`: how the certificate was made (`gen36.py` writes the CNF and converts the LRAT proof to
  `MC/Cert36.lean`; `p36.cnf`, `p36.drat`, `p36.lrat`), and controls. Not needed for the build.
- `check/`: independent Python checks of the statements that were formalised. Not needed for the
  build.

## Build

```
lake exe cache get
lake build
lake env lean AxiomCheck.lean
```

Toolchain `leanprover/lean4:v4.37.0-rc1`, Mathlib `v4.37.0-rc1`.
