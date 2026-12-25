# Lean formalisation of Theorems A and C for orders 12 and 20

Lean 4 / Mathlib proofs of Theorem A and Theorem C of this repository for n = 12, p = 3 and for
n = 20, p = 5, including Lemma X ([`notes/lemma_x.md`](../notes/lemma_x.md)) and Theorem U
([`notes/theorem_u.md`](../notes/theorem_u.md)) for these orders.
No `sorry`, no `native_decide`, no new axioms (`#print axioms` shows only `propext`,
`Classical.choice`, `Quot.sound`). Not peer reviewed.

**What this is not.** The theorems are conditional. They say that no projective plane of order 12
or 20, with a line `a`, satisfies the hypothesis `HypM` (or the weaker `HypMn1`) below. `HypM`
follows from Moorhouse's revised conjecture (nets completable to affine planes,
[web page of December 2009](https://ericmoorhouse.org/pub/howard_myrvold.html)). As far as we know the
revised conjecture is open, and it is not an axiom here. (The original conjecture of 1991, for
arbitrary nets, is false for n = 10, p = 2; see the main [README](../README.md).) The non-existence of a projective plane of
order 12 or of order 20 is **not** proved.

## What is proved

For `pl : ProjectivePlane P L n` and a line `a : L`:

| | n = 12, p = 3 | n = 20, p = 5 |
|---|---|---|
| Theorem A: `(hM : pl.HypM a (ZMod p)) : False` | `theoremA_12_final` | `theoremA_20_final` |
| Theorem C: `(hM : pl.HypMn1 a (ZMod p)) : False` | `theoremC_12_final` | `theoremC_20_final` |
| Lemma X (Theorem 3.7): `pl.LemmaXHyp a (ZMod p)` | `lemmaX_12` | `lemmaX_20` |
| Theorem U (Theorem 6.5): `pl.TheoremUHyp a (ZMod p)` | `theoremU_12` | `theoremU_20` |

(all in the namespace `MC.ProjectivePlane`). Theorem U says that in every projective plane of the
given order, a 4-subnet of `Π ∖ a` whose four 3-subnets are special over F_p is of coherent type.
Lemma X is the same statement for 4-subnets with dim N = 6.

- `MC.ProjectivePlane.theoremA`, `MC.ProjectivePlane.theoremC` (`MC/Rank.lean`): the chain of
  [`notes/assembly.md`](../notes/assembly.md) for a general order n = pm, with `LemmaXHyp` /
  `TheoremUHyp` as hypotheses. Only for n = 12 and n = 20 are these two hypotheses proved.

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

**Not formalised:** n = 28 (p = 7) and the general order 4p, i.e. Lemma X and Theorem U for p ≥ 7,
and everything for Theorems B and D. For n = 28 the support patterns are not all linear, so the
argument used here for p = 5 does not carry over as it stands.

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
- `MC/Count.lean`: point counts in the nets of `Π ∖ a`, used for both orders.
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
- `cert/`: how the certificate for n = 12 was made (`gen36.py` writes the CNF and converts the
  LRAT proof to `MC/Cert36.lean`; `p36.cnf`, `p36.drat`, `p36.lrat`), and controls. Not needed for
  the build.
- `cert20/`: how the certificates for n = 20 were made. `pat.py`, `pat_unsat.py`, `genpat.py` for
  Proposition 6.2; `s35.py`, `gens35.py` for Proposition 3.5; the CNF, DRAT and LRAT files; and
  `lp_moment.py`, a Python version of the moment check of Proposition 3.3. Not needed for the build.
- `check/`: independent Python checks of the statements formalised for n = 12, and of the
  hypotheses on small planes (`vacuity.py`). Not needed for the build.

## Build

```
lake exe cache get
lake build
lake env lean AxiomCheck.lean
```

The certificate files `Star5CertA.lean`, `Star5CertB.lean`, `Pat5.lean` and the table in `LP5.lean`
take from under one to about three minutes each.

Toolchain `leanprover/lean4:v4.37.0-rc1`, Mathlib `v4.37.0-rc1`.
