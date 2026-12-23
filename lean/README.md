# Lean formalisation of Lemma 11.0 and Proposition 11.1

Lean 4 / Mathlib proofs of the two results of [`notes/homologies.md`](../notes/homologies.md).
No `sorry`, no new axioms (`#print axioms` shows only `propext`, `Classical.choice`, `Quot.sound`).

## What is proved

- `MoorhouseRank.ThreeNet.finrank_relations_le_three` (Lemma 11.0): the `F_p`-relation space of a
  3-net of order `n` has dimension at most 3 if `p² ∤ n` (so in particular if `p ∥ n`).
  The proof does not use a loop: it counts fibres directly on the net (header of
  `MoorhouseRank/Lemma110.lean`). The identity `dim R = 2 + dim Hom(L, F_p)` itself is not formalised.
- `MoorhouseRank.prop_11_1` (Proposition 11.1): in a projective plane of order `n > 2` with
  `p ∣ n`, `p² ∤ n`, a group `H` of homologies with centre `C` and axis `a`, `|H| = n − 1`, and every
  homomorphism `H → (ZMod p)ˣ` trivial, every `F_p`-relation of the 3-net of `Π ∖ a` with three
  distinct parallel classes `y 0, y 1, y 2 ∈ a` is constant on each class. The facts about orbits
  (a homology ≠ 1 fixes no other line through `y`; `H` is regular on the `n − 1` lines) are proved,
  not assumed. The hypothesis `n > 2` is needed: for `n = 2` the statement is false.

## Definitions to trust

- `ProjectivePlane` (`MoorhouseRank/Plane.lean`, copied from plane18-lean).
- `IsHomologyGroup` (`MoorhouseRank/Homology.lean`): `H` acts on points and lines, preserving
  incidence, faithfully on points; `C ∉ a`; every element fixes every point of `a` and every line
  through `C`.
- `ThreeNet` and `ThreeNet.relations` (`MoorhouseRank/Net.lean`).
- The statement of `prop_11_1` spells out the net of `Π ∖ a` directly (lines `ℓ ≠ a` through
  `y i`; a relation sums to 0 over the three lines through every point off `a`).

## Build

```
lake exe cache get
lake build
lake env lean AxiomCheck.lean
```

Toolchain `leanprover/lean4:v4.37.0-rc1`, Mathlib `v4.37.0-rc1`.
