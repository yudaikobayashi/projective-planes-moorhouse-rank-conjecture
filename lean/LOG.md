# Progress log

- 2026-12-23. Project set up (toolchain and Mathlib rev as plane18-lean). During development
  `.lake/packages` is a directory junction to plane18-lean's packages; `.lake/config` was copied
  from there (a stale-looking lake stall came from re-elaborating package configs).
- Route for Lemma 11.0: direct counting on the net (no loop coordinatisation); see header of
  `MoorhouseRank/Lemma110.lean`.
- Prop. 11.1 needs `n > 2`: for `n = 2` (PG(2,2), H = 1) the statement is false.
- Files: Net (definitions), Lemma110, LinAlg (representation step), Plane (copied structure),
  Homology (freeness/transitivity), PlaneNet (the net of Π ∖ a), Prop111 (assembly).
- Build at idle priority is slow (~8 min for one small file); Net.lean builds.
- 2026-12-24. All modules build; `prop_11_1` and `finrank_relations_le_three` fully proved
  (orbit facts derived in `Homology.lean`). Notes updated (one Lean line, confidence line).
  Idle-priority builds on the loaded machine: 5-30 min for a full rebuild.
