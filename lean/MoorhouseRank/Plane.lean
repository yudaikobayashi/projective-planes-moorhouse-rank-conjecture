import Mathlib

/-!
# Finite projective planes

The structure `ProjectivePlane` is copied verbatim from `plane18-lean`, file
`Plane18/Plane.lean` (same author, MIT licence), only moved to the namespace `MoorhouseRank`.

A finite projective plane of order `n`: points `P`, lines `L`, an incidence relation, such that two
distinct points lie on exactly one line, two distinct lines meet in exactly one point, every line
has `n + 1` points, every point lies on `n + 1` lines, and there are `n² + n + 1` points and lines.
(The last ones are consequences of the first two and one line with `n + 1` points; they are
included as axioms to keep the definition short.)
-/

open Finset
open scoped Classical

namespace MoorhouseRank

structure ProjectivePlane (P L : Type*) [Fintype P] [Fintype L] (n : ℕ) where
  inc : P → L → Prop
  line_through : ∀ x y : P, x ≠ y → ∃! ℓ : L, inc x ℓ ∧ inc y ℓ
  point_on : ∀ ℓ m : L, ℓ ≠ m → ∃! x : P, inc x ℓ ∧ inc x m
  card_on_line : ∀ ℓ : L, (univ.filter fun x => inc x ℓ).card = n + 1
  card_through : ∀ x : P, (univ.filter fun ℓ => inc x ℓ).card = n + 1
  card_points : Fintype.card P = n ^ 2 + n + 1
  card_lines : Fintype.card L = n ^ 2 + n + 1

namespace ProjectivePlane

variable {P L : Type*} [Fintype P] [Fintype L] {n : ℕ} (pl : ProjectivePlane P L n)

lemma line_eq {x y : P} (hxy : x ≠ y) {ℓ m : L} (hxℓ : pl.inc x ℓ) (hyℓ : pl.inc y ℓ)
    (hxm : pl.inc x m) (hym : pl.inc y m) : ℓ = m :=
  (pl.line_through x y hxy).unique ⟨hxℓ, hyℓ⟩ ⟨hxm, hym⟩

lemma point_eq {ℓ m : L} (hℓm : ℓ ≠ m) {x y : P} (hxℓ : pl.inc x ℓ) (hxm : pl.inc x m)
    (hyℓ : pl.inc y ℓ) (hym : pl.inc y m) : x = y :=
  (pl.point_on ℓ m hℓm).unique ⟨hxℓ, hxm⟩ ⟨hyℓ, hym⟩

/-- The line through two distinct points. -/
noncomputable def join (x y : P) (h : x ≠ y) : L := (pl.line_through x y h).exists.choose

lemma inc_join_left {x y : P} (h : x ≠ y) : pl.inc x (pl.join x y h) :=
  (pl.line_through x y h).exists.choose_spec.1

lemma inc_join_right {x y : P} (h : x ≠ y) : pl.inc y (pl.join x y h) :=
  (pl.line_through x y h).exists.choose_spec.2

/-- A line has a point outside any set of fewer than `n + 1` points. -/
lemma exists_on_line_notMem (ℓ : L) (s : Finset P) (hs : s.card < n + 1) :
    ∃ z, pl.inc z ℓ ∧ z ∉ s := by
  obtain ⟨z, hz, hzs⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := s) (t := univ.filter fun x => pl.inc x ℓ) (by rw [pl.card_on_line]; exact hs)
  exact ⟨z, by simpa using hz, hzs⟩

lemma exists_on_line_ne (hn : 2 ≤ n) (ℓ : L) (u v : P) : ∃ z, pl.inc z ℓ ∧ z ≠ u ∧ z ≠ v := by
  obtain ⟨z, hz, hzs⟩ := pl.exists_on_line_notMem ℓ {u, v}
    (lt_of_le_of_lt Finset.card_le_two (by omega))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hzs
  exact ⟨z, hz, hzs⟩

end ProjectivePlane

end MoorhouseRank
