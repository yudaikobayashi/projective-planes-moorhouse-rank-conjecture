import Mathlib

/-!
# 3-nets and their `F_p`-relation spaces

A 3-net has points `X` and three families of lines `Y 0`, `Y 1`, `Y 2`. Every point lies on
exactly one line of each family (`cls i x` is the line of family `i` through `x`), and two lines
from different families meet in exactly one point (`x ↦ (cls i x, cls j x)` is a bijection
`X ≃ Y i × Y j` for `i ≠ j`). Its order is the common number of lines in a family.

A relation over `ZMod p` assigns a value to every line so that the three values at every point
add up to `0`.
-/

open Finset

namespace MoorhouseRank

/-- A 3-net with points `X` and line families `Y 0, Y 1, Y 2`. -/
structure ThreeNet (X : Type*) (Y : Fin 3 → Type*) where
  /-- `cls i x` is the line of family `i` through the point `x`. -/
  cls : (i : Fin 3) → X → Y i
  /-- Lines of different families meet in exactly one point. -/
  bij : ∀ i j, i ≠ j → Function.Bijective fun x => (cls i x, cls j x)

namespace ThreeNet

variable {X : Type*} {Y : Fin 3 → Type*} (N : ThreeNet X Y)

/-- The relation space over `ZMod p`: value assignments to the lines whose sum over the three
lines through any point is `0`. -/
def relations (p : ℕ) : Submodule (ZMod p) ((i : Fin 3) → Y i → ZMod p) where
  carrier := {r | ∀ x, ∑ i, r i (N.cls i x) = 0}
  add_mem' := by
    intro r s hr hs x
    have h1 : ∑ i, r i (N.cls i x) = 0 := hr x
    have h2 : ∑ i, s i (N.cls i x) = 0 := hs x
    simp only [Pi.add_apply, Finset.sum_add_distrib, h1, h2, add_zero]
  zero_mem' := by intro x; simp
  smul_mem' := by
    intro c r hr x
    have h1 : ∑ i, r i (N.cls i x) = 0 := hr x
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, h1, mul_zero]

lemma mem_relations {p : ℕ} {r : (i : Fin 3) → Y i → ZMod p} :
    r ∈ N.relations p ↔ ∀ x, ∑ i, r i (N.cls i x) = 0 := Iff.rfl

lemma rel3 {p : ℕ} {r : (i : Fin 3) → Y i → ZMod p} (hr : r ∈ N.relations p) (x : X) :
    r 0 (N.cls 0 x) + r 1 (N.cls 1 x) + r 2 (N.cls 2 x) = 0 := by
  have := hr x
  simpa [Fin.sum_univ_three] using this

/-- The points of a line `ℓ` of family `i` correspond to the lines of family `j ≠ i`. -/
lemma card_on_line [Fintype X] [∀ i, Fintype (Y i)] {i j : Fin 3} (hij : i ≠ j) (ℓ : Y i)
    [DecidableEq (Y i)] (Q : Y j → Prop) [DecidablePred Q] :
    (univ.filter fun x => N.cls i x = ℓ ∧ Q (N.cls j x)).card = (univ.filter Q).card := by
  apply Finset.card_bij (fun x _ => N.cls j x)
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    exact hx.2
  · intro x hx x' hx' h
    simp only [mem_filter, mem_univ, true_and] at hx hx'
    exact (N.bij i j hij).1 (Prod.ext (hx.1.trans hx'.1.symm) h)
  · intro m hm
    simp only [mem_filter, mem_univ, true_and] at hm
    obtain ⟨x, hx⟩ := (N.bij i j hij).2 (ℓ, m)
    simp only [Prod.mk.injEq] at hx
    exact ⟨x, by simp [hx.1, hx.2, hm], hx.2⟩

lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  revert i; decide

/-- A relation vanishing on family `0` and on one line of family `1` is zero. -/
lemma eq_zero_of_vanish {p : ℕ} {u : (i : Fin 3) → Y i → ZMod p} (hu : u ∈ N.relations p)
    (x₀ : X) (h0 : ∀ ℓ, u 0 ℓ = 0) (h1 : u 1 (N.cls 1 x₀) = 0) : u = 0 := by
  have h2 : ∀ k, u 2 k = 0 := by
    intro k
    obtain ⟨x, hx⟩ := (N.bij 1 2 (by decide)).2 (N.cls 1 x₀, k)
    simp only [Prod.mk.injEq] at hx
    have := N.rel3 hu x
    rw [h0, hx.1, hx.2, h1] at this
    simpa using this
  have h1' : ∀ m, u 1 m = 0 := by
    intro m
    obtain ⟨x, hx⟩ := (N.bij 1 2 (by decide)).2 (m, N.cls 2 x₀)
    simp only [Prod.mk.injEq] at hx
    have := N.rel3 hu x
    rw [h0, hx.1, hx.2, h2] at this
    simpa using this
  funext i
  rcases fin3_cases i with rfl | rfl | rfl
  · funext ℓ; exact h0 ℓ
  · funext ℓ; exact h1' ℓ
  · funext ℓ; exact h2 ℓ

end ThreeNet

end MoorhouseRank
