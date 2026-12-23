import MoorhouseRank.Net
import MoorhouseRank.Homology

/-!
# The 3-net of `Π ∖ a` with three given parallel classes

Points: the points of `Π` off the line `a`. Family `i`: the lines through `y i` other than `a`,
where `y 0, y 1, y 2` are distinct points of `a`.
-/

open Finset
open scoped Classical

namespace MoorhouseRank

variable {P L : Type*} [Fintype P] [Fintype L] {n : ℕ}

namespace ProjectivePlane

variable (pl : ProjectivePlane P L n) (a : L) (y : Fin 3 → P)

/-- Points of the affine plane `Π ∖ a`. -/
abbrev AffPt := {x : P // ¬ pl.inc x a}

/-- The parallel class of `y i`: lines through `y i` other than `a`. -/
abbrev ParLine (i : Fin 3) := {ℓ : L // pl.inc (y i) ℓ ∧ ℓ ≠ a}

variable {pl a y}
variable (hy : Function.Injective y) (hya : ∀ i, pl.inc (y i) a)

include hya in
lemma affPt_ne (x : pl.AffPt a) (i : Fin 3) : x.1 ≠ y i := fun e => x.2 (e ▸ hya i)

/-- The line of family `i` through `x`. -/
noncomputable def netCls (i : Fin 3) (x : pl.AffPt a) : pl.ParLine a y i :=
  ⟨pl.join x.1 (y i) (affPt_ne hya x i), pl.inc_join_right _, fun e => x.2 (by
    have h := pl.inc_join_left (affPt_ne hya x i)
    rw [e] at h
    exact h)⟩

lemma inc_netCls (i : Fin 3) (x : pl.AffPt a) : pl.inc x.1 (netCls hya i x).1 :=
  pl.inc_join_left (affPt_ne hya x i)

lemma netCls_eq {i : Fin 3} {x : pl.AffPt a} {ℓ : pl.ParLine a y i} (h : pl.inc x.1 ℓ.1) :
    netCls hya i x = ℓ :=
  Subtype.ext (pl.line_eq (affPt_ne hya x i) (pl.inc_join_left (affPt_ne hya x i))
    (pl.inc_join_right (affPt_ne hya x i)) h ℓ.2.1)

include hy hya in
lemma parLine_ne {i j : Fin 3} (hij : i ≠ j) (ℓ : pl.ParLine a y i) (m : pl.ParLine a y j) :
    ℓ.1 ≠ m.1 := by
  intro e
  have hm : pl.inc (y j) ℓ.1 := by rw [e]; exact m.2.1
  exact ℓ.2.2 (pl.line_eq (hy.ne hij) ℓ.2.1 hm (hya i) (hya j))

/-- The 3-net of `Π ∖ a` with parallel classes `y 0, y 1, y 2`. -/
noncomputable def planeNet : ThreeNet (pl.AffPt a) (pl.ParLine a y) where
  cls := netCls hya
  bij i j hij := by
    constructor
    · intro x x' hxx'
      simp only [Prod.mk.injEq] at hxx'
      apply Subtype.ext
      have h1' : pl.inc x'.1 (netCls hya i x).1 := by rw [hxx'.1]; exact inc_netCls hya i x'
      have h2' : pl.inc x'.1 (netCls hya j x).1 := by rw [hxx'.2]; exact inc_netCls hya j x'
      exact pl.point_eq (parLine_ne hy hya hij _ _) (inc_netCls hya i x) (inc_netCls hya j x)
        h1' h2'
    · rintro ⟨ℓ, m⟩
      have hne := parLine_ne hy hya hij ℓ m
      obtain ⟨z, hzℓ, hzm⟩ := (pl.point_on ℓ.1 m.1 hne).exists
      have hza : ¬ pl.inc z a := by
        intro hza
        have e1 : z = y i := pl.point_eq ℓ.2.2 hzℓ hza ℓ.2.1 (hya i)
        have e2 : z = y j := pl.point_eq m.2.2 hzm hza m.2.1 (hya j)
        exact hij (hy (e1.symm.trans e2))
      exact ⟨⟨z, hza⟩, Prod.ext (netCls_eq hya (x := ⟨z, hza⟩) hzℓ) (netCls_eq hya (x := ⟨z, hza⟩) hzm)⟩

@[simp] lemma planeNet_cls (i : Fin 3) (x : pl.AffPt a) :
    (planeNet hy hya).cls i x = netCls hya i x := rfl

include hya in
lemma card_parLine (i : Fin 3) : Fintype.card (pl.ParLine a y i) = n := by
  rw [Fintype.card_subtype]
  have : (univ.filter fun ℓ => pl.inc (y i) ℓ ∧ ℓ ≠ a)
      = (univ.filter fun ℓ => pl.inc (y i) ℓ).erase a := by
    ext ℓ; simp [and_comm]
  rw [this, Finset.card_erase_of_mem (by simp [hya i]), pl.card_through]
  omega

end ProjectivePlane

end MoorhouseRank
