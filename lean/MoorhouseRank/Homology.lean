import MoorhouseRank.Plane

/-!
# Groups of homologies

A group `H` acting on points and lines is a *group of homologies with centre `C` and axis `a`* if
it acts by collineations (incidence is preserved), faithfully on points, `C` is not on `a`, every
element fixes every point of `a` and every line through `C`.

We prove: a homology `≠ 1` fixes no line through a point `y ∈ a` other than `a` and `yC`; hence, if
`|H| = n - 1`, `H` is transitive on these `n - 1` lines.
-/

open Finset
open scoped Classical

namespace MoorhouseRank

variable {P L : Type*} [Fintype P] [Fintype L] {n : ℕ}

/-- `H` acts on `pl` as a group of homologies with centre `C` and axis `a`. -/
structure IsHomologyGroup (pl : ProjectivePlane P L n) (H : Type*) [Group H] [MulAction H P]
    [MulAction H L] (C : P) (a : L) : Prop where
  /-- `H` acts by collineations. -/
  inc_smul : ∀ (h : H) (x : P) (ℓ : L), pl.inc (h • x) (h • ℓ) ↔ pl.inc x ℓ
  /-- The action on points is faithful, so `H` is a group of collineations. -/
  faithful : ∀ h : H, (∀ x : P, h • x = x) → h = 1
  centre_not_on_axis : ¬ pl.inc C a
  fix_axis : ∀ (h : H) (x : P), pl.inc x a → h • x = x
  fix_centre : ∀ (h : H) (ℓ : L), pl.inc C ℓ → h • ℓ = ℓ

namespace IsHomologyGroup

variable {pl : ProjectivePlane P L n} {H : Type*} [Group H] [MulAction H P] [MulAction H L]
  {C : P} {a : L} (hH : IsHomologyGroup pl H C a)
include hH

lemma inc_smul_of_fix {h : H} {x : P} (hx : h • x = x) {ℓ : L} (hxℓ : pl.inc x ℓ) :
    pl.inc x (h • ℓ) := by
  have := (hH.inc_smul h x ℓ).2 hxℓ
  rwa [hx] at this

lemma fixed_line {h : H} {x y : P} (hx : h • x = x) (hy : h • y = y) (hxy : x ≠ y) {ℓ : L}
    (hxℓ : pl.inc x ℓ) (hyℓ : pl.inc y ℓ) : h • ℓ = ℓ :=
  pl.line_eq hxy (hH.inc_smul_of_fix hx hxℓ) (hH.inc_smul_of_fix hy hyℓ) hxℓ hyℓ

lemma fixed_point {h : H} {ℓ m : L} (hℓ : h • ℓ = ℓ) (hm : h • m = m) (hℓm : ℓ ≠ m) {x : P}
    (hxℓ : pl.inc x ℓ) (hxm : pl.inc x m) : h • x = x := by
  have h1 := (hH.inc_smul h x ℓ).2 hxℓ
  have h2 := (hH.inc_smul h x m).2 hxm
  rw [hℓ] at h1
  rw [hm] at h2
  exact pl.point_eq hℓm h1 h2 hxℓ hxm

lemma fix_axis_line {y y' : P} (hy : pl.inc y a) (hy' : pl.inc y' a) (hyy' : y ≠ y') (h : H) :
    h • a = a :=
  hH.fixed_line (hH.fix_axis h y hy) (hH.fix_axis h y' hy') hyy' hy hy'

lemma fix_centre_point {y y' : P} (hy : pl.inc y a) (hy' : pl.inc y' a) (hyy' : y ≠ y')
    (h : H) : h • C = C := by
  have hC := hH.centre_not_on_axis
  have h1 : C ≠ y := fun e => hC (e ▸ hy)
  have h2 : C ≠ y' := fun e => hC (e ▸ hy')
  obtain ⟨k, hCk, hyk⟩ := (pl.line_through C y h1).exists
  obtain ⟨k', hCk', hyk'⟩ := (pl.line_through C y' h2).exists
  have hkk' : k ≠ k' := by
    intro e
    subst e
    have : k = a := pl.line_eq hyy' hyk hyk' hy hy'
    exact hC (this ▸ hCk)
  exact hH.fixed_point (hH.fix_centre h k hCk) (hH.fix_centre h k' hCk') hkk' hCk hCk'

/-- A homology fixing a line `ℓ` through `y ∈ a`, with `ℓ ≠ a` and `C ∉ ℓ`, is the identity. -/
theorem eq_one_of_fix_line (hn : 2 ≤ n) {y : P} (hy : pl.inc y a) {ℓ : L} (hyℓ : pl.inc y ℓ)
    (hℓa : ℓ ≠ a) (hCℓ : ¬ pl.inc C ℓ) (h : H) (hfix : h • ℓ = ℓ) : h = 1 := by
  obtain ⟨y', hy', hyy', -⟩ := pl.exists_on_line_ne hn a y y
  replace hyy' := Ne.symm hyy'
  have hCfix : h • C = C := hH.fix_centre_point hy hy' hyy' h
  have hℓpts : ∀ z, pl.inc z ℓ → h • z = z := by
    intro z hz
    by_cases hza : pl.inc z a
    · exact hH.fix_axis h z hza
    · have hCz : C ≠ z := fun e => hCℓ (e ▸ hz)
      obtain ⟨k, hCk, hzk⟩ := (pl.line_through C z hCz).exists
      have hne : k ≠ ℓ := fun e => hCℓ (e ▸ hCk)
      exact hH.fixed_point (hH.fix_centre h k hCk) hfix hne hzk hz
  apply hH.faithful h
  intro w
  by_cases hwa : pl.inc w a
  · exact hH.fix_axis h w hwa
  by_cases hwℓ : pl.inc w ℓ
  · exact hℓpts w hwℓ
  by_cases hwC : w = C
  · rw [hwC]; exact hCfix
  have hCw : C ≠ w := Ne.symm hwC
  obtain ⟨k, hCk, hwk⟩ := (pl.line_through C w hCw).exists
  have hkℓ : k ≠ ℓ := fun e => hCℓ (e ▸ hCk)
  obtain ⟨u, huk, huℓ⟩ := (pl.point_on k ℓ hkℓ).exists
  obtain ⟨z, hzℓ, hzy, hzu⟩ := pl.exists_on_line_ne hn ℓ y u
  have hzk : ¬ pl.inc z k := fun hzk => hzu (pl.point_eq hkℓ hzk hzℓ huk huℓ)
  have hza : ¬ pl.inc z a := fun hza => hzy (pl.point_eq hℓa hzℓ hza hyℓ hy)
  have hwz : w ≠ z := fun e => hwℓ (e ▸ hzℓ)
  obtain ⟨m, hwm, hzm⟩ := (pl.line_through w z hwz).exists
  have hma : m ≠ a := fun e => hwa (e ▸ hwm)
  obtain ⟨q, hqm, hqa⟩ := (pl.point_on m a hma).exists
  have hqz : q ≠ z := fun e => hza (e ▸ hqa)
  have hmfix : h • m = m := hH.fixed_line (hH.fix_axis h q hqa) (hℓpts z hzℓ) hqz hqm hzm
  have hmk : m ≠ k := fun e => hzk (e ▸ hzm)
  exact hH.fixed_point hmfix (hH.fix_centre h k hCk) hmk hwm hwk

/-- If `|H| = n - 1`, `H` is transitive on the lines through `y ∈ a` other than `a` and `c = yC`. -/
theorem exists_smul_eq [Fintype H] (hn : 2 ≤ n) (hcard : Fintype.card H = n - 1) {y : P}
    (hy : pl.inc y a) {c : L} (hCc : pl.inc C c)
    (hyc : pl.inc y c) {ℓ ℓ' : L} (hyℓ : pl.inc y ℓ) (hℓa : ℓ ≠ a) (hℓc : ℓ ≠ c)
    (hyℓ' : pl.inc y ℓ') (hℓ'a : ℓ' ≠ a) (hℓ'c : ℓ' ≠ c) : ∃ h : H, h • ℓ = ℓ' := by
  obtain ⟨y', hy', hyy', -⟩ := pl.exists_on_line_ne hn a y y
  replace hyy' := Ne.symm hyy'
  have hC := hH.centre_not_on_axis
  have hca : c ≠ a := fun e => hC (e ▸ hCc)
  have hyC : y ≠ C := fun e => hC (e ▸ hy)
  have hCℓ : ¬ pl.inc C ℓ := fun hCℓ => hℓc (pl.line_eq hyC hyℓ hCℓ hyc hCc)
  let S : Finset L := ((univ.filter fun m => pl.inc y m).erase a).erase c
  have hS : S.card = n - 1 := by
    have h1 : a ∈ univ.filter fun m => pl.inc y m := by simp [hy]
    have h2 : c ∈ (univ.filter fun m => pl.inc y m).erase a := by simp [hca, hyc]
    simp only [S]
    rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1, pl.card_through]
    omega
  have hmaps : ∀ g : H, g • ℓ ∈ S := by
    intro g
    have hga : g • a = a := hH.fix_axis_line hy hy' hyy' g
    have hgc : g • c = c := hH.fix_centre g c hCc
    simp only [S, Finset.mem_erase, Finset.mem_filter, mem_univ, true_and]
    refine ⟨?_, ?_, hH.inc_smul_of_fix (hH.fix_axis g y hy) hyℓ⟩
    · intro e; rw [← hgc] at e; exact hℓc (MulAction.injective g e)
    · intro e; rw [← hga] at e; exact hℓa (MulAction.injective g e)
  have hinj : Function.Injective fun g : H => g • ℓ := by
    intro g g' e
    replace e : g • ℓ = g' • ℓ := e
    have hfix : (g⁻¹ * g') • ℓ = ℓ := by rw [mul_smul, ← e, inv_smul_smul]
    have := hH.eq_one_of_fix_line hn hy hyℓ hℓa hCℓ _ hfix
    exact (inv_mul_eq_one.1 this)
  have himg : univ.image (fun g : H => g • ℓ) = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro m hm
      obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hm
      exact hmaps g
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, hcard, hS]
  have hmem : ℓ' ∈ S := by
    simp only [S, Finset.mem_erase, Finset.mem_filter, mem_univ, true_and]
    exact ⟨hℓ'c, hℓ'a, hyℓ'⟩
  rw [← himg] at hmem
  obtain ⟨g, -, hg⟩ := Finset.mem_image.1 hmem
  exact ⟨g, hg⟩

end IsHomologyGroup

end MoorhouseRank
