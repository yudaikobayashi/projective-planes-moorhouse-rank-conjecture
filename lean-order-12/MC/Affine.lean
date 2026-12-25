import MC.Plane

/-!
# Nets inside `Π ∖ a`

`Π` is a projective plane of order `n`, `a` a line (the line at infinity). The parallel classes of
the affine plane `Π ∖ a` are the points `i` of `a`; the lines of class `i` are the lines `ℓ ≠ a`
through `i`. For a set `K` of points of `a`, the net `K` has the affine points and the lines of the
classes in `K`.

A relation of the net `K` over a field `F` is stored as a function on *all* lines of `Π` that
vanishes off the lines of `K` and whose sum over the lines through every affine point is `0`
(`rel K`). `CC` is the space of functions that are constant on each parallel class; a relation in
`CC` is a *constant relation*.
-/

open Finset Module
open scoped Classical

namespace MC

variable {P L : Type*} [Fintype P] [Fintype L] {n : ℕ}

namespace ProjectivePlane

variable (pl : ProjectivePlane P L n) (a : L)

/-- A line through `x` and `y` (the line if `x ≠ y`; `a` otherwise, never used). -/
noncomputable def jn (x y : P) : L := if h : x = y then a else pl.join x y h

lemma jn_spec {x y : P} (h : x ≠ y) : pl.inc x (pl.jn a x y) ∧ pl.inc y (pl.jn a x y) := by
  simp only [jn, h, dite_false]
  exact ⟨pl.inc_join_left h, pl.inc_join_right h⟩

lemma jn_eq {x y : P} (h : x ≠ y) {ℓ : L} (hx : pl.inc x ℓ) (hy : pl.inc y ℓ) :
    pl.jn a x y = ℓ :=
  pl.line_eq h (pl.jn_spec a h).1 (pl.jn_spec a h).2 hx hy

/-- `ℓ` is a line of the parallel class `i`. -/
def IsCls (i : P) (ℓ : L) : Prop := ℓ ≠ a ∧ pl.inc i ℓ

/-- `ℓ` is a line of the net `K`. -/
def InK (K : Finset P) (ℓ : L) : Prop := ℓ ≠ a ∧ ∃ i ∈ K, pl.inc i ℓ

variable (F : Type*) [Field F]

/-- Sum of `g` over the lines through `x`. -/
noncomputable def psum (g : L → F) (x : P) : F := ∑ ℓ ∈ univ.filter (fun ℓ => pl.inc x ℓ), g ℓ

lemma psum_add (g h : L → F) (x : P) : pl.psum F (g + h) x = pl.psum F g x + pl.psum F h x := by
  simp [psum, Finset.sum_add_distrib]

lemma psum_smul (c : F) (g : L → F) (x : P) : pl.psum F (c • g) x = c * pl.psum F g x := by
  simp [psum, Finset.mul_sum]

/-- The relation space of the net `K` (as functions on all lines of `Π`). -/
def rel (K : Finset P) : Submodule F (L → F) where
  carrier := {g | (∀ ℓ, ¬ pl.InK a K ℓ → g ℓ = 0) ∧ ∀ x, ¬ pl.inc x a → pl.psum F g x = 0}
  add_mem' := by
    rintro g h ⟨hg1, hg2⟩ ⟨hh1, hh2⟩
    refine ⟨fun ℓ hℓ => by simp [hg1 ℓ hℓ, hh1 ℓ hℓ], fun x hx => ?_⟩
    rw [psum_add, hg2 x hx, hh2 x hx, add_zero]
  zero_mem' := ⟨fun _ _ => rfl, fun x _ => by simp [psum]⟩
  smul_mem' := by
    rintro c g ⟨hg1, hg2⟩
    refine ⟨fun ℓ hℓ => by simp [hg1 ℓ hℓ], fun x hx => ?_⟩
    rw [psum_smul, hg2 x hx, mul_zero]

/-- Functions constant on every parallel class. -/
def CC : Submodule F (L → F) where
  carrier := {g | ∀ i ℓ ℓ', pl.inc i a → pl.IsCls a i ℓ → pl.IsCls a i ℓ' → g ℓ = g ℓ'}
  add_mem' := by
    intro g h hg hh i ℓ ℓ' hi h1 h2
    simp [hg i ℓ ℓ' hi h1 h2, hh i ℓ ℓ' hi h1 h2]
  zero_mem' := by intro i ℓ ℓ' _ _ _; rfl
  smul_mem' := by
    intro c g hg i ℓ ℓ' hi h1 h2
    simp [hg i ℓ ℓ' hi h1 h2]

/-- `g` is constant on the class `i`. -/
def ConstOn (g : L → F) (i : P) : Prop := ∃ c, ∀ ℓ, pl.IsCls a i ℓ → g ℓ = c

variable {pl a F}

lemma rel_mono {K K' : Finset P} (h : K ⊆ K') : pl.rel a F K ≤ pl.rel a F K' := by
  rintro g ⟨hg1, hg2⟩
  exact ⟨fun ℓ hℓ => hg1 ℓ fun ⟨h1, i, hi, h2⟩ => hℓ ⟨h1, i, h hi, h2⟩, hg2⟩

/-! ## Incidence facts -/

lemma ne_of_aff {x i : P} (hx : ¬ pl.inc x a) (hi : pl.inc i a) : x ≠ i :=
  fun e => hx (e ▸ hi)

lemma jn_ne_a {x i : P} (hx : ¬ pl.inc x a) (hi : pl.inc i a) : pl.jn a x i ≠ a := by
  intro e
  have := (pl.jn_spec a (ne_of_aff hx hi)).1
  rw [e] at this
  exact hx this

lemma isCls_jn {x i : P} (hx : ¬ pl.inc x a) (hi : pl.inc i a) : pl.IsCls a i (pl.jn a x i) :=
  ⟨jn_ne_a hx hi, (pl.jn_spec a (ne_of_aff hx hi)).2⟩

lemma jn_eq_of_cls {x i : P} {ℓ : L} (hx : ¬ pl.inc x a) (hi : pl.inc i a) (hℓ : pl.IsCls a i ℓ)
    (hxℓ : pl.inc x ℓ) : pl.jn a x i = ℓ :=
  pl.jn_eq a (ne_of_aff hx hi) hxℓ hℓ.2

/-- A line of class `i` contains no other point of `a`. -/
lemma eq_of_cls {i j : P} {ℓ : L} (hi : pl.inc i a) (hj : pl.inc j a) (hℓ : pl.IsCls a i ℓ)
    (hjℓ : pl.inc j ℓ) : j = i :=
  pl.point_eq hℓ.1 hjℓ hj hℓ.2 hi

lemma not_inK_of_cls {K : Finset P} (hK : ∀ k ∈ K, pl.inc k a) {i : P} (hi : pl.inc i a)
    (hiK : i ∉ K) {ℓ : L} (hℓ : pl.IsCls a i ℓ) : ¬ pl.InK a K ℓ := by
  rintro ⟨-, k, hk, hkℓ⟩
  exact hiK (eq_of_cls hi (hK k hk) hℓ hkℓ ▸ hk)

lemma inK_of_cls {K : Finset P} {i : P} (hiK : i ∈ K) {ℓ : L} (hℓ : pl.IsCls a i ℓ) :
    pl.InK a K ℓ := ⟨hℓ.1, i, hiK, hℓ.2⟩

/-- Lines of two different classes meet in an affine point. -/
lemma meet_aff {i j : P} (hi : pl.inc i a) (hj : pl.inc j a) (hij : i ≠ j) {ℓ m : L}
    (hℓ : pl.IsCls a i ℓ) (hm : pl.IsCls a j m) :
    ∃ x, ¬ pl.inc x a ∧ pl.inc x ℓ ∧ pl.inc x m := by
  have hne : ℓ ≠ m := by
    rintro rfl
    exact hij (eq_of_cls hj hi hm hℓ.2)
  obtain ⟨x, hxℓ, hxm⟩ := (pl.point_on ℓ m hne).exists
  refine ⟨x, fun hxa => hij ?_, hxℓ, hxm⟩
  rw [← eq_of_cls hi hxa hℓ hxℓ, ← eq_of_cls hj hxa hm hxm]

/-- Every class has a line (for `n ≥ 1`). -/
lemma exists_cls (hn : 1 ≤ n) (i : P) : ∃ ℓ, pl.IsCls a i ℓ := by
  have hcard := pl.card_through i
  have : ((univ.filter fun ℓ => pl.inc i ℓ).erase a).Nonempty := by
    rw [← Finset.card_pos]
    have := Finset.pred_card_le_card_erase (s := univ.filter fun ℓ => pl.inc i ℓ) (a := a)
    omega
  obtain ⟨ℓ, hℓ⟩ := this
  simp only [mem_erase, mem_filter, mem_univ, true_and] at hℓ
  exact ⟨ℓ, hℓ⟩

/-! ## The pencil sum of a relation -/

/-- For `g` vanishing off the lines of `K`, the pencil sum at an affine point `x` is
`∑_{i ∈ K} g (line of class i through x)`. -/
lemma psum_eq {K : Finset P} (hK : ∀ k ∈ K, pl.inc k a) {g : L → F}
    (hg : ∀ ℓ, ¬ pl.InK a K ℓ → g ℓ = 0) {x : P} (hx : ¬ pl.inc x a) :
    pl.psum F g x = ∑ i ∈ K, g (pl.jn a x i) := by
  have hinj : Set.InjOn (pl.jn a x) K := by
    intro i hi j hj e
    have h1 := isCls_jn hx (hK i hi)
    have h2 := isCls_jn hx (hK j hj)
    rw [e] at h1
    exact eq_of_cls (hK j hj) (hK i hi) h2 h1.2
  rw [← Finset.sum_image hinj, psum]
  symm
  apply Finset.sum_subset
  · intro ℓ hℓ
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hℓ
    simpa using (pl.jn_spec a (ne_of_aff hx (hK i hi))).1
  · intro ℓ hℓ hℓ'
    simp only [mem_filter, mem_univ, true_and] at hℓ
    apply hg
    rintro ⟨hℓa, i, hi, hiℓ⟩
    exact hℓ' (Finset.mem_image.2 ⟨i, hi, jn_eq_of_cls hx (hK i hi) ⟨hℓa, hiℓ⟩ hℓ⟩)

lemma rel_sum {K : Finset P} (hK : ∀ k ∈ K, pl.inc k a) {g : L → F} (hg : g ∈ pl.rel a F K)
    {x : P} (hx : ¬ pl.inc x a) : ∑ i ∈ K, g (pl.jn a x i) = 0 := by
  rw [← psum_eq hK hg.1 hx]; exact hg.2 x hx

/-- If a relation of `K` is constant on all classes of `K` except `u` and `v`, it is constant on
`u` too (Lemma 2.1, first part, for any number of classes). -/
lemma constOn_of_but_two (hn : 1 ≤ n) {K : Finset P} (hK : ∀ k ∈ K, pl.inc k a) {u v : P}
    (hu : u ∈ K) (hv : v ∈ K) (huv : u ≠ v) {g : L → F} (hg : g ∈ pl.rel a F K)
    (hc : ∀ k ∈ K, k ≠ u → k ≠ v → pl.ConstOn a F g k) : pl.ConstOn a F g u := by
  obtain ⟨m, hm⟩ := exists_cls (pl := pl) (a := a) hn v
  choose! c hc' using hc
  have key : ∀ ℓ, pl.IsCls a u ℓ →
      g ℓ = -(g m + ∑ k ∈ (K.erase u).erase v, c k) := by
    intro ℓ hℓ
    obtain ⟨x, hx, hxℓ, hxm⟩ := meet_aff (hK u hu) (hK v hv) huv hℓ hm
    have hs := rel_sum hK hg hx
    rw [← Finset.add_sum_erase _ _ hu, ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨huv.symm, hv⟩),
      jn_eq_of_cls hx (hK u hu) hℓ hxℓ, jn_eq_of_cls hx (hK v hv) hm hxm] at hs
    have hrest : ∑ k ∈ (K.erase u).erase v, g (pl.jn a x k) = ∑ k ∈ (K.erase u).erase v, c k := by
      apply Finset.sum_congr rfl
      intro k hk
      simp only [mem_erase] at hk
      exact hc' k hk.2.2 hk.2.1 hk.1 _ (isCls_jn hx (hK k hk.2.2))
    rw [hrest] at hs
    linear_combination hs
  exact ⟨_, key⟩

/-- A relation of `K` that is constant on every class of `K` is a constant relation. -/
lemma mem_CC_of_constOn {K : Finset P} (hK : ∀ k ∈ K, pl.inc k a) {g : L → F}
    (hg : g ∈ pl.rel a F K) (hc : ∀ k ∈ K, pl.ConstOn a F g k) : g ∈ pl.CC a F := by
  intro i ℓ ℓ' hi h1 h2
  by_cases hiK : i ∈ K
  · obtain ⟨c, hc⟩ := hc i hiK
    rw [hc ℓ h1, hc ℓ' h2]
  · rw [hg.1 ℓ (not_inK_of_cls hK hi hiK h1), hg.1 ℓ' (not_inK_of_cls hK hi hiK h2)]

/-- An element of `CC` is constant on each class. -/
lemma constOn_of_CC {g : L → F} (hg : g ∈ pl.CC a F) (hn : 1 ≤ n) {i : P} (hi : pl.inc i a) :
    pl.ConstOn a F g i := by
  obtain ⟨ℓ0, h0⟩ := exists_cls (pl := pl) (a := a) hn i
  exact ⟨g ℓ0, fun ℓ hℓ => hg i ℓ ℓ0 hi hℓ h0⟩

lemma constOn_zero_of_not_mem {K : Finset P} (hK : ∀ k ∈ K, pl.inc k a) {g : L → F}
    (hg : g ∈ pl.rel a F K) {i : P} (hi : pl.inc i a) (hiK : i ∉ K) {ℓ : L}
    (hℓ : pl.IsCls a i ℓ) : g ℓ = 0 :=
  hg.1 ℓ (not_inK_of_cls hK hi hiK hℓ)

/-- Lemma 2.1 (first part) for a 3-net: a relation of `{u, v, w}` that is constant on the class
`w` is a constant relation. -/
lemma mem_CC_of_constOn_three (hn : 1 ≤ n) {u v w : P} (hu : pl.inc u a) (hv : pl.inc v a)
    (hw : pl.inc w a) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) {g : L → F}
    (hg : g ∈ pl.rel a F {u, v, w}) (hc : pl.ConstOn a F g w) : g ∈ pl.CC a F := by
  have hK : ∀ k ∈ ({u, v, w} : Finset P), pl.inc k a := by
    intro k hk; simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl | rfl <;> assumption
  have only : ∀ k ∈ ({u, v, w} : Finset P), k ≠ u → k ≠ v → pl.ConstOn a F g k := by
    intro k hk h1 h2
    simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl | rfl
    · exact absurd rfl h1
    · exact absurd rfl h2
    · exact hc
  have cu := constOn_of_but_two hn hK (by simp) (by simp) huv hg only
  have cv := constOn_of_but_two hn hK (by simp) (by simp) huv.symm hg (fun k hk h1 h2 => only k hk h2 h1)
  apply mem_CC_of_constOn hK hg
  intro k hk
  simp only [mem_insert, mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact cu
  · exact cv
  · exact hc

end ProjectivePlane

end MC
