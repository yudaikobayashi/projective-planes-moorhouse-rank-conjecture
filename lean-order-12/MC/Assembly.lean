import MC.Affine

/-!
# Special 3-nets, coherent type, and the assembly (Prop. 2.5(b), Lemma 2.3(i), Theorem 4.1)

* `Special K`: the 3-subnet `K` has a relation that is not a constant relation.
* `CoherentType t`: the four relations `t 0, …, t 3` of the 3-subnets of a 4-net span a space of
  dimension `≤ 2` modulo the functions that are constant on every class (in a 4-net with four
  special 3-subnets the dimension is always `≥ 2`, so this is "dimension 2").
* `TheoremUHyp`, `LemmaXHyp`: Theorem U and Lemma X for the 4-subnets of `Π ∖ a`, as hypotheses.

Main result: `no_plane_of_special` — if every 3-subnet of `Π ∖ a` is special and Theorem U holds
for the 4-subnets, then `|F| + 1 ≥ n`. For `F = ZMod p` and `n = pm`, `m ≥ 2`, this is false.
-/

open Finset Module
open scoped Classical

namespace MC

variable {P L : Type*} [Fintype P] [Fintype L] {n : ℕ}

namespace ProjectivePlane

variable (pl : ProjectivePlane P L n) (a : L) (F : Type*) [Field F]

/-- The net `K` is special: it has a relation that is not a constant relation. -/
def Special (K : Finset P) : Prop := ∃ g ∈ pl.rel a F K, g ∉ pl.CC a F

/-- The four 3-subsets of `{κ 0, κ 1, κ 2, κ 3}`; `sub3 κ i` leaves out `κ i`. -/
noncomputable def sub3 (κ : Fin 4 → P) : Fin 4 → Finset P :=
  ![{κ 1, κ 2, κ 3}, {κ 0, κ 2, κ 3}, {κ 0, κ 1, κ 3}, {κ 0, κ 1, κ 2}]

/-- Coherent type: the `t i` span a space of dimension `≤ 2` modulo constant functions. -/
def CoherentType (t : Fin 4 → L → F) : Prop :=
  finrank F (Submodule.span F (Set.range fun i => (pl.CC a F).mkQ (t i))) ≤ 2

/-- **Theorem U** for the 4-subnets of `Π ∖ a` (as a hypothesis): if `t i` is a non-constant
relation of the 3-subnet without `κ i` (so the four 3-subnets are special), the 4-net is of
coherent type. -/
def TheoremUHyp : Prop :=
  ∀ κ : Fin 4 → P, Function.Injective κ → (∀ i, pl.inc (κ i) a) →
    ∀ t : Fin 4 → L → F, (∀ i, t i ∈ pl.rel a F (sub3 κ i) ∧ t i ∉ pl.CC a F) →
      pl.CoherentType a F t

/-- **Lemma X** for the 4-subnets of `Π ∖ a` (as a hypothesis): as `TheoremUHyp`, but only for
4-nets whose relation space has dimension `6`. -/
def LemmaXHyp : Prop :=
  ∀ κ : Fin 4 → P, Function.Injective κ → (∀ i, pl.inc (κ i) a) →
    finrank F (pl.rel a F {κ 0, κ 1, κ 2, κ 3}) = 6 →
    ∀ t : Fin 4 → L → F, (∀ i, t i ∈ pl.rel a F (sub3 κ i) ∧ t i ∉ pl.CC a F) →
      pl.CoherentType a F t

variable {pl a F}

lemma three_mem_CC (hn : 1 ≤ n) {u v w k : P} (hu : pl.inc u a) (hv : pl.inc v a)
    (hw : pl.inc w a) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) {g : L → F}
    (hg : g ∈ pl.rel a F {u, v, w}) (hk : k = u ∨ k = v ∨ k = w) (hc : pl.ConstOn a F g k) :
    g ∈ pl.CC a F := by
  rcases hk with rfl | rfl | rfl
  · have e : ({k, v, w} : Finset P) = {v, w, k} := by ext; simp; tauto
    rw [e] at hg
    exact mem_CC_of_constOn_three hn hv hw hu hvw huv.symm huw.symm hg hc
  · have e : ({u, k, w} : Finset P) = {u, w, k} := by ext; simp; tauto
    rw [e] at hg
    exact mem_CC_of_constOn_three hn hu hw hv huw huv hvw.symm hg hc
  · exact mem_CC_of_constOn_three hn hu hv hw huv huw hvw hg hc

/-- The restriction step of Prop. 2.5(b). -/
lemma restrict_step (hn : 1 ≤ n) {i : P} (hi : pl.inc i a) {t0 t2 t3 : L → F} {α β : F}
    (h0 : ∀ ℓ, pl.IsCls a i ℓ → t0 ℓ = 0) (hmem : t0 - (α • t2 + β • t3) ∈ pl.CC a F)
    (n0 : t0 ∉ pl.CC a F) (n2 : ¬ pl.ConstOn a F t2 i) (n3 : ¬ pl.ConstOn a F t3 i) :
    ∃ lam c : F, lam ≠ 0 ∧ ∀ ℓ, pl.IsCls a i ℓ → t2 ℓ = lam * t3 ℓ + c := by
  obtain ⟨d, hd⟩ := constOn_of_CC hmem hn hi
  have key : ∀ ℓ, pl.IsCls a i ℓ → α * t2 ℓ + β * t3 ℓ = -d := by
    intro ℓ hℓ
    have := hd ℓ hℓ
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h0 ℓ hℓ] at this
    linear_combination -this
  by_cases hα : α = 0
  · subst hα
    by_cases hβ : β = 0
    · subst hβ
      exact absurd (by simpa using hmem) n0
    · exact absurd ⟨-d / β, fun ℓ hℓ => by
        have := key ℓ hℓ
        field_simp
        linear_combination this⟩ n3
  · refine ⟨-β / α, -d / α, ?_, fun ℓ hℓ => ?_⟩
    · intro h
      have hβ : β = 0 := by
        rcases div_eq_zero_iff.1 h with h | h
        · simpa using h
        · exact absurd h hα
      subst hβ
      exact n2 ⟨-d / α, fun ℓ hℓ => by
        have := key ℓ hℓ
        field_simp
        linear_combination this⟩
    · have := key ℓ hℓ
      field_simp
      linear_combination this

/-- **Prop. 2.5(b).** In a 4-net of coherent type, the classes `κ 2, κ 3` are coherent with
respect to `κ 0, κ 1`: on the classes `κ 0` and `κ 1`, the relation `t 2` (of `{κ0, κ1, κ3}`) is an
affine image of `t 3` (of `{κ0, κ1, κ2}`), with non-zero slopes. -/
lemma coherent_of_type (hn : 1 ≤ n) {κ : Fin 4 → P} (hκ : Function.Injective κ)
    (ha : ∀ i, pl.inc (κ i) a) {t : Fin 4 → L → F}
    (ht : ∀ i, t i ∈ pl.rel a F (sub3 κ i) ∧ t i ∉ pl.CC a F) (hc : pl.CoherentType a F t) :
    (∃ lam c : F, lam ≠ 0 ∧ ∀ ℓ, pl.IsCls a (κ 0) ℓ → t 2 ℓ = lam * t 3 ℓ + c) ∧
    (∃ mu c : F, mu ≠ 0 ∧ ∀ ℓ, pl.IsCls a (κ 1) ℓ → t 2 ℓ = mu * t 3 ℓ + c) := by
  have d01 : κ 0 ≠ κ 1 := hκ.ne (by decide)
  have d02 : κ 0 ≠ κ 2 := hκ.ne (by decide)
  have d03 : κ 0 ≠ κ 3 := hκ.ne (by decide)
  have d12 : κ 1 ≠ κ 2 := hκ.ne (by decide)
  have d13 : κ 1 ≠ κ 3 := hκ.ne (by decide)
  have d23 : κ 2 ≠ κ 3 := hκ.ne (by decide)
  have r0 : t 0 ∈ pl.rel a F {κ 1, κ 2, κ 3} := (ht 0).1
  have r1 : t 1 ∈ pl.rel a F {κ 0, κ 2, κ 3} := (ht 1).1
  have r2 : t 2 ∈ pl.rel a F {κ 0, κ 1, κ 3} := (ht 2).1
  have r3 : t 3 ∈ pl.rel a F {κ 0, κ 1, κ 2} := (ht 3).1
  have hK : ∀ (K : Finset P), K ⊆ {κ 0, κ 1, κ 2, κ 3} → ∀ k ∈ K, pl.inc k a := by
    intro K hKs k hk
    have := hKs hk
    simp only [mem_insert, mem_singleton] at this
    rcases this with rfl | rfl | rfl | rfl <;> exact ha _
  -- components that cannot be constant
  have n2_0 : ¬ pl.ConstOn a F (t 2) (κ 0) := fun h =>
    (ht 2).2 (three_mem_CC hn (ha 0) (ha 1) (ha 3) d01 d03 d13 r2 (Or.inl rfl) h)
  have n2_1 : ¬ pl.ConstOn a F (t 2) (κ 1) := fun h =>
    (ht 2).2 (three_mem_CC hn (ha 0) (ha 1) (ha 3) d01 d03 d13 r2 (Or.inr (Or.inl rfl)) h)
  have n2_3 : ¬ pl.ConstOn a F (t 2) (κ 3) := fun h =>
    (ht 2).2 (three_mem_CC hn (ha 0) (ha 1) (ha 3) d01 d03 d13 r2 (Or.inr (Or.inr rfl)) h)
  have n3_0 : ¬ pl.ConstOn a F (t 3) (κ 0) := fun h =>
    (ht 3).2 (three_mem_CC hn (ha 0) (ha 1) (ha 2) d01 d02 d12 r3 (Or.inl rfl) h)
  have n3_1 : ¬ pl.ConstOn a F (t 3) (κ 1) := fun h =>
    (ht 3).2 (three_mem_CC hn (ha 0) (ha 1) (ha 2) d01 d02 d12 r3 (Or.inr (Or.inl rfl)) h)
  -- vanishing on the omitted class
  have z0 : ∀ ℓ, pl.IsCls a (κ 0) ℓ → t 0 ℓ = 0 := fun ℓ hℓ =>
    constOn_zero_of_not_mem (hK _ (by intro x; simp; tauto)) r0 (ha 0)
      (by simp [d01, d02, d03]) hℓ
  have z1 : ∀ ℓ, pl.IsCls a (κ 1) ℓ → t 1 ℓ = 0 := fun ℓ hℓ =>
    constOn_zero_of_not_mem (hK _ (by intro x; simp; tauto)) r1 (ha 1)
      (by simp [d01.symm, d12, d13]) hℓ
  have z3 : ∀ ℓ, pl.IsCls a (κ 3) ℓ → t 3 ℓ = 0 := fun ℓ hℓ =>
    constOn_zero_of_not_mem (hK _ (by intro x; simp; tauto)) r3 (ha 3)
      (by simp [d03.symm, d13.symm, d23.symm]) hℓ
  -- linear independence of t 2, t 3 modulo constants
  set q := (pl.CC a F).mkQ with hq
  have hli : LinearIndependent F ![q (t 2), q (t 3)] := by
    rw [LinearIndependent.pair_iff]
    intro s r hsr
    have hmem : s • t 2 + r • t 3 ∈ pl.CC a F := by
      have : q (s • t 2 + r • t 3) = 0 := by rw [map_add, map_smul, map_smul]; exact hsr
      exact (Submodule.Quotient.mk_eq_zero (pl.CC a F)).1 this
    obtain ⟨d, hd⟩ := constOn_of_CC hmem hn (ha 3)
    have hs : s = 0 := by
      by_contra hs
      apply n2_3
      refine ⟨d / s, fun ℓ hℓ => ?_⟩
      have := hd ℓ hℓ
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, z3 ℓ hℓ, mul_zero, add_zero] at this
      field_simp
      linear_combination this
    subst hs
    refine ⟨rfl, ?_⟩
    by_contra hr
    apply (ht 3).2
    have : r⁻¹ • (r • t 3) ∈ pl.CC a F := Submodule.smul_mem _ _ (by simpa using hmem)
    rwa [smul_smul, inv_mul_cancel₀ hr, one_smul] at this
  -- the span of all four equals the span of these two
  have hW : finrank F (Submodule.span F (Set.range ![q (t 2), q (t 3)])) = 2 := by
    rw [finrank_span_eq_card hli]; simp
  have hle : Submodule.span F (Set.range ![q (t 2), q (t 3)]) ≤
      Submodule.span F (Set.range fun i => q (t i)) := by
    apply Submodule.span_le.2
    rintro x ⟨j, rfl⟩
    fin_cases j
    · exact Submodule.subset_span ⟨2, rfl⟩
    · exact Submodule.subset_span ⟨3, rfl⟩
  have heq := Submodule.eq_of_le_of_finrank_le hle (by rw [hW]; exact hc)
  have expand : ∀ j, ∃ α β : F, t j - (α • t 2 + β • t 3) ∈ pl.CC a F := by
    intro j
    have hm : q (t j) ∈ Submodule.span F (Set.range ![q (t 2), q (t 3)]) := by
      rw [heq]; exact Submodule.subset_span ⟨j, rfl⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 hm
    refine ⟨c 0, c 1, ?_⟩
    have : q (t j) = q (c 0 • t 2 + c 1 • t 3) := by
      rw [← hc, Fin.sum_univ_two, map_add, map_smul, map_smul]; rfl
    exact (Submodule.Quotient.eq _).1 this
  obtain ⟨α, β, h0⟩ := expand 0
  obtain ⟨α', β', h1⟩ := expand 1
  exact ⟨restrict_step hn (ha 0) z0 h0 (ht 0).2 n2_0 n3_0,
    restrict_step hn (ha 1) z1 h1 (ht 1).2 n2_1 n3_1⟩

end ProjectivePlane

end MC
