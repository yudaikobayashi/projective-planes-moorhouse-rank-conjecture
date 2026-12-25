import MC.TypeII
import MC.Prop36
import MC.Rank

/-!
# Lemma X for order 12 (`p = 3`) and Theorem A for order 12

`lemmaX_12_of : Prop36 → pl.LemmaXHyp a (ZMod 3)` for a projective plane `pl` of order 12, and
`lemmaX_12` (with `prop36`). Hence `theoremA_12_final : pl.HypM a (ZMod 3) → False`.

The proof: `dim N = 6` and the three constant relations make the four `t i` dependent modulo
constants. A dependency with at most two non-zero coefficients is impossible; with four it is
type I (`typeI_false`); with three it is type II (`typeII`), which gives coherent type.
-/

open Finset Module
open scoped Classical

namespace MC

lemma perm3a {α : Type*} [DecidableEq α] {x y z : α} : ({x, z, y} : Finset α) = {x, y, z} := by
  ext w; simp only [mem_insert, mem_singleton]; tauto

lemma perm3b {α : Type*} [DecidableEq α] {x y z : α} : ({y, z, x} : Finset α) = {x, y, z} := by
  ext w; simp only [mem_insert, mem_singleton]; tauto

lemma perm3c {α : Type*} [DecidableEq α] {x y z : α} : ({y, x, z} : Finset α) = {x, y, z} := by
  ext w; simp only [mem_insert, mem_singleton]; tauto

namespace ProjectivePlane

variable {P L : Type*} [Fintype P] [Fintype L] {pl : ProjectivePlane P L 12} {a : L}

variable (pl a) in
/-- The constant relation `1` on the class `j`, `−1` on the class `i`. -/
noncomputable def cst (i j : P) : L → ZMod 3 :=
  fun ℓ => if pl.IsCls a j ℓ then 1 else if pl.IsCls a i ℓ then -1 else 0

lemma cls_iff {k j : P} {ℓ : L} (hk : pl.inc k a) (hj : pl.inc j a) (hℓ : pl.IsCls a k ℓ) :
    pl.IsCls a j ℓ ↔ j = k :=
  ⟨fun h => eq_of_cls hk hj hℓ h.2, fun h => h ▸ hℓ⟩

lemma cst_apply {k i j : P} {ℓ : L} (hk : pl.inc k a) (hi : pl.inc i a) (hj : pl.inc j a)
    (hℓ : pl.IsCls a k ℓ) :
    pl.cst a i j ℓ = if j = k then 1 else if i = k then -1 else 0 := by
  simp only [cst, cls_iff hk hj hℓ, cls_iff hk hi hℓ]

lemma cst_mem_CC {i j : P} (hi : pl.inc i a) (hj : pl.inc j a) :
    pl.cst a i j ∈ pl.CC a (ZMod 3) := by
  intro k ℓ ℓ' hk h1 h2
  rw [cst_apply hk hi hj h1, cst_apply hk hi hj h2]

lemma cst_mem_rel {i j : P} (hi : pl.inc i a) (hj : pl.inc j a) (hij : i ≠ j) :
    pl.cst a i j ∈ pl.rel a (ZMod 3) {i, j} := by
  refine ⟨fun ℓ hℓ => ?_, fun x hx => ?_⟩
  · have h1 : ¬ pl.IsCls a i ℓ := fun h => hℓ (inK_of_cls (by simp) h)
    have h2 : ¬ pl.IsCls a j ℓ := fun h => hℓ (inK_of_cls (by simp) h)
    simp [cst, h1, h2]
  · have hK : ∀ k ∈ ({i, j} : Finset P), pl.inc k a := by
      intro k hk; simp only [mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl <;> assumption
    rw [psum_eq hK (fun ℓ hℓ => ?_) hx, Finset.sum_pair hij]
    · have c1 := isCls_jn hx hi
      have c2 := isCls_jn hx hj
      have n21 : ¬ pl.IsCls a j (pl.jn a x i) := fun h => hij (eq_of_cls hi hj c1 h.2).symm
      simp [cst, c1, c2, n21]
    · have h1 : ¬ pl.IsCls a i ℓ := fun h => hℓ (inK_of_cls (by simp) h)
      have h2 : ¬ pl.IsCls a j ℓ := fun h => hℓ (inK_of_cls (by simp) h)
      simp [cst, h1, h2]

/-- If all `v i` lie in the span of two vectors, the span of the `v i` has dimension `≤ 2`. -/
lemma coh_of_span {V : Type*} [AddCommGroup V] [Module (ZMod 3) V] [Module.Finite (ZMod 3) V]
    {v : Fin 4 → V} (h : ∃ x y : V, ∀ i, v i ∈ Submodule.span (ZMod 3) ({x, y} : Set V)) :
    finrank (ZMod 3) (Submodule.span (ZMod 3) (Set.range v)) ≤ 2 := by
  obtain ⟨x, y, hxy⟩ := h
  have hle : Submodule.span (ZMod 3) (Set.range v) ≤
      Submodule.span (ZMod 3) ((({x, y} : Finset V) : Set V)) := by
    apply Submodule.span_le.2
    rintro _ ⟨i, rfl⟩
    have := hxy i
    simpa using this
  calc finrank (ZMod 3) (Submodule.span (ZMod 3) (Set.range v))
      ≤ finrank (ZMod 3) (Submodule.span (ZMod 3) ((({x, y} : Finset V) : Set V))) :=
        Submodule.finrank_mono hle
    _ ≤ ({x, y} : Finset V).card := finrank_span_finset_le_card _
    _ ≤ 2 := Finset.card_le_two

/-- Type II with special class `c3` and a dependency `g0 a0 + g1 a1 + g2 a2 ≡ 0`: the four
relations lie, modulo constants, in the span of two of them. -/
lemma coh_of_typeII (h36 : Prop36) {c0 c1 c2 c3 : P} (h0 : pl.inc c0 a) (h1 : pl.inc c1 a)
    (h2 : pl.inc c2 a) (h3 : pl.inc c3 a) (d01 : c0 ≠ c1) (d02 : c0 ≠ c2) (d03 : c0 ≠ c3)
    (d12 : c1 ≠ c2) (d13 : c1 ≠ c3) (d23 : c2 ≠ c3) {a0 a1 a2 u : L → ZMod 3} {g0 g1 g2 : ZMod 3}
    (ne0 : g0 ≠ 0) (ne1 : g1 ≠ 0) (ne2 : g2 ≠ 0)
    (ha0 : a0 ∈ pl.rel a (ZMod 3) {c1, c2, c3}) (n0 : a0 ∉ pl.CC a (ZMod 3))
    (ha1 : a1 ∈ pl.rel a (ZMod 3) {c0, c2, c3}) (n1 : a1 ∉ pl.CC a (ZMod 3))
    (ha2 : a2 ∈ pl.rel a (ZMod 3) {c0, c1, c3}) (n2 : a2 ∉ pl.CC a (ZMod 3))
    (hu : u ∈ pl.rel a (ZMod 3) {c0, c1, c2}) (nu : u ∉ pl.CC a (ZMod 3))
    (hS : g0 • a0 + g1 • a1 + g2 • a2 ∈ pl.CC a (ZMod 3)) :
    ∃ x y : (L → ZMod 3) ⧸ pl.CC a (ZMod 3),
      (pl.CC a (ZMod 3)).mkQ a0 ∈ Submodule.span (ZMod 3) ({x, y} : Set _) ∧
      (pl.CC a (ZMod 3)).mkQ a1 ∈ Submodule.span (ZMod 3) ({x, y} : Set _) ∧
      (pl.CC a (ZMod 3)).mkQ a2 ∈ Submodule.span (ZMod 3) ({x, y} : Set _) ∧
      (pl.CC a (ZMod 3)).mkQ u ∈ Submodule.span (ZMod 3) ({x, y} : Set _) := by
  have nsm : ∀ {g : ZMod 3} {f : L → ZMod 3}, g ≠ 0 → f ∉ pl.CC a (ZMod 3) →
      g • f ∉ pl.CC a (ZMod 3) := by
    intro g f hg hf h
    apply hf
    have := Submodule.smul_mem _ g⁻¹ h
    rwa [smul_smul, inv_mul_cancel₀ hg, one_smul] at this
  set q := (pl.CC a (ZMod 3)).mkQ with hq
  set S := Submodule.span (ZMod 3) ({q a1, q a2} : Set ((L → ZMod 3) ⧸ pl.CC a (ZMod 3))) with hSdef
  have hX : q a1 ∈ S := Submodule.subset_span (by simp)
  have hY : q a2 ∈ S := Submodule.subset_span (by simp)
  have q0 : ∀ f : L → ZMod 3, f ∈ pl.CC a (ZMod 3) → q f = 0 := fun f hf =>
    (Submodule.Quotient.mk_eq_zero _).2 hf
  refine ⟨q a1, q a2, ?_, hX, hY, ?_⟩
  · have e := q0 _ hS
    rw [map_add, map_add, map_smul, map_smul, map_smul] at e
    have hA : g0 • q a0 ∈ S := by
      have : g0 • q a0 = 0 - g1 • q a1 - g2 • q a2 := by rw [← e]; abel
      rw [this]
      exact S.sub_mem (S.sub_mem S.zero_mem (S.smul_mem _ hX)) (S.smul_mem _ hY)
    have := S.smul_mem g0⁻¹ hA
    rwa [smul_smul, inv_mul_cancel₀ ne0, one_smul] at this
  · rcases typeII h0 h1 h2 h3 d01 d02 d03 d12 d13 d23 h36
      (Submodule.smul_mem _ g0 ha0) (nsm ne0 n0) (Submodule.smul_mem _ g1 ha1) (nsm ne1 n1)
      (Submodule.smul_mem _ g2 ha2) (nsm ne2 n2) hu nu hS with h | h
    · have e := q0 _ h
      rw [map_sub, map_add, map_smul, map_smul] at e
      have : q u = 0 - g1 • q a1 + g2 • q a2 := by rw [← e]; abel
      rw [this]
      exact S.add_mem (S.sub_mem S.zero_mem (S.smul_mem _ hX)) (S.smul_mem _ hY)
    · have e := q0 _ h
      rw [map_sub, map_add, map_neg, map_smul, map_smul] at e
      have : q u = g1 • q a1 - g2 • q a2 - 0 := by rw [← e]; abel
      rw [this]
      exact S.sub_mem (S.sub_mem (S.smul_mem _ hX) (S.smul_mem _ hY)) S.zero_mem

/-- A 4-net of `Π ∖ a` (order 12) with four special 3-subnets whose relations `t i` are
dependent modulo constants is of coherent type (types I and II; Lemma 6.1 for `p = 3`). -/
theorem coh_of_dep (h36 : Prop36) {κ : Fin 4 → P} (hκ : Function.Injective κ)
    (ha : ∀ i, pl.inc (κ i) a) {t : Fin 4 → L → ZMod 3}
    (ht : ∀ i, t i ∈ pl.rel a (ZMod 3) (sub3 κ i) ∧ t i ∉ pl.CC a (ZMod 3))
    (γ : Fin 4 → ZMod 3) (i0 : Fin 4) (hi0 : γ i0 ≠ 0)
    (hsum : (∑ k, γ k • t k) ∈ pl.CC a (ZMod 3)) : pl.CoherentType a (ZMod 3) t := by
  have hn : 1 ≤ 12 := by norm_num
  have d01 : κ 0 ≠ κ 1 := hκ.ne (by decide)
  have d02 : κ 0 ≠ κ 2 := hκ.ne (by decide)
  have d03 : κ 0 ≠ κ 3 := hκ.ne (by decide)
  have d12 : κ 1 ≠ κ 2 := hκ.ne (by decide)
  have d13 : κ 1 ≠ κ 3 := hκ.ne (by decide)
  have d23 : κ 2 ≠ κ 3 := hκ.ne (by decide)
  have r0 : t 0 ∈ pl.rel a (ZMod 3) {κ 1, κ 2, κ 3} := (ht 0).1
  have r1 : t 1 ∈ pl.rel a (ZMod 3) {κ 0, κ 2, κ 3} := (ht 1).1
  have r2 : t 2 ∈ pl.rel a (ZMod 3) {κ 0, κ 1, κ 3} := (ht 2).1
  have r3 : t 3 ∈ pl.rel a (ZMod 3) {κ 0, κ 1, κ 2} := (ht 3).1
  have hK : ∀ (K : Finset P), K ⊆ {κ 0, κ 1, κ 2, κ 3} → ∀ k ∈ K, pl.inc k a := by
    intro K hKs k hk
    have := hKs hk
    simp only [mem_insert, mem_singleton] at this
    rcases this with rfl | rfl | rfl | rfl <;> exact ha _
  have ht4 : ∀ i, t i ∈ pl.rel a (ZMod 3) {κ 0, κ 1, κ 2, κ 3} := by
    intro i
    fin_cases i
    · exact rel_mono (by intro x; simp only [mem_insert, mem_singleton]; tauto) r0
    · exact rel_mono (by intro x; simp only [mem_insert, mem_singleton]; tauto) r1
    · exact rel_mono (by intro x; simp only [mem_insert, mem_singleton]; tauto) r2
    · exact rel_mono (by intro x; simp only [mem_insert, mem_singleton]; tauto) r3
  -- `t i` vanishes on the class `κ i`
  have hz : ∀ i ℓ, pl.IsCls a (κ i) ℓ → t i ℓ = 0 := by
    intro i
    fin_cases i
    · exact fun ℓ hℓ => constOn_zero_of_not_mem (hK _ (by intro x; simp only [mem_insert, mem_singleton]; tauto))
        r0 (ha 0) (by simp [d01, d02, d03]) hℓ
    · exact fun ℓ hℓ => constOn_zero_of_not_mem (hK _ (by intro x; simp only [mem_insert, mem_singleton]; tauto))
        r1 (ha 1) (by simp [d01.symm, d12, d13]) hℓ
    · exact fun ℓ hℓ => constOn_zero_of_not_mem (hK _ (by intro x; simp only [mem_insert, mem_singleton]; tauto))
        r2 (ha 2) (by simp [d02.symm, d12.symm, d23]) hℓ
    · exact fun ℓ hℓ => constOn_zero_of_not_mem (hK _ (by intro x; simp only [mem_insert, mem_singleton]; tauto))
        r3 (ha 3) (by simp [d03.symm, d13.symm, d23.symm]) hℓ
  -- `t j` is not constant on the class `κ i`, `i ≠ j`
  have nc0 : ∀ k, k = κ 1 ∨ k = κ 2 ∨ k = κ 3 → ¬ pl.ConstOn a (ZMod 3) (t 0) k := fun k hk h =>
    (ht 0).2 (three_mem_CC hn (ha 1) (ha 2) (ha 3) d12 d13 d23 r0 hk h)
  have nc1 : ∀ k, k = κ 0 ∨ k = κ 2 ∨ k = κ 3 → ¬ pl.ConstOn a (ZMod 3) (t 1) k := fun k hk h =>
    (ht 1).2 (three_mem_CC hn (ha 0) (ha 2) (ha 3) d02 d03 d23 r1 hk h)
  have nc2 : ∀ k, k = κ 0 ∨ k = κ 1 ∨ k = κ 3 → ¬ pl.ConstOn a (ZMod 3) (t 2) k := fun k hk h =>
    (ht 2).2 (three_mem_CC hn (ha 0) (ha 1) (ha 3) d01 d03 d13 r2 hk h)
  have nc3 : ∀ k, k = κ 0 ∨ k = κ 1 ∨ k = κ 2 → ¬ pl.ConstOn a (ZMod 3) (t 3) k := fun k hk h =>
    (ht 3).2 (three_mem_CC hn (ha 0) (ha 1) (ha 2) d01 d02 d12 r3 hk h)
  have hnc : ∀ i j : Fin 4, i ≠ j → ¬ pl.ConstOn a (ZMod 3) (t j) (κ i) := by
    intro i j hij
    fin_cases j
    · exact nc0 _ (by fin_cases i <;> first | exact absurd rfl hij | simp)
    · exact nc1 _ (by fin_cases i <;> first | exact absurd rfl hij | simp)
    · exact nc2 _ (by fin_cases i <;> first | exact absurd rfl hij | simp)
    · exact nc3 _ (by fin_cases i <;> first | exact absurd rfl hij | simp)
  set q := (pl.CC a (ZMod 3)).mkQ with hq
  have q0 : ∀ f : L → ZMod 3, f ∈ pl.CC a (ZMod 3) → q f = 0 := fun f hf =>
    (Submodule.Quotient.mk_eq_zero _).2 hf
  have hγ' : γ 0 • t 0 + γ 1 • t 1 + γ 2 • t 2 + γ 3 • t 3 ∈ pl.CC a (ZMod 3) := by
    rw [Fin.sum_univ_four] at hsum; exact hsum
  -- a dependency with at most two non-zero coefficients is impossible
  have two_false : ∀ i j : Fin 4, i ≠ j → (∀ k, k ≠ i → k ≠ j → γ k = 0) → γ i ≠ 0 → False := by
    intro i j hij hk hi
    obtain ⟨d, hd⟩ := constOn_of_CC hsum hn (ha j)
    apply hnc j i hij.symm
    refine ⟨d / γ i, fun ℓ hℓ => ?_⟩
    have h1 := hd ℓ hℓ
    rw [Finset.sum_apply, Finset.sum_eq_single i] at h1
    · simp only [Pi.smul_apply, smul_eq_mul] at h1
      field_simp
      linear_combination h1
    · intro k _ hki
      by_cases hkj : k = j
      · subst hkj
        simp [hz k ℓ hℓ]
      · simp [hk k hki hkj]
    · intro h; exact absurd (Finset.mem_univ i) h
  have nsm : ∀ {g : ZMod 3} {f : L → ZMod 3}, g ≠ 0 → f ∉ pl.CC a (ZMod 3) →
      g • f ∉ pl.CC a (ZMod 3) := by
    intro g f hg hf h
    apply hf
    have := Submodule.smul_mem _ g⁻¹ h
    rwa [smul_smul, inv_mul_cancel₀ hg, one_smul] at this
  show finrank (ZMod 3) (Submodule.span (ZMod 3) (Set.range fun i => q (t i))) ≤ 2
  by_cases g0 : γ 0 = 0
  · by_cases g1 : γ 1 = 0
    · by_cases g2 : γ 2 = 0
      · by_cases g3 : γ 3 = 0
        · exfalso
          apply hi0
          fin_cases i0
          · exact g0
          · exact g1
          · exact g2
          · exact g3
        · exact (two_false 3 0 (by decide) (fun k h1 h2 => by
            fin_cases k <;> first | exact g0 | exact g1 | exact g2 | exact g3 | exact absurd rfl h1 | exact absurd rfl h2) g3).elim
      · by_cases g3 : γ 3 = 0
        · exact (two_false 2 0 (by decide) (fun k h1 h2 => by
            fin_cases k <;> first | exact g0 | exact g1 | exact g2 | exact g3 | exact absurd rfl h1 | exact absurd rfl h2) g2).elim
        · exact (two_false 2 3 (by decide) (fun k h1 h2 => by
            fin_cases k <;> first | exact g0 | exact g1 | exact g2 | exact g3 | exact absurd rfl h1 | exact absurd rfl h2) g2).elim
    · by_cases g2 : γ 2 = 0
      · by_cases g3 : γ 3 = 0
        · exact (two_false 1 0 (by decide) (fun k h1 h2 => by
            fin_cases k <;> first | exact g0 | exact g1 | exact g2 | exact g3 | exact absurd rfl h1 | exact absurd rfl h2) g1).elim
        · exact (two_false 1 3 (by decide) (fun k h1 h2 => by
            fin_cases k <;> first | exact g0 | exact g1 | exact g2 | exact g3 | exact absurd rfl h1 | exact absurd rfl h2) g1).elim
      · by_cases g3 : γ 3 = 0
        · exact (two_false 1 2 (by decide) (fun k h1 h2 => by
            fin_cases k <;> first | exact g0 | exact g1 | exact g2 | exact g3 | exact absurd rfl h1 | exact absurd rfl h2) g1).elim
        · -- type II, special class `κ 0`
          have hS : γ 1 • t 1 + γ 2 • t 2 + γ 3 • t 3 ∈ pl.CC a (ZMod 3) := by
            have := hγ'
            rw [g0, zero_smul, zero_add] at this
            exact this
          obtain ⟨x, y, m1, m2, m3, m0⟩ := coh_of_typeII h36 (ha 1) (ha 2) (ha 3) (ha 0)
            d12 d13 d01.symm d23 d02.symm d03.symm g1 g2 g3
            (by rw [perm3b]; exact r1) (ht 1).2
            (by rw [perm3b]; exact r2) (ht 2).2
            (by rw [perm3b]; exact r3) (ht 3).2
            r0 (ht 0).2 hS
          exact coh_of_span ⟨x, y, fun i => by
            fin_cases i <;> first | exact m0 | exact m1 | exact m2 | exact m3⟩
  · by_cases g1 : γ 1 = 0
    · by_cases g2 : γ 2 = 0
      · by_cases g3 : γ 3 = 0
        · exact (two_false 0 1 (by decide) (fun k h1 h2 => by
            fin_cases k <;> first | exact g0 | exact g1 | exact g2 | exact g3 | exact absurd rfl h1 | exact absurd rfl h2) g0).elim
        · exact (two_false 0 3 (by decide) (fun k h1 h2 => by
            fin_cases k <;> first | exact g0 | exact g1 | exact g2 | exact g3 | exact absurd rfl h1 | exact absurd rfl h2) g0).elim
      · by_cases g3 : γ 3 = 0
        · exact (two_false 0 2 (by decide) (fun k h1 h2 => by
            fin_cases k <;> first | exact g0 | exact g1 | exact g2 | exact g3 | exact absurd rfl h1 | exact absurd rfl h2) g0).elim
        · -- type II, special class `κ 1`
          have hS : γ 0 • t 0 + γ 2 • t 2 + γ 3 • t 3 ∈ pl.CC a (ZMod 3) := by
            have := hγ'
            rw [g1, zero_smul, add_zero] at this
            exact this
          obtain ⟨x, y, m0, m2, m3, m1⟩ := coh_of_typeII h36 (ha 0) (ha 2) (ha 3) (ha 1)
            d02 d03 d01 d23 d12.symm d13.symm g0 g2 g3
            (by rw [perm3b]; exact r0) (ht 0).2
            (by rw [perm3a]; exact r2) (ht 2).2
            (by rw [perm3a]; exact r3) (ht 3).2
            r1 (ht 1).2 hS
          exact coh_of_span ⟨x, y, fun i => by
            fin_cases i <;> first | exact m0 | exact m1 | exact m2 | exact m3⟩
    · by_cases g2 : γ 2 = 0
      · by_cases g3 : γ 3 = 0
        · exact (two_false 0 1 (by decide) (fun k h1 h2 => by
            fin_cases k <;> first | exact g0 | exact g1 | exact g2 | exact g3 | exact absurd rfl h1 | exact absurd rfl h2) g0).elim
        · -- type II, special class `κ 2`
          have hS : γ 0 • t 0 + γ 1 • t 1 + γ 3 • t 3 ∈ pl.CC a (ZMod 3) := by
            have := hγ'
            rw [g2, zero_smul, add_zero] at this
            exact this
          obtain ⟨x, y, m0, m1, m3, m2⟩ := coh_of_typeII h36 (ha 0) (ha 1) (ha 3) (ha 2)
            d01 d03 d02 d13 d12 d23.symm g0 g1 g3
            (by rw [perm3a]; exact r0) (ht 0).2
            (by rw [perm3a]; exact r1) (ht 1).2
            r3 (ht 3).2 r2 (ht 2).2 hS
          exact coh_of_span ⟨x, y, fun i => by
            fin_cases i <;> first | exact m0 | exact m1 | exact m2 | exact m3⟩
      · by_cases g3 : γ 3 = 0
        · -- type II, special class `κ 3`
          have hS : γ 0 • t 0 + γ 1 • t 1 + γ 2 • t 2 ∈ pl.CC a (ZMod 3) := by
            have := hγ'
            rw [g3, zero_smul, add_zero] at this
            exact this
          obtain ⟨x, y, m0, m1, m2, m3⟩ := coh_of_typeII h36 (ha 0) (ha 1) (ha 2) (ha 3)
            d01 d02 d03 d12 d13 d23 g0 g1 g2 r0 (ht 0).2 r1 (ht 1).2 r2 (ht 2).2 r3 (ht 3).2 hS
          exact coh_of_span ⟨x, y, fun i => by
            fin_cases i <;> first | exact m0 | exact m1 | exact m2 | exact m3⟩
        · -- type I
          exact (typeI_false (ha 0) (ha 1) (ha 2) (ha 3) d01 d02 d03 d12 d13 d23
            (Submodule.smul_mem _ (γ 0) r0) (nsm g0 (ht 0).2)
            (Submodule.smul_mem _ (γ 1) r1) (nsm g1 (ht 1).2)
            (Submodule.smul_mem _ (γ 2) r2) (nsm g2 (ht 2).2)
            (Submodule.smul_mem _ (γ 3) r3) (nsm g3 (ht 3).2) hγ').elim


/-- **Lemma X for order 12**, given Proposition 3.6. -/
theorem lemmaX_12_of (h36 : Prop36) : pl.LemmaXHyp a (ZMod 3) := by
  intro κ hκ ha hdim t ht
  have hn : 1 ≤ 12 := by norm_num
  have d01 : κ 0 ≠ κ 1 := hκ.ne (by decide)
  have d02 : κ 0 ≠ κ 2 := hκ.ne (by decide)
  have d03 : κ 0 ≠ κ 3 := hκ.ne (by decide)
  have d12 : κ 1 ≠ κ 2 := hκ.ne (by decide)
  have d13 : κ 1 ≠ κ 3 := hκ.ne (by decide)
  have d23 : κ 2 ≠ κ 3 := hκ.ne (by decide)
  have r0 : t 0 ∈ pl.rel a (ZMod 3) {κ 1, κ 2, κ 3} := (ht 0).1
  have r1 : t 1 ∈ pl.rel a (ZMod 3) {κ 0, κ 2, κ 3} := (ht 1).1
  have r2 : t 2 ∈ pl.rel a (ZMod 3) {κ 0, κ 1, κ 3} := (ht 2).1
  have r3 : t 3 ∈ pl.rel a (ZMod 3) {κ 0, κ 1, κ 2} := (ht 3).1
  have hK : ∀ (K : Finset P), K ⊆ {κ 0, κ 1, κ 2, κ 3} → ∀ k ∈ K, pl.inc k a := by
    intro K hKs k hk
    have := hKs hk
    simp only [mem_insert, mem_singleton] at this
    rcases this with rfl | rfl | rfl | rfl <;> exact ha _
  have ht4 : ∀ i, t i ∈ pl.rel a (ZMod 3) {κ 0, κ 1, κ 2, κ 3} := by
    intro i
    fin_cases i
    · exact rel_mono (by intro x; simp only [mem_insert, mem_singleton]; tauto) r0
    · exact rel_mono (by intro x; simp only [mem_insert, mem_singleton]; tauto) r1
    · exact rel_mono (by intro x; simp only [mem_insert, mem_singleton]; tauto) r2
    · exact rel_mono (by intro x; simp only [mem_insert, mem_singleton]; tauto) r3
  -- `t i` vanishes on the class `κ i`
  have hz : ∀ i ℓ, pl.IsCls a (κ i) ℓ → t i ℓ = 0 := by
    intro i
    fin_cases i
    · exact fun ℓ hℓ => constOn_zero_of_not_mem (hK _ (by intro x; simp only [mem_insert, mem_singleton]; tauto))
        r0 (ha 0) (by simp [d01, d02, d03]) hℓ
    · exact fun ℓ hℓ => constOn_zero_of_not_mem (hK _ (by intro x; simp only [mem_insert, mem_singleton]; tauto))
        r1 (ha 1) (by simp [d01.symm, d12, d13]) hℓ
    · exact fun ℓ hℓ => constOn_zero_of_not_mem (hK _ (by intro x; simp only [mem_insert, mem_singleton]; tauto))
        r2 (ha 2) (by simp [d02.symm, d12.symm, d23]) hℓ
    · exact fun ℓ hℓ => constOn_zero_of_not_mem (hK _ (by intro x; simp only [mem_insert, mem_singleton]; tauto))
        r3 (ha 3) (by simp [d03.symm, d13.symm, d23.symm]) hℓ
  -- `t j` is not constant on the class `κ i`, `i ≠ j`
  have nc0 : ∀ k, k = κ 1 ∨ k = κ 2 ∨ k = κ 3 → ¬ pl.ConstOn a (ZMod 3) (t 0) k := fun k hk h =>
    (ht 0).2 (three_mem_CC hn (ha 1) (ha 2) (ha 3) d12 d13 d23 r0 hk h)
  have nc1 : ∀ k, k = κ 0 ∨ k = κ 2 ∨ k = κ 3 → ¬ pl.ConstOn a (ZMod 3) (t 1) k := fun k hk h =>
    (ht 1).2 (three_mem_CC hn (ha 0) (ha 2) (ha 3) d02 d03 d23 r1 hk h)
  have nc2 : ∀ k, k = κ 0 ∨ k = κ 1 ∨ k = κ 3 → ¬ pl.ConstOn a (ZMod 3) (t 2) k := fun k hk h =>
    (ht 2).2 (three_mem_CC hn (ha 0) (ha 1) (ha 3) d01 d03 d13 r2 hk h)
  have nc3 : ∀ k, k = κ 0 ∨ k = κ 1 ∨ k = κ 2 → ¬ pl.ConstOn a (ZMod 3) (t 3) k := fun k hk h =>
    (ht 3).2 (three_mem_CC hn (ha 0) (ha 1) (ha 2) d01 d02 d12 r3 hk h)
  have hnc : ∀ i j : Fin 4, i ≠ j → ¬ pl.ConstOn a (ZMod 3) (t j) (κ i) := by
    intro i j hij
    fin_cases j
    · exact nc0 _ (by fin_cases i <;> first | exact absurd rfl hij | simp)
    · exact nc1 _ (by fin_cases i <;> first | exact absurd rfl hij | simp)
    · exact nc2 _ (by fin_cases i <;> first | exact absurd rfl hij | simp)
    · exact nc3 _ (by fin_cases i <;> first | exact absurd rfl hij | simp)
  set q := (pl.CC a (ZMod 3)).mkQ with hq
  have q0 : ∀ f : L → ZMod 3, f ∈ pl.CC a (ZMod 3) → q f = 0 := fun f hf =>
    (Submodule.Quotient.mk_eq_zero _).2 hf
  -- the four `t i` are dependent modulo constants
  have hdep : ¬ LinearIndependent (ZMod 3) (fun i => q (t i)) := by
    intro hli
    obtain ⟨cs, hcs⟩ : ∃ cs : Fin 3 → (L → ZMod 3), ∀ j, cs j = pl.cst a (κ 0) (κ j.succ) :=
      ⟨_, fun _ => rfl⟩
    have hcs_rel : ∀ j, cs j ∈ pl.rel a (ZMod 3) {κ 0, κ 1, κ 2, κ 3} := by
      intro j
      rw [hcs]
      refine rel_mono ?_ (cst_mem_rel (ha 0) (ha j.succ) (hκ.ne (Fin.succ_ne_zero j).symm))
      intro x hx
      simp only [mem_insert, mem_singleton] at hx ⊢
      rcases hx with rfl | rfl
      · exact Or.inl rfl
      · fin_cases j <;> simp
    have hcs_CC : ∀ j, cs j ∈ pl.CC a (ZMod 3) := fun j => by
      rw [hcs]; exact cst_mem_CC (ha 0) (ha j.succ)
    obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ((Fin 4 → ZMod 3) × (Fin 3 → ZMod 3)) →ₗ[ZMod 3] (L → ZMod 3),
        ∀ x y, Ψ (x, y) = ∑ i, x i • t i + ∑ j, y j • cs j :=
      ⟨(Fintype.linearCombination (ZMod 3) t).coprod (Fintype.linearCombination (ZMod 3) cs),
        fun x y => by simp [Fintype.linearCombination_apply]⟩
    have hrange : LinearMap.range Ψ ≤ pl.rel a (ZMod 3) {κ 0, κ 1, κ 2, κ 3} := by
      rintro _ ⟨⟨x, y⟩, rfl⟩
      rw [hΨ]
      exact Submodule.add_mem _
        (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (ht4 i))
        (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hcs_rel j))
    have hinj : Function.Injective Ψ := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      rintro ⟨x, y⟩ h0
      rw [hΨ] at h0
      have hx : x = 0 := by
        have h1 := congrArg q h0
        rw [map_add, map_sum, map_sum, map_zero] at h1
        simp only [map_smul, q0 _ (hcs_CC _), smul_zero, Finset.sum_const_zero, add_zero] at h1
        funext i
        exact Fintype.linearIndependent_iff.1 hli x h1 i
      have hy : y = 0 := by
        funext j
        obtain ⟨ℓ, hℓ⟩ := exists_cls (pl := pl) (a := a) hn (κ j.succ)
        have e : ∀ j', cs j' ℓ = if j' = j then 1 else 0 := by
          intro j'
          rw [hcs, cst_apply (ha j.succ) (ha 0) (ha j'.succ) hℓ]
          have h1 : (κ j'.succ = κ j.succ) ↔ j' = j := by rw [hκ.eq_iff, Fin.succ_inj]
          have h2 : ¬ (κ 0 = κ j.succ) := fun h => (Fin.succ_ne_zero j) (hκ h).symm
          simp only [h1, h2, if_false]
        have h1 := congrFun h0 ℓ
        rw [hx] at h1
        simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, e, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, if_true] at h1
        exact h1
      rw [hx, hy]; rfl
    have h7 := LinearMap.finrank_range_of_inj hinj
    have h6 := Submodule.finrank_mono hrange
    rw [hdim] at h6
    have h77 : finrank (ZMod 3) ((Fin 4 → ZMod 3) × (Fin 3 → ZMod 3)) = 7 := by simp
    omega
  obtain ⟨γ, hγ, i0, hi0⟩ := Fintype.not_linearIndependent_iff.1 hdep
  have hsum : (∑ k, γ k • t k) ∈ pl.CC a (ZMod 3) := by
    have : q (∑ k, γ k • t k) = 0 := by rw [map_sum, ← hγ]; simp only [map_smul]
    exact (Submodule.Quotient.mk_eq_zero _).1 this
  exact coh_of_dep h36 hκ ha ht γ i0 hi0 hsum

/-- **Lemma X for order 12** (`p = 3`): in `Π ∖ a`, a 4-net whose four 3-subnets are special over
`F_3` and whose relation space has dimension 6 is of coherent type. -/
theorem lemmaX_12 : pl.LemmaXHyp a (ZMod 3) := lemmaX_12_of prop36

/-- **Theorem A for order 12**: a projective plane of order 12 does not satisfy Moorhouse's
Hypothesis M(12, 3) for the nets of `Π ∖ a`. No further hypothesis. -/
theorem theoremA_12_final (hM : pl.HypM a (ZMod 3)) : False :=
  theoremA_12 hM lemmaX_12

end ProjectivePlane

end MC
