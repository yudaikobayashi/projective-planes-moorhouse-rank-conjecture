import MC.Range

/-! # `FP e` for `p ≥ 137`: pigeonhole -/

open Finset

namespace MC.RangeTab

open MC.Range

variable {p : ℕ} [hpf : Fact p.Prime]

/-- `r ≠ 0` with all circular distances of `r e` below `p/4`. -/
lemma pigeon (hp : 137 ≤ p) (e : Fin 4 → ZMod p) :
    ∃ r : ZMod p, r ≠ 0 ∧ ∀ j k, 4 * |(r * (e k - e j)).valMinAbs| < p := by
  classical
  obtain ⟨W, hW⟩ : ∃ W, W = (p - 1) / 8 := ⟨_, rfl⟩
  have w1 : 17 ≤ W := by omega
  have w2 : 8 * W < p := by omega
  have w3 : p ≤ 8 * W + 8 := by omega
  set A : Finset (Fin 4 → ℕ) := Fintype.piFinset (fun _ => range (W + 1)) with hA
  set B : Finset (Fin 4 → ℕ) := Fintype.piFinset (fun _ => Icc 1 W) with hB
  have cA : A.card = (W + 1) ^ 4 := by simp [hA, Fintype.card_piFinset]
  have cB : B.card = W ^ 4 := by simp [hB, Fintype.card_piFinset]
  have cK : p ^ 2 < (A \ B).card := by
    have h1 := Finset.le_card_sdiff B A
    rw [cA, cB] at h1
    have h2 : p ^ 2 ≤ (8 * W + 8) ^ 2 := Nat.pow_le_pow_left w3 2
    have h3 : (8 * W + 8) ^ 2 + W ^ 4 < (W + 1) ^ 4 := by nlinarith [mul_le_mul w1 (le_refl (W * W)) (by positivity) (by positivity)]
    omega
  set Φ : ZMod p × (Fin 4 → ℕ) → (Fin 3 → ZMod p) := fun q i =>
    ((q.2 i.succ : ZMod p) - q.2 0) + q.1 * (e i.succ - e 0) with hΦ
  obtain ⟨⟨t, y⟩, hy, ⟨t', y'⟩, hy', hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := (univ : Finset (ZMod p)) ×ˢ (A \ B)) (t := (univ : Finset (Fin 3 → ZMod p))) (f := Φ)
    (by
      rw [Finset.card_product, Finset.card_univ, Finset.card_univ, Fintype.card_fun, ZMod.card,
        Fintype.card_fin]
      calc p ^ 3 = p * p ^ 2 := by ring
        _ < p * (A \ B).card := Nat.mul_lt_mul_of_pos_left cK hpf.out.pos)
    (fun _ _ => by simp)
  have eqj : ∀ j, ((y j : ZMod p) - y 0) + t * (e j - e 0) =
      ((y' j : ZMod p) - y' 0) + t' * (e j - e 0) := by
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · ring
    · exact congrFun heq i
  have K : ∀ y : Fin 4 → ℕ, y ∈ A \ B → (∀ j, y j ≤ W) ∧ ∃ j, y j = 0 := by
    intro y hy
    rw [Finset.mem_sdiff, hA, hB, Fintype.mem_piFinset, Fintype.mem_piFinset] at hy
    refine ⟨fun j => by have := hy.1 j; rw [Finset.mem_range] at this; omega, ?_⟩
    by_contra hc
    push Not at hc
    apply hy.2
    intro j
    have := hy.1 j; have := hc j
    rw [Finset.mem_range] at *; rw [Finset.mem_Icc]; omega
  obtain ⟨b1, j1, z1⟩ := K y (Finset.mem_product.1 hy).2
  obtain ⟨b2, j2, z2⟩ := K y' (Finset.mem_product.1 hy').2
  have V : ∀ j k, ((t - t') * (e k - e j)).valMinAbs =
      ((y' k : ℤ) - y k) - ((y' j : ℤ) - y j) := by
    intro j k
    rw [ZMod.valMinAbs_spec]
    have := b1 j; have := b1 k; have := b2 j; have := b2 k
    refine ⟨?_, ?_, ?_⟩
    · push_cast; linear_combination eqj k - eqj j
    · omega
    · omega
  refine ⟨t - t', ?_, ?_⟩
  · intro h0
    have V0 : ∀ j k, ((y' k : ℤ) - y k) - ((y' j : ℤ) - y j) = 0 := by
      intro j k; rw [← V, h0]; simp
    apply hne
    have h1 := V0 j1 j2
    have : y = y' := by
      funext j
      have := V0 j j1; have := V0 j j2
      omega
    exact Prod.ext (sub_eq_zero.1 h0) this
  · intro j k
    rw [V]
    have := b1 j; have := b1 k; have := b2 j; have := b2 k
    have : |((y' k : ℤ) - y k) - ((y' j : ℤ) - y j)| ≤ 2 * W := by rw [abs_le]; constructor <;> omega
    omega

theorem FP_large (hp : 137 ≤ p) {e : Fin 4 → ZMod p} (h01 : e 0 ≠ e 1) : FP e := by
  obtain ⟨r, r0, hr⟩ := pigeon hp e
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hpf.out.pos
  refine ⟨r, 0, Or.inr ⟨rfl, hr⟩, ?_, fun e' he => lift_of (by omega) ?_ he⟩
  · intro y hy
    have h1 : 0 < Q2 r e := by
      unfold Q2
      have nn : ∀ j k, 0 ≤ (r * (e k - e j)).valMinAbs ^ 2 := fun j k => sq_nonneg _
      have h2 : 0 < (r * (e 1 - e 0)).valMinAbs ^ 2 := by
        apply sq_pos_of_ne_zero
        rw [Ne, ZMod.valMinAbs_eq_zero]
        exact mul_ne_zero r0 (sub_ne_zero.2 h01.symm)
      calc 0 < (r * (e 1 - e 0)).valMinAbs ^ 2 := h2
        _ ≤ ∑ k, (r * (e k - e 0)).valMinAbs ^ 2 :=
          Finset.single_le_sum (f := fun k => (r * (e k - e 0)).valMinAbs ^ 2)
            (fun k _ => nn 0 k) (mem_univ 1)
        _ ≤ _ := Finset.single_le_sum (f := fun j => ∑ k, (r * (e k - e j)).valMinAbs ^ 2)
            (fun j _ => Finset.sum_nonneg fun k _ => nn j k) (mem_univ 0)
    nlinarith [sq_nonneg y]
  · intro j1 k1 j2 k2 j3 k3 h
    have := hr j1 k1; have := hr j2 k2; have := hr j3 k3
    linarith

end MC.RangeTab
