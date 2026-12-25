import MC.TabGen

/-!
# Homometry of the `G_i`

If `h_i = μ + p G_i` with a common `μ` satisfy the convolution identities, then the `G_i` have the
same autocorrelation (`homG`), and `∑_i ∑_u u G_i(u) = 0` in `F_p`.
-/

open Finset

namespace MC

namespace TabGen

variable {p : ℕ} [hpf : Fact p.Prime]

/-! ## Homometry and the first moment, for a common `μ` -/

lemma small_ne {k : ℕ} (hk0 : 0 < k) (hk : k < p) : (k : ZMod p) ≠ 0 := by
  intro h
  have := (ZMod.natCast_eq_zero_iff k p).1 h
  have := Nat.le_of_dvd hk0 this
  omega

theorem homG {μ ν : ℕ} (hp : 4 < p) (hμν : μ + ν = 4) (hν : 1 ≤ ν) {h : Fin 4 → ZMod p → ℤ}
    {G : Fin 4 → ZMod p → ℕ} (hG : ∀ i u, h i u = μ + p * G i u) (hs : ∀ i, ∑ u, G i u = ν)
    (hc : ConvH h) :
    (∀ i d, CycP.corr (fun u => (G i u : ℤ)) d = CycP.corr (fun u => (G 0 u : ℤ)) d) ∧
      ∑ i, ∑ u, u * ((G i u : ℤ) : ZMod p) = 0 := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hpf.out.ne_zero
  set g : Fin 4 → ZMod p → ℤ := fun i u => (G i u : ℤ) with hg
  have hh : ∀ i, h i = fun u => (μ : ℤ) + p * g i u := fun i => funext (fun u => hG i u)
  have sg : ∀ i, ∑ u, g i u = ν := fun i => by simp only [hg]; exact_mod_cast hs i
  have nc : ∀ i, ¬ ∀ s, h i s = h i 0 := by
    intro i hcst
    have hc' : ∀ s, G i s = G i 0 := fun s => by
      have := hcst s; rw [hG, hG] at this
      have : (p : ℤ) * G i s = p * G i 0 := by linarith
      exact_mod_cast mul_left_cancel₀ hp0 this
    have e := hs i
    rw [Finset.sum_congr rfl (fun s _ => hc' s), Finset.sum_const, Finset.card_univ, ZMod.card,
      smul_eq_mul] at e
    rcases Nat.eq_zero_or_pos (G i 0) with h0 | h0
    · rw [h0] at e; omega
    · nlinarith
  have e2 : ∀ i d, CycP.corr (g i) d - CycP.corr (g i) 0 = CycP.corr (g 0) d - CycP.corr (g 0) 0 := by
    intro i d
    have e1 := CycP.homometric h nc hc i 0 d
    rw [hh i, hh 0, corr_aff, corr_aff, corr_aff, corr_aff, sg, sg] at e1
    have : (p : ℤ) ^ 2 * (CycP.corr (g i) d - CycP.corr (g i) 0 -
        (CycP.corr (g 0) d - CycP.corr (g 0) 0)) = 0 := by linear_combination e1
    linarith [(mul_eq_zero.1 this).resolve_left (pow_ne_zero 2 hp0)]
  refine ⟨fun i d => ?_, ?_⟩
  · have s := Finset.sum_congr rfl (fun d (_ : d ∈ (univ : Finset (ZMod p))) => e2 i d)
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, DegP.sum_corr, DegP.sum_corr, sg, sg,
      Finset.sum_const, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
      nsmul_eq_mul] at s
    have : (p : ℤ) * CycP.corr (g i) 0 = p * CycP.corr (g 0) 0 := by linarith
    have := mul_left_cancel₀ hp0 this
    linarith [e2 i d]
  · have conv01 : ∀ s, CycP.conv (g 0) (g 1) s = CycP.conv (g 2) (g 3) (-s) := by
      intro s
      have e := hc 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s
      rw [hh 0, hh 1, hh 2, hh 3, conv_aff, conv_aff, sg, sg, sg, sg] at e
      have : (p : ℤ) ^ 2 * (CycP.conv (g 0) (g 1) s - CycP.conv (g 2) (g 3) (-s)) = 0 := by
        linear_combination e
      linarith [(mul_eq_zero.1 this).resolve_left (pow_ne_zero 2 hp0)]
    have L := conv_mom (g 0) (g 1)
    have R := conv_mom (g 2) (g 3)
    have neg : ∑ s, s * ((CycP.conv (g 2) (g 3) (-s) : ℤ) : ZMod p) =
        -∑ s, s * ((CycP.conv (g 2) (g 3) s : ℤ) : ZMod p) := by
      rw [← Finset.sum_neg_distrib]
      exact (Equiv.sum_comp (Equiv.neg (ZMod p)) _).symm.trans
        (Finset.sum_congr rfl (fun s _ => by simp))
    rw [Finset.sum_congr rfl (fun s _ => by rw [conv01 s]), neg, R, sg, sg, sg, sg] at L
    push_cast at L
    have hν0 : (ν : ZMod p) ≠ 0 := small_ne (by omega) (by omega)
    rw [Fin.sum_univ_four]
    have : (ν : ZMod p) * (∑ u, u * ((g 0 u : ℤ) : ZMod p) + ∑ u, u * ((g 1 u : ℤ) : ZMod p) +
        ∑ u, u * ((g 2 u : ℤ) : ZMod p) + ∑ u, u * ((g 3 u : ℤ) : ZMod p)) = 0 := by
      linear_combination -L
    exact (mul_eq_zero.1 this).resolve_left hν0

end TabGen

end MC
