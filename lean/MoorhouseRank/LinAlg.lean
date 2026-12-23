import Mathlib

/-!
# A group fixing a hyperplane of `R` pointwise fixes `R`

Let a finite group `H` act linearly on `V` (on the right: `ρ (g * h) = ρ h ∘ ρ g`), preserving a
subspace `R` and fixing pointwise a subspace `T ≤ R` of codimension `≤ 1` in `R`. If every
homomorphism `H → Kˣ` is trivial and `|H|` is invertible in `K`, then `H` fixes `R` pointwise.
(This is the representation-theoretic step in the proof of Proposition 11.1.)
-/

open Module

namespace MoorhouseRank

variable {K V H : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [Group H] [Fintype H]

theorem fixed_of_finrank_le_succ (ρ : H → V →ₗ[K] V) (hone : ∀ v, ρ 1 v = v)
    (hmul : ∀ g h v, ρ (g * h) v = ρ h (ρ g v)) (R T : Submodule K V) (hTR : T ≤ R)
    (hdim : finrank K R ≤ finrank K T + 1) (hR : ∀ h, ∀ v ∈ R, ρ h v ∈ R)
    (hT : ∀ h, ∀ v ∈ T, ρ h v = v) (hchar : ∀ χ : H →* Kˣ, χ = 1)
    (hcard : (Fintype.card H : K) ≠ 0) : ∀ h, ∀ v ∈ R, ρ h v = v := by
  by_cases hRT : R ≤ T
  · intro h v hv; exact hT h v (hRT hv)
  obtain ⟨v, hvR, hvT⟩ := IsConcreteLE.not_le_iff_exists.1 hRT
  have hv0 : v ≠ 0 := fun h => hvT (h ▸ T.zero_mem)
  have hinf : T ⊓ K ∙ v = ⊥ := by
    rw [eq_bot_iff]
    intro w hw
    obtain ⟨hwT, hwv⟩ := Submodule.mem_inf.1 hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hwv
    by_cases hc : c = 0
    · simp [hc]
    · exfalso
      apply hvT
      have := T.smul_mem c⁻¹ hwT
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
  have hsup : T ⊔ K ∙ v = R := by
    apply Submodule.eq_of_le_of_finrank_le
      (sup_le hTR ((Submodule.span_singleton_le_iff_mem _ _).2 hvR))
    have := Submodule.finrank_sup_add_finrank_inf_eq T (K ∙ v)
    rw [hinf, finrank_bot, finrank_span_singleton hv0] at this
    omega
  have hdec : ∀ w ∈ R, ∃ t ∈ T, ∃ c : K, w = t + c • v := by
    intro w hw
    rw [← hsup] at hw
    obtain ⟨t, ht, u, hu, rfl⟩ := Submodule.mem_sup.1 hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hu
    exact ⟨t, ht, c, rfl⟩
  have huniq : ∀ t ∈ T, ∀ t' ∈ T, ∀ c c' : K, t + c • v = t' + c' • v → c = c' := by
    intro t ht t' ht' c c' h
    by_contra hcc
    have e : (c - c') • v = t' - t := by
      rw [sub_smul]
      rw [← sub_eq_zero] at h ⊢
      rw [← h]
      abel
    apply hvT
    have := T.smul_mem (c - c')⁻¹ (T.sub_mem ht' ht)
    rwa [← e, smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hcc), one_smul] at this
  choose t ht c hc using fun h => hdec (ρ h v) (hR h v hvR)
  have hmulc : ∀ g h, c (g * h) = c g * c h := by
    intro g h
    have e : ρ (g * h) v = (t g + c g • t h) + (c g * c h) • v := by
      rw [hmul, hc g, map_add, map_smul, hT h _ (ht g), hc h, smul_add, smul_smul]
      abel
    rw [hc (g * h)] at e
    exact huniq _ (ht _) _ (T.add_mem (ht g) (T.smul_mem _ (ht h))) _ _ e
  have hone_c : c 1 = 1 := by
    have e : ρ 1 v = 0 + (1 : K) • v := by rw [hone, zero_add, one_smul]
    rw [hc 1] at e
    exact huniq _ (ht _) _ T.zero_mem _ _ e
  let ψ : H →* K := { toFun := c, map_one' := hone_c, map_mul' := hmulc }
  have hc1 : ∀ h, c h = 1 := by
    intro h
    have := congrArg (fun χ : H →* Kˣ => (χ h : K)) (hchar ψ.toHomUnits)
    simpa [ψ] using this
  -- `d h = ρ h v - v ∈ T` is additive in `h`, hence zero
  have hd : ∀ h, ρ h v = v + t h := by
    intro h; rw [hc h, hc1 h, one_smul, add_comm]
  have hdadd : ∀ g h, t (g * h) = t h + t g := by
    intro g h
    have e := hd (g * h)
    rw [hmul, hd g, map_add, hT h _ (ht g), hd h] at e
    have : v + (t h + t g) = v + t (g * h) := by rw [← e]; abel
    exact (add_left_cancel this).symm
  have hpow : ∀ h, ∀ k : ℕ, t (h ^ k) = k • t h := by
    intro h k
    induction k with
    | zero =>
      have e := hd 1
      rw [hone] at e
      simpa using (add_eq_left.1 e.symm)
    | succ k ih => rw [pow_succ, hdadd, ih, succ_nsmul, add_comm]
  have ht0 : ∀ h, t h = 0 := by
    intro h
    have e := hpow h (Fintype.card H)
    rw [pow_card_eq_one] at e
    have e1 : t 1 = 0 := by
      have e := hd 1
      rw [hone] at e
      simpa using (add_eq_left.1 e.symm)
    rw [e1, ← Nat.cast_smul_eq_nsmul K] at e
    exact (smul_eq_zero.1 e.symm).resolve_left hcard
  have hfixv : ∀ h, ρ h v = v := fun h => by rw [hd, ht0, add_zero]
  intro h w hw
  obtain ⟨s, hs, b, rfl⟩ := hdec w hw
  rw [map_add, map_smul, hT h s hs, hfixv]

end MoorhouseRank
