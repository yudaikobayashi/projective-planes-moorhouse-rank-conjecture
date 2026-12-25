import MC.RangeDec
import MC.RangeLarge
import MC.Order4p

/-!
# Theorems A and C for every order `4p`, no further hypotheses

For `p ≥ 17` a word of the coordinate plane `δ_l = 0` has components `μ + p G_i` with a common `μ`
(`word_type`). With `ν = 4 − μ`:

* `ν = 1`: shape IV, excluded by the count of §8.4 (5)(6) (`shapeIV_false`);
* `ν = 2`: excluded by `TabGen.tabKill2`;
* `ν = 3`: excluded by `k ν = 4`, §8.4 (2): `k ν ≡ 4 (mod p)` (integrality) and
  `k ν (p − ν) ≤ 16 (p − 1)` (`pars`, Parseval and `N ≤ 4`);
* `ν = 4`: structure (*); all components are constant by the range argument (`Range.star_false`).
-/

open Finset
open scoped Classical

namespace MC

theorem Range.FP_all {p : ℕ} [hpf : Fact p.Prime] (hp : 17 ≤ p) {e : Fin 4 → ZMod p}
    (h01 : e 0 ≠ e 1) : Range.FP e := by
  by_cases hl : 137 ≤ p
  · exact RangeTab.FP_large hl h01
  have hpr := hpf.out
  have hlt : p < 137 := by omega
  refine RangeTab.FP_of_tab (by omega) ?_ h01
  have hcs : p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 ∨ p = 31 ∨ p = 37 ∨ p = 41 ∨ p = 43 ∨ p = 47 ∨ p = 53 ∨ p = 59 ∨ p = 61 ∨ p = 67 ∨ p = 71 ∨ p = 73 ∨ p = 79 ∨ p = 83 ∨ p = 89 ∨ p = 97 ∨ p = 101 ∨ p = 103 ∨ p = 107 ∨ p = 109 ∨ p = 113 ∨ p = 127 ∨ p = 131 := by
    clear h01
    revert hpr
    clear hpf hl
    interval_cases p <;> first | (intro _; omega) | (intro h; exfalso; revert h; norm_num; done)
  rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact RangeTab.tab17
  · exact RangeTab.tab19
  · exact RangeTab.tab23
  · exact RangeTab.tab29
  · exact RangeTab.tab31
  · exact RangeTab.tab37
  · exact RangeTab.tab41
  · exact RangeTab.tab43
  · exact RangeTab.tab47
  · exact RangeTab.tab53
  · exact RangeTab.tab59
  · exact RangeTab.tab61
  · exact RangeTab.tab67
  · exact RangeTab.tab71
  · exact RangeTab.tab73
  · exact RangeTab.tab79
  · exact RangeTab.tab83
  · exact RangeTab.tab89
  · exact RangeTab.tab97
  · exact RangeTab.tab101
  · exact RangeTab.tab103
  · exact RangeTab.tab107
  · exact RangeTab.tab109
  · exact RangeTab.tab113
  · exact RangeTab.tab127
  · exact RangeTab.tab131

namespace ProjectivePlane

variable {P L : Type*} [Fintype P] [Fintype L] {p : ℕ} [hpf : Fact p.Prime]

/-! ## §8.4 (2): Parseval -/

lemma dbl {a b : ZMod p → ℤ} {s s' : ZMod p} (hs : s ≠ s') (ha : ∑ z, a z = 0) :
    ∑ y, ∑ x, a (x + s * y) * b (x + s' * y) = 0 := by
  have h1 : ∀ y, ∑ x, a (x + s * y) * b (x + s' * y) = ∑ x, a (x + (s - s') * y) * b x := by
    intro y
    rw [← Equiv.sum_comp (Equiv.addRight (s' * y)) (fun x => a (x + (s - s') * y) * b x)]
    apply Finset.sum_congr rfl; intro x _
    simp only [Equiv.coe_addRight]
    congr 2; ring
  rw [Finset.sum_congr rfl (fun y _ => h1 y), Finset.sum_comm]
  apply Finset.sum_eq_zero; intro x _
  rw [← Finset.sum_mul]
  have h2 : ∑ y, a (x + (s - s') * y) = 0 := by
    rw [← ha]
    exact Equiv.sum_comp ((Equiv.mulLeft₀ (s - s') (sub_ne_zero.2 hs)).trans (Equiv.addLeft x)) a
  rw [h2, zero_mul]

lemma shift_sum (a : ZMod p → ℤ) (c : ZMod p) : ∑ x, a (x + c) = ∑ x, a x :=
  Equiv.sum_comp (Equiv.addRight c) a

lemma pars {pl : ProjectivePlane P L (4 * p)} {a : L} {c : P} (hc : pl.inc c a) {f g : L → ZMod p}
    (hg : pl.Balp a c g) :
    ∑ s ∈ pl.Aset a c f g, ∑ z, (pl.cz a c (fun ℓ => f ℓ + s * g ℓ) z - 4) ^ 2 ≤
      16 * (p : ℤ) * (p - 1) := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hpf.out.pos
  set A := pl.Aset a c f g with hA
  set H : ZMod p → ZMod p → ℤ := fun s z => pl.cz a c (fun ℓ => f ℓ + s * g ℓ) z - 4 with hH
  have H0 : ∀ s, ∑ z, H s z = 0 := by
    intro s
    simp only [hH, Finset.sum_sub_distrib, cz_sum hc, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul]
    push_cast; ring
  set F : ZMod p → ZMod p → ℤ := fun y x => ∑ s ∈ A, H s (x + s * y) with hF
  have eF : ∀ x y, F y x + 4 = p * (pl.cntp2 a c f g x y : ℤ) := by
    intro x y
    have h := ridge_bal (hn4p p) hc hg A (fun s hs => by
      rw [hA, mem_Aset, not_not] at hs; exact hs) x y
    have h' := congrArg (Nat.cast : ℕ → ℤ) h
    push_cast at h'
    simp only [hF, hH, cz, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    linarith
  have N4 : ∀ x y, pl.cntp2 a c f g x y ≤ 4 := by
    intro x y
    refine le_trans ?_ (balp_cnt (hn4p p) hc hg y).le
    exact Finset.card_le_card fun ℓ hℓ => by
      rw [Finset.mem_filter] at hℓ ⊢; exact ⟨hℓ.1, hℓ.2.2⟩
  have pt : ∀ x y, F y x ^ 2 ≤ (4 * p - 8) * F y x + 16 * (p - 1) := by
    intro x y
    have h1 := eF x y
    have h2 : (pl.cntp2 a c f g x y : ℤ) ≤ 4 := by exact_mod_cast N4 x y
    have h3 : (0 : ℤ) ≤ pl.cntp2 a c f g x y := by positivity
    have h4 : 0 ≤ (F y x + 4) * (4 * p - (F y x + 4)) := by
      rw [h1]
      have : (p : ℤ) * pl.cntp2 a c f g x y * (4 * p - p * pl.cntp2 a c f g x y) =
        p * p * (pl.cntp2 a c f g x y * (4 - pl.cntp2 a c f g x y)) := by ring
      rw [this]
      exact mul_nonneg (mul_nonneg hp0.le hp0.le) (mul_nonneg h3 (by linarith))
    nlinarith
  have S1 : ∑ y, ∑ x, F y x = 0 := by
    apply Finset.sum_eq_zero; intro y _
    simp only [hF]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro s _
    rw [shift_sum (H s), H0]
  have S2 : ∑ y, ∑ x, F y x ^ 2 = p * ∑ s ∈ A, ∑ z, H s z ^ 2 := by
    have e1 : ∀ y x, F y x ^ 2 = ∑ s ∈ A, ∑ s' ∈ A, H s (x + s * y) * H s' (x + s' * y) := by
      intro y x; simp only [hF]; rw [sq, Finset.sum_mul_sum]
    have e2 : ∑ y, ∑ x, F y x ^ 2 =
        ∑ s ∈ A, ∑ s' ∈ A, ∑ y, ∑ x, H s (x + s * y) * H s' (x + s' * y) := by
      simp only [e1]
      rw [Finset.sum_congr rfl (fun y _ => Finset.sum_comm), Finset.sum_comm]
      apply Finset.sum_congr rfl; intro s _
      rw [Finset.sum_congr rfl (fun y _ => Finset.sum_comm), Finset.sum_comm]
    rw [e2, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro s hs
    rw [Finset.sum_eq_single s (fun s' _ h => dbl h.symm (H0 s)) (fun h => absurd hs h)]
    have : ∀ y, ∑ x, H s (x + s * y) * H s (x + s * y) = ∑ z, H s z ^ 2 := by
      intro y
      rw [shift_sum (fun z => H s z * H s z)]
      exact Finset.sum_congr rfl fun z _ => (sq _).symm
    rw [Finset.sum_congr rfl (fun y _ => this y), Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul]
  have key : ∑ y, ∑ x, F y x ^ 2 ≤ ∑ y, ∑ x, ((4 * p - 8) * F y x + 16 * (p - 1)) :=
    Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun x _ => pt x y
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, S1, Finset.sum_const, Finset.card_univ,
    ZMod.card, nsmul_eq_mul, S2] at key
  have : (p : ℤ) * ∑ s ∈ A, ∑ z, H s z ^ 2 ≤ p * (16 * p * (p - 1)) := by linarith
  exact (mul_le_mul_iff_right₀ hp0).1 this

/-! ## A common `μ` -/

lemma mu_common (hp : 10 < p) {h : Fin 4 → ZMod p → ℤ} {μ : Fin 4 → ℕ} {G : Fin 4 → ZMod p → ℕ}
    (hG : ∀ i u, h i u = μ i + p * G i u) (hs : ∀ i, μ i + ∑ u, G i u = 4)
    (nc : ∀ i, ¬ ∀ s, h i s = h i 0) (hc : ConvH h) : (∀ i, μ i ≤ 3) ∧ ∀ i, μ i = μ 0 := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hpf.out.ne_zero
  -- `μ_i ≤ 3`
  have hμ3 : ∀ i, μ i ≤ 3 := by
    intro i
    by_contra hc'
    apply nc i
    have : ∑ u, G i u = 0 := by have := hs i; omega
    have z := Finset.sum_eq_zero_iff.1 this
    intro s
    rw [hG i s, hG i 0, z s (mem_univ _), z 0 (mem_univ _)]
  -- common `∑ h²`
  have hc0 : ∀ i, CycP.corr (h i) 0 = CycP.corr (h 0) 0 := by
    intro i
    have e := Finset.sum_congr rfl (fun d (_ : d ∈ (univ : Finset (ZMod p))) =>
      CycP.homometric h nc hc i 0 d)
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, DegP.sum_corr, DegP.sum_corr,
      TabGen.sum_h (hG i) (hs i), TabGen.sum_h (hG 0) (hs 0), Finset.sum_const, Finset.sum_const,
      Finset.card_univ, ZMod.card, nsmul_eq_mul, nsmul_eq_mul] at e
    have : (p : ℤ) * CycP.corr (h i) 0 = p * CycP.corr (h 0) 0 := by linarith
    exact mul_left_cancel₀ hp0 this
  have hμ : ∀ i, μ i = μ 0 := by
    intro i
    have e := hc0 i
    rw [TabGen.corr0_h (hG i) (hs i), TabGen.corr0_h (hG 0) (hs 0)] at e
    have e2 : ((8 * μ i - μ i ^ 2 : ℕ) : ℤ) - (8 * μ 0 - μ 0 ^ 2 : ℕ) =
        p * (∑ u, ((G 0 u : ℤ)) ^ 2 - ∑ u, ((G i u : ℤ)) ^ 2) := by
      have h1 := hμ3 i
      have h0 := hμ3 0
      have : (p : ℤ) * ((8 * μ i - μ i ^ 2 : ℕ) - (8 * μ 0 - μ 0 ^ 2 : ℕ) -
          p * (∑ u, ((G 0 u : ℤ)) ^ 2 - ∑ u, ((G i u : ℤ)) ^ 2)) = 0 := by
        have c1 : ((8 * μ i - μ i ^ 2 : ℕ) : ℤ) = 8 * μ i - μ i ^ 2 := by
          interval_cases (μ i) <;> norm_num
        have c0 : ((8 * μ 0 - μ 0 ^ 2 : ℕ) : ℤ) = 8 * μ 0 - μ 0 ^ 2 := by
          interval_cases (μ 0) <;> norm_num
        rw [c1, c0]; linear_combination e
      have := (mul_eq_zero.1 this).resolve_left hp0
      linarith
    have h1 := hμ3 i
    have h0 := hμ3 0
    by_contra hne
    interval_cases hi : μ i <;> interval_cases h0' : μ 0 <;>
      first
      | exact hne rfl
      | exact TabGen.no_small hp e2 (by norm_num)
  exact ⟨hμ3, hμ⟩

section final

variable {pl : ProjectivePlane P L (4 * p)} {a : L} {κ : Fin 4 → P} {t : Fin 4 → L → ZMod p} {l : Fin 4}
  (N : pl.Net4p a κ t l)

include N

variable {i j k : Fin 4}

/-- The components of a word are `μ + p G_q` with a common `μ`. -/
lemma word_type (hp : 10 < p) (D : Dist i j k l) {s u : ZMod p}
    (hs : s ∈ pl.Aset a (κ k) (t i) (t j)) (hu : u ∈ pl.Aset a (κ j) (t i) (t k)) :
    ∃ (μ : ℕ) (G : Fin 4 → ZMod p → ℕ), μ ≤ 3 ∧
      (∀ q z, pl.cz a (κ q) (w3 t i j k s u) z = μ + p * G q z) ∧ ∀ q, μ + ∑ z, G q z = 4 := by
  have hp5 : 4 < p := by omega
  have hp4 := not_dvd4 hp5
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := D
  have Dj : Dist i k j l := ⟨d2, d1, d3, d4.symm, d6, d5⟩
  have Di : Dist j k i l := ⟨d4, d1.symm, d5, d2.symm, d6, d3⟩
  have D' : Dist i j k l := ⟨d1, d2, d3, d4, d5, d6⟩
  have s0 : s ≠ 0 := fun h => zero_notin_g N (t := t) j d2.symm (by nel) (h ▸ hs)
  have ck : pl.CMod a (κ k) (w3 t i j k s u) := cmod_congr (fun ℓ h => on_k_g N s u h) (fam_g N hp4 D' hs)
  have cj : pl.CMod a (κ j) (w3 t i j k s u) :=
    cmod_congr (fun ℓ h => on_j_g N D' s u h) (fam_g N hp4 Dj hu)
  have ci : pl.CMod a (κ i) (w3 t i j k s u) :=
    cmod_smul s0 (fun ℓ h => on_i_g N s0 u h) (fam_g N hp4 Di (C1_g N D' hs hu))
  have cl : pl.CMod a (κ l) (w3 t i j k s u) :=
    fourth_const (hn4p p) hp5 N.inj N.ha (w3_sum_g N i j k s u) d1 d2 d3 d4 d5 d6
      ((nbk_g N s u).2 hs) ci cj ck
  have cq : ∀ q, pl.CMod a (κ q) (w3 t i j k s u) := by
    intro q
    rcases fin4_cases i j k l q d1 d2 d3 d4 d5 d6 with rfl | rfl | rfl | rfl <;> assumption
  choose μ G hG hsum using fun q => cmod_form' (hn4p p) (N.ha q) (cq q)
  have hG' : ∀ q z, pl.cz a (κ q) (w3 t i j k s u) z = μ q + p * G q z := fun q z => by
    simp only [cz, hG]; push_cast; ring
  obtain ⟨m3, mc⟩ := mu_common hp hG' hsum (fun q h => nb_all_g N D' hs hu q (balp_iff.2 h))
    (fun _ _ _ _ h1 h2 h3 h4 h5 h6 z =>
      pairingp N.inj N.ha (w3_sum_g N i j k s u) h1 h2 h3 h4 h5 h6 z)
  exact ⟨μ 0, G, m3 0, fun q z => by rw [hG', mc q], fun q => by rw [← mc q]; exact hsum q⟩

/-- **§8.4 (2)**: `ν = 3` does not occur. -/
lemma no_nu3 (hp : 17 ≤ p) (D : Dist i j k l) {s u : ZMod p}
    (hs : s ∈ pl.Aset a (κ k) (t i) (t j)) (hu : u ∈ pl.Aset a (κ j) (t i) (t k))
    {G : Fin 4 → ZMod p → ℕ}
    (hG : ∀ q z, pl.cz a (κ q) (w3 t i j k s u) z = ((1 : ℕ) : ℤ) + p * G q z) : False := by
  have hp0 : (17 : ℤ) ≤ p := by exact_mod_cast hp
  -- every word `(r, u)` has `μ = 1`
  have fam : ∀ r ∈ pl.Aset a (κ k) (t i) (t j), ∃ G' : ZMod p → ℕ, ∑ z, G' z = 3 ∧
      ∀ z, pl.cz a (κ k) (fun ℓ => t i ℓ + r * t j ℓ) z = 1 + p * G' z := by
    intro r hr
    obtain ⟨μ, G', m3, h1, h2⟩ := word_type N (by omega) D hr hu
    have e := h1 j 0
    rw [cz_j_g N D, ← cz_j_g N D s u, hG j 0] at e
    have hm : μ = 1 := by
      have e2 : (μ : ℤ) - 1 = p * (G j 0 - G' j 0) := by push_cast at e; linarith
      by_contra hne
      have hb : (μ : ℤ) ≤ 3 := by exact_mod_cast m3
      have hb0 : (0 : ℤ) ≤ μ := by positivity
      rcases lt_trichotomy ((G j 0 : ℤ) - G' j 0) 0 with h | h | h
      · nlinarith
      · rw [h] at e2; omega
      · nlinarith
    subst hm
    refine ⟨G' k, by have := h2 k; omega, fun z => ?_⟩
    rw [← cz_k_g N r u, h1 k z]; push_cast; ring
  set A := pl.Aset a (κ k) (t i) (t j) with hA
  have P0 := pars (f := t i) (N.ha k) (N.bal k j D.2.2.2.1.symm (by nel))
  have low : ∀ r ∈ A, (3 * p ^ 2 - 9 * p : ℤ) ≤
      ∑ z, (pl.cz a (κ k) (fun ℓ => t i ℓ + r * t j ℓ) z - 4) ^ 2 := by
    intro r hr
    obtain ⟨G', h3, h4⟩ := fam r hr
    have h3' : ∑ z, (G' z : ℤ) = 3 := by exact_mod_cast h3
    have h5 : (3 : ℤ) ≤ ∑ z, (G' z : ℤ) ^ 2 := by
      rw [← h3']
      apply Finset.sum_le_sum; intro z _
      have : G' z ≤ G' z ^ 2 := Nat.le_self_pow two_ne_zero _
      exact_mod_cast this
    have e : ∀ z, (pl.cz a (κ k) (fun ℓ => t i ℓ + r * t j ℓ) z - 4) ^ 2 =
        p ^ 2 * (G' z : ℤ) ^ 2 - 6 * p * G' z + 9 := fun z => by rw [h4]; ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h3',
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    nlinarith [sq_nonneg (p : ℤ)]
  have up : (A.card : ℤ) * (3 * p ^ 2 - 9 * p) ≤ 16 * p * (p - 1) := by
    have := Finset.card_nsmul_le_sum A _ _ low
    rw [nsmul_eq_mul] at this
    exact this.trans P0
  have R0 := ridge_mod (hn4p p) (N.ha k) (N.bal k j D.2.2.2.1.symm (by nel)) (f := t i) 0 0
  simp only [mul_zero, add_zero] at R0
  have one : ∀ r ∈ A, (pl.cntp a (κ k) (fun ℓ => t i ℓ + r * t j ℓ) 0 : ZMod p) = 1 := by
    intro r hr
    obtain ⟨G', -, h4⟩ := fam r hr
    have := congrArg (Int.cast : ℤ → ZMod p) (h4 0)
    simpa [cz] using this
  rw [Finset.sum_congr rfl one, Finset.sum_const, nsmul_eq_mul, mul_one] at R0
  have hd : (p : ℤ) ∣ 3 * A.card - 4 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1
    push_cast at R0 ⊢; linear_combination -R0
  obtain ⟨m, hm⟩ := hd
  have hpos : (1 : ℤ) ≤ A.card := by exact_mod_cast Finset.card_pos.2 ⟨s, hs⟩
  have up' : (A.card : ℤ) * (3 * p - 9) ≤ 16 * (p - 1) := by
    have : (p : ℤ) * (A.card * (3 * p - 9)) ≤ p * (16 * (p - 1)) := by nlinarith
    exact (mul_le_mul_iff_right₀ (by linarith)).1 this
  rcases lt_trichotomy m 0 with h | h | h
  · nlinarith
  · rw [h] at hm; omega
  · have : (p : ℤ) + 4 ≤ 3 * A.card := by nlinarith
    nlinarith

/-- `ν = 4` (structure (*)): the components are concentrated. -/
lemma nu4_conc (hp : 17 ≤ p) {s u : ZMod p} {G : Fin 4 → ZMod p → ℕ}
    (hG : ∀ q z, pl.cz a (κ q) (w3 t i j k s u) z = ((0 : ℕ) : ℤ) + p * G q z)
    (hsum : ∀ q, ∑ z, G q z = 4) (q : Fin 4) : ∃ z, G q z = 4 := by
  by_contra hno
  have conv : ConvH (fun q => pl.cz a (κ q) (w3 t i j k s u)) :=
    fun _ _ _ _ h1 h2 h3 h4 h5 h6 z =>
      pairingp N.inj N.ha (w3_sum_g N i j k s u) h1 h2 h3 h4 h5 h6 z
  obtain ⟨hom, -⟩ := TabGen.homG (μ := 0) (ν := 4) (by omega) rfl (by norm_num) hG hsum conv
  choose e he using fun q => Range.rep 4 (G q) (hsum q)
  -- a pair of different points in the component `q`
  obtain ⟨b, hb⟩ : ∃ b, e q b ≠ e q 0 := by
    by_contra hc
    push Not at hc
    apply hno
    refine ⟨e q 0, ?_⟩
    rw [he]; simp [hc]
  -- renumber so that they are the points `0` and `1`
  obtain ⟨σ, hσ0, hσ1⟩ : ∃ σ : Equiv.Perm (Fin 4), σ 0 = 0 ∧ σ 1 = b := by
    have b0 : b ≠ 0 := fun h => hb (by rw [h])
    exact ⟨Equiv.swap 1 b, Equiv.swap_apply_of_ne_of_ne (by decide) b0.symm,
      Equiv.swap_apply_left _ _⟩
  have he' : ∀ u, G q u = ∑ j, if (e q ∘ σ) j = u then 1 else 0 := by
    intro u
    rw [he, ← Equiv.sum_comp σ]; rfl
  have hF : Range.FP (e q ∘ σ) := Range.FP_all hp (by
    simp only [Function.comp, hσ0, hσ1]; exact hb.symm)
  -- the component `0` has the same autocorrelation
  have c : ∀ q', Range.cnt (e q') = Range.cnt (e 0) := by
    intro q'
    rw [← Range.corr_cnt (he q'), ← Range.corr_cnt (he 0)]
    funext d; exact hom q' d
  have c' : Range.cnt (e q ∘ σ) = Range.cnt (e 0) := by
    rw [← Range.corr_cnt he', ← Range.corr_cnt (he 0)]
    funext d; exact hom q d
  have hF0 : Range.FP (e 0) := by
    obtain ⟨r, qq, h1, h2, h3⟩ := hF
    refine ⟨r, qq, ?_, ?_, fun e' h => h3 e' (h.trans c'.symm)⟩
    · refine h1.imp id (fun h => ⟨h.1, fun x y => ?_⟩)
      obtain ⟨x', y', h'⟩ := Range.cnt_mem c'.symm x y
      rw [h']; exact h.2 x' y'
    · rw [Range.Q2_congr c'.symm]; exact h2
  exact star_false (by omega) N.inj N.ha (w3_sum_g N i j k s u)
    (fun q z => by rw [hG]; push_cast; ring) he c hF0

/-- The type of a word, for every `p ≥ 17`: all components concentrated or all `≡ 3 (mod p)`. -/
lemma tab_word_f (hp : 17 ≤ p) (D : Dist i j k l) {s u : ZMod p}
    (hs : s ∈ pl.Aset a (κ k) (t i) (t j)) (hu : u ∈ pl.Aset a (κ j) (t i) (t k)) :
    (∀ q, ∃ z, pl.cntp a (κ q) (w3 t i j k s u) z = 4 * p) ∨
      (∀ q z, (pl.cntp a (κ q) (w3 t i j k s u) z : ZMod p) = 3) := by
  obtain ⟨μ, G, m3, hG, hsum⟩ := word_type N (by omega) D hs hu
  interval_cases μ
  · left
    intro q
    obtain ⟨z, hz⟩ := nu4_conc N hp hG (fun q => by have := hsum q; omega) q
    refine ⟨z, ?_⟩
    have := hG q z
    rw [hz] at this
    unfold cz at this
    push_cast at this
    zify; linarith
  · exact (no_nu3 N hp D hs hu hG).elim
  · exact (TabGen.tabKill2 (by omega) (fun q => pl.cz a (κ q) (w3 t i j k s u)) G
      (fun q z => hG q z) (fun q => by have := hsum q; omega)
      (fun _ _ _ _ h1 h2 h3 h4 h5 h6 z =>
        pairingp N.inj N.ha (w3_sum_g N i j k s u) h1 h2 h3 h4 h5 h6 z)
      (fun r b v hv => moment N.inj N.ha (w3_sum_g N i j k s u) r b v hv)).elim
  · right
    intro q z
    have := congrArg (Int.cast : ℤ → ZMod p) (hG q z)
    simpa [cz] using this

/-- The constant word for every prime `p ≥ 17`. -/
lemma const_word_f (hp : 17 ≤ p) (D : Dist i j k l) :
    ∃ s u : ZMod p, s ≠ 0 ∧ u ≠ 0 ∧ pl.AllConstp a κ (w3 t i j k s u) := by
  have hp5 : 4 < p := by omega
  have hp12 : 12 < p := by omega
  have hp4 := not_dvd4 hp5
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := D
  have D' : Dist i j k l := ⟨d1, d2, d3, d4, d5, d6⟩
  set Ak := pl.Aset a (κ k) (t i) (t j) with hAk
  set Aj := pl.Aset a (κ j) (t i) (t k) with hAj
  set Ai := pl.Aset a (κ i) (t j) (t k) with hAi
  have zk : (0 : ZMod p) ∉ Ak := zero_notin_g N j d2.symm (by nel)
  have zj : (0 : ZMod p) ∉ Aj := zero_notin_g N k d1.symm (by nel)
  have zi : (0 : ZMod p) ∉ Ai := zero_notin_g N k d1 (by nel)
  by_contra hno
  have hTw : ∀ s ∈ Ak, ∀ u ∈ Aj, ∀ q z, (pl.cntp a (κ q) (w3 t i j k s u) z : ZMod p) = 3 := by
    intro s hs u hu
    rcases tab_word_f N hp D' hs hu with h | h
    · exfalso
      apply hno
      refine ⟨s, u, fun e => zk (e ▸ hs), fun e => zj (e ▸ hu), fun q => ?_⟩
      obtain ⟨z, hz⟩ := h q
      exact const_of_cardp (N.ha q) hz
    · exact h
  obtain ⟨s0, hs0⟩ := aset_nonempty_g N hp4 (t := t) (x := i) (y := j) (c := k) d4.symm (by nel)
  obtain ⟨u0, hu0⟩ := aset_nonempty_g N hp4 (t := t) (x := i) (y := k) (c := j) d4 (by nel)
  have s00 : s0 ≠ 0 := fun e => zk (e ▸ hs0)
  have hU' : ∀ s, ∃ v, s ∈ Ak → pl.IsT a (κ k) (fun ℓ => t i ℓ + s * t j ℓ) v := by
    intro s
    by_cases hs : s ∈ Ak
    · obtain ⟨v, hv⟩ := isT_of (hn4p p) rfl hp5 (N.ha k) (f := fun ℓ => t i ℓ + s * t j ℓ)
        (fun z => by rw [← cntp_congr (fun ℓ h => on_k_g N s u0 h)]; exact hTw s hs u0 hu0 k z)
      exact ⟨v, fun _ => hv⟩
    · exact ⟨0, fun h => absurd h hs⟩
  have hV' : ∀ u, ∃ v, u ∈ Aj → pl.IsT a (κ j) (fun ℓ => t i ℓ + u * t k ℓ) v := by
    intro u
    by_cases hu : u ∈ Aj
    · obtain ⟨v, hv⟩ := isT_of (hn4p p) rfl hp5 (N.ha j) (f := fun ℓ => t i ℓ + u * t k ℓ)
        (fun z => by rw [← cntp_congr (fun ℓ h => on_j_g N D' s0 u h)]; exact hTw s0 hs0 u hu j z)
      exact ⟨v, fun _ => hv⟩
    · exact ⟨0, fun h => absurd h hu⟩
  have hW' : ∀ ρ, ∃ v, ρ ∈ Ai → pl.IsT a (κ i) (fun ℓ => t j ℓ + ρ * t k ℓ) v := by
    intro ρ
    by_cases hρ : ρ ∈ Ai
    · have hu := C2_g N D' hs0 hρ
      have e : s0 * ρ / s0 = ρ := by field_simp
      obtain ⟨v, hv⟩ := isT_of (hn4p p) rfl hp5 (N.ha i) (f := fun ℓ => t j ℓ + ρ * t k ℓ)
        (fun z => by
          have := hTw s0 hs0 _ hu i (s0 * z)
          rw [cntp_smul s00 (fun ℓ h => on_i_g N s00 (s0 * ρ) h), inv_mul_cancel_left₀ s00, e] at this
          exact this)
      exact ⟨v, fun _ => hv⟩
    · exact ⟨0, fun h => absurd h hρ⟩
  choose U hU using hU'
  choose V hV using hV'
  choose Wf hW using hW'
  have hk4 := card_four N hp5 (N.ha k) (N.bal k j d4.symm (by nel)) zk (fun r hr => isT_cast N (hU r hr) 0)
  have hj4 := card_four N hp5 (N.ha j) (N.bal j k d4 (by nel)) zj (fun r hr => isT_cast N (hV r hr) 0)
  have hi4 := card_four N hp5 (N.ha i) (N.bal i k d2 (by nel)) zi (fun r hr => isT_cast N (hW r hr) 0)
  have hL : ∀ s ∈ Ak, ∀ u ∈ Aj, ∀ z, pl.cntp a (κ l) (w3 t i j k s u) z ≤ p + 3 := by
    intro s hs u hu z
    obtain ⟨v, hv⟩ := isT_of (hn4p p) rfl hp5 (N.ha l) (hTw s hs u hu l)
    exact isT_le hv z
  exact shapeIV_false N hp12 D' hk4 hj4 hi4 U V Wf hU hV hW hL

end final

variable {pl : ProjectivePlane P L (4 * p)} {a : L}

theorem coherent_f {κ : Fin 4 → P} {t : Fin 4 → L → ZMod p}
    (N : ∀ l, pl.Net4p a κ t l) (hp : 17 ≤ p) : pl.CoherentType a (ZMod p) t := by
  have D1 : Dist 0 1 2 3 := by unfold Dist; decide
  have D2 : Dist 1 2 3 0 := by unfold Dist; decide
  obtain ⟨s, u, -, -, h1⟩ := const_word_f (N 3) hp D1
  obtain ⟨s', u', -, -, h2⟩ := const_word_f (N 0) hp D2
  have e1 : wdp t ![1, s, u, 0] = w3 t 0 1 2 s u := by
    funext ℓ; simp [wdp, w3, Fin.sum_univ_four]
  have e2 : wdp t ![0, 1, s', u'] = w3 t 1 2 3 s' u' := by
    funext ℓ; simp [wdp, w3, Fin.sum_univ_four]
  exact coh_of_twop (N 0) (d := ![1, s, u, 0]) (e := ![0, 1, s', u']) (by simp) (e1 ▸ h1) (e2 ▸ h2)

/-- **Theorem U for order `4p`**, every prime `p ≥ 17`. -/
theorem theoremU_4p_f (hp : 17 ≤ p) : pl.TheoremUHyp a (ZMod p) :=
  fun _ hκ ha _ ht => coherent_f (net4p_all (by omega) hκ ha ht) hp

/-- **Lemma X for order `4p`**, every prime `p ≥ 17`. -/
theorem lemmaX_4p_f (hp : 17 ≤ p) : pl.LemmaXHyp a (ZMod p) :=
  fun _ hκ ha _ _ ht => coherent_f (net4p_all (by omega) hκ ha ht) hp

/-- **Theorem A for every order `4p`**, `p` an odd prime. -/
theorem theoremA_4p_final (hp : p ≠ 2) (hM : pl.HypM a (ZMod p)) : False := by
  by_cases h17 : 17 ≤ p
  · exact theoremA (p := p) (m := 4) (hn4p p) (by norm_num) (not_dvd4 (by omega)) hM (lemmaX_4p_f h17)
  · exact theoremA_4p hp (fun h => absurd h h17) (fun h => absurd h h17) hM

/-- **Theorem C for every order `4p`**, `p` an odd prime. -/
theorem theoremC_4p_final (hp : p ≠ 2) (hM : pl.HypMn1 a (ZMod p)) : False := by
  by_cases h17 : 17 ≤ p
  · exact theoremC (p := p) (m := 4) (hn4p p) (by norm_num) (not_dvd4 (by omega)) hM (theoremU_4p_f h17)
  · exact theoremC_4p hp (fun h => absurd h h17) (fun h => absurd h h17) hM

end ProjectivePlane

end MC
