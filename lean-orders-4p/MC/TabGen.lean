import MC.TabP
import MC.DegP

/-!
# Towards `TabHyp p` for every prime `p > 10`

* `tabHyp_of_nu`: for `p > 10` the four components have a common `μ = 4 − ν` (homometry gives a
  common `∑ h²`, i.e. `8μ − μ² ≡` const mod `p`), so `TabHyp p` reduces to the cases
  `ν = 2, 3` (to be killed, `TabKill p ν`) and `ν = 4` (all concentrated, `TabConc p`).
  The case `ν = 1` is the conclusion `h ≡ 3`.
-/

open Finset

namespace MC

/-- The convolution identities. -/
def ConvH {p : ℕ} [Fact p.Prime] (h : Fin 4 → ZMod p → ℤ) : Prop :=
  ∀ i j k l : Fin 4, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l → ∀ s,
    CycP.conv (h i) (h j) s = CycP.conv (h k) (h l) (-s)

/-- The second-moment inequalities. -/
def MomH (p : ℕ) [Fact p.Prime] (h : Fin 4 → ZMod p → ℤ) : Prop :=
  ∀ (r : ZMod p) (b : Fin 4 → ZMod p) (v : ℤ), (v : ZMod p) = -(r * ∑ i, b i) →
    0 ≤ ProjectivePlane.mov ((4 * p : ℕ) : ℤ) (p : ℤ) (ProjectivePlane.mo1 r (h 0) (b 0))
      (ProjectivePlane.mo1 r (h 1) (b 1)) (ProjectivePlane.mo1 r (h 2) (b 2))
      (ProjectivePlane.mo1 r (h 3) (b 3)) (ProjectivePlane.mo2 r (h 0) (b 0))
      (ProjectivePlane.mo2 r (h 1) (b 1)) (ProjectivePlane.mo2 r (h 2) (b 2))
      (ProjectivePlane.mo2 r (h 3) (b 3)) v

/-- The case `ν` (all `h_i = (4 − ν) + p G_i`, `∑ G_i = ν`) is impossible. -/
def TabKill (p : ℕ) [Fact p.Prime] (ν : ℕ) : Prop :=
  ∀ (h : Fin 4 → ZMod p → ℤ) (G : Fin 4 → ZMod p → ℕ),
    (∀ i u, h i u = ((4 - ν : ℕ) : ℤ) + p * G i u) → (∀ i, ∑ u, G i u = ν) →
    ConvH h → MomH p h → False

/-- The case `ν = 4`: all components are concentrated. -/
def TabConc (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (h : Fin 4 → ZMod p → ℤ) (G : Fin 4 → ZMod p → ℕ),
    (∀ i u, h i u = p * G i u) → (∀ i, ∑ u, G i u = 4) →
    ConvH h → MomH p h → ∀ i, ∃ z, G i z = 4

namespace TabGen

variable {p : ℕ} [hpf : Fact p.Prime]

lemma no_small (hp : 10 < p) {k D : ℤ} (hk : k = p * D)
    (hk1 : k = 3 ∨ k = 5 ∨ k = 7 ∨ k = 8 ∨ k = 12 ∨ k = 15 ∨
      k = -3 ∨ k = -5 ∨ k = -7 ∨ k = -8 ∨ k = -12 ∨ k = -15) : False := by
  have hpr := hpf.out
  have hp' : (11 : ℤ) ≤ p := by exact_mod_cast hp
  have hD : D = 1 ∨ D = -1 := by
    rcases lt_trichotomy D 0 with h | h | h
    · by_contra hc
      have : D ≤ -2 := by omega
      have : (p : ℤ) * D ≤ -22 := by nlinarith
      omega
    · subst h; simp at hk; omega
    · by_contra hc
      have : 2 ≤ D := by omega
      have : 22 ≤ (p : ℤ) * D := by nlinarith
      omega
  have : p = 12 ∨ p = 15 := by
    rcases hD with rfl | rfl <;> omega
  rcases this with rfl | rfl <;> norm_num at hpr

lemma sum_h {μ : ℕ} {G : ZMod p → ℕ} {h : ZMod p → ℤ} (hG : ∀ u, h u = μ + p * G u)
    (hs : μ + ∑ u, G u = 4) : ∑ u, h u = 4 * p := by
  have e : ((∑ u, G u : ℕ) : ℤ) = 4 - μ := by omega
  simp only [hG, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
    ← Finset.mul_sum, nsmul_eq_mul]
  push_cast at e ⊢
  rw [e]; ring

lemma corr0_h {μ : ℕ} {G : ZMod p → ℕ} {h : ZMod p → ℤ} (hG : ∀ u, h u = μ + p * G u)
    (hs : μ + ∑ u, G u = 4) :
    CycP.corr h 0 = p * (8 * μ - μ ^ 2) + p ^ 2 * ∑ u, ((G u : ℤ)) ^ 2 := by
  have e : ((∑ u, G u : ℕ) : ℤ) = 4 - μ := by omega
  unfold CycP.corr
  simp only [add_zero, hG]
  have : ∀ u, ((μ : ℤ) + p * G u) * (μ + p * G u) =
      μ ^ 2 + 2 * μ * p * G u + p ^ 2 * (G u : ℤ) ^ 2 := fun u => by ring
  simp only [this, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
    ← Finset.mul_sum, nsmul_eq_mul]
  push_cast at e ⊢
  rw [e]; ring

theorem tabHyp_of_nu (hp : 10 < p) (h2 : TabKill p 2) (h3 : TabKill p 3) (h4 : TabConc p) :
    TabHyp p := by
  intro h hf nc hc hmo
  choose μ G hG hs using hf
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
      sum_h (hG i) (hs i), sum_h (hG 0) (hs 0), Finset.sum_const, Finset.sum_const,
      Finset.card_univ, ZMod.card, nsmul_eq_mul, nsmul_eq_mul] at e
    have : (p : ℤ) * CycP.corr (h i) 0 = p * CycP.corr (h 0) 0 := by linarith
    exact mul_left_cancel₀ hp0 this
  have hμ : ∀ i, μ i = μ 0 := by
    intro i
    have e := hc0 i
    rw [corr0_h (hG i) (hs i), corr0_h (hG 0) (hs 0)] at e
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
      | exact no_small hp e2 (by norm_num)
  have hsG : ∀ i, ∑ u, G i u = 4 - μ 0 := fun i => by have := hs i; rw [hμ i] at this; omega
  have h03 := hμ3 0
  interval_cases hm : μ 0
  · -- `ν = 4`
    left
    intro i
    obtain ⟨z, hz⟩ := h4 h G (fun i u => by rw [hG i u, hμ i]; simp) hsG hc hmo i
    exact ⟨z, by rw [hG i z, hμ i, hz]; push_cast; ring⟩
  · exact (h3 h G (fun i u => by rw [hG i u, hμ i]; try norm_num) hsG hc hmo).elim
  · exact (h2 h G (fun i u => by rw [hG i u, hμ i]; try norm_num) hsG hc hmo).elim
  · right
    intro i u
    rw [hG i u, hμ i]
    push_cast
    rw [CharP.cast_eq_zero (ZMod p) p, zero_mul, add_zero]

/-! ## Common lemmas: affine images, two-point functions, sums of `λ` -/

lemma corr_aff (μ : ℤ) (g : ZMod p → ℤ) (d : ZMod p) :
    CycP.corr (fun u => μ + p * g u) d = p * μ ^ 2 + 2 * μ * p * ∑ u, g u + p ^ 2 * CycP.corr g d := by
  unfold CycP.corr
  have e : ∑ c, g (c + d) = ∑ u, g u := Equiv.sum_comp (Equiv.addRight d) g
  have : ∀ c, ((μ : ℤ) + p * g c) * (μ + p * g (c + d)) =
      μ ^ 2 + μ * p * g (c + d) + μ * p * g c + p ^ 2 * (g c * g (c + d)) := fun c => by ring
  simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    ZMod.card, nsmul_eq_mul, e]
  ring

lemma conv_aff (μ : ℤ) (g1 g2 : ZMod p → ℤ) (s : ZMod p) :
    CycP.conv (fun u => μ + p * g1 u) (fun u => μ + p * g2 u) s =
      p * μ ^ 2 + μ * p * ∑ u, g2 u + μ * p * ∑ u, g1 u + p ^ 2 * CycP.conv g1 g2 s := by
  unfold CycP.conv
  have e : ∑ c, g2 (s - c) = ∑ u, g2 u := Equiv.sum_comp (Equiv.subLeft s) g2
  have : ∀ c, ((μ : ℤ) + p * g1 c) * (μ + p * g2 (s - c)) =
      μ ^ 2 + μ * p * g2 (s - c) + μ * p * g1 c + p ^ 2 * (g1 c * g2 (s - c)) := fun c => by ring
  simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    ZMod.card, nsmul_eq_mul, e]

lemma sum_one {G : ZMod p → ℕ} (h : ∑ z, G z = 1) : ∃ v, ∀ z, G z = if z = v then 1 else 0 := by
  have hne : ∑ z, G z ≠ 0 := by omega
  obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have e := Finset.add_sum_erase univ G (mem_univ v)
  rw [h] at e
  have r : ∑ z ∈ univ.erase v, G z = 0 := by omega
  refine ⟨v, fun z => ?_⟩
  split_ifs with hz
  · subst hz; omega
  · exact (Finset.sum_eq_zero_iff.1 r) z (Finset.mem_erase.2 ⟨hz, mem_univ _⟩)

lemma two_pts {G : ZMod p → ℕ} (h : ∑ z, G z = 2) :
    ∃ x y, ∀ u, G u = (if u = x then 1 else 0) + (if u = y then 1 else 0) := by
  have hne : ∑ z, G z ≠ 0 := by omega
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  set G' : ZMod p → ℕ := fun u => G u - if u = x then 1 else 0
  have hG : ∀ u, G u = G' u + if u = x then 1 else 0 := by
    intro u; simp only [G']; split_ifs with hu
    · subst hu; omega
    · omega
  have : ∑ u, G' u = 1 := by
    have e : ∑ u, G u = ∑ u, G' u + ∑ u, (if u = x then 1 else 0) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun u _ => hG u)
    rw [Finset.sum_ite_eq' univ x (fun _ => 1), if_pos (mem_univ _), h] at e
    omega
  obtain ⟨y, hy⟩ := sum_one this
  exact ⟨x, y, fun u => by rw [hG u, hy u, add_comm]⟩

/-- The integer two-point function. -/
def tp (x y : ZMod p) (u : ZMod p) : ℤ := (if u = x then 1 else 0) + (if u = y then 1 else 0)

omit hpf in
lemma tp_nonneg (x y u : ZMod p) : 0 ≤ tp x y u := by unfold tp; split_ifs <;> norm_num

omit hpf in
lemma tp_comm (x y : ZMod p) : tp x y = tp y x := by funext u; unfold tp; ring

lemma corr_tp_pos {x y : ZMod p} : 1 ≤ CycP.corr (tp x y) (y - x) := by
  unfold CycP.corr
  have := Finset.single_le_sum (f := fun c => tp x y c * tp x y (c + (y - x)))
    (fun c _ => mul_nonneg (tp_nonneg _ _ _) (tp_nonneg _ _ _)) (mem_univ x)
  have e : x + (y - x) = y := by ring
  simp only [e] at this
  have a1 : 1 ≤ tp x y x := by unfold tp; split_ifs <;> simp_all
  have a2 : 1 ≤ tp x y y := by unfold tp; split_ifs <;> simp_all
  nlinarith

lemma corr_tp_supp {x y d : ZMod p} (hd : d ≠ 0) (h : 1 ≤ CycP.corr (tp x y) d) :
    d = y - x ∨ d = x - y := by
  unfold CycP.corr at h
  obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := univ)
    (f := fun c => tp x y c * tp x y (c + d)) (by omega)
  have h1 : tp x y c ≠ 0 := fun e => hc (by simp [e])
  have h2 : tp x y (c + d) ≠ 0 := fun e => hc (by simp [e])
  have m1 : c = x ∨ c = y := by
    unfold tp at h1; by_contra hn; push Not at hn; simp [hn.1, hn.2] at h1
  have m2 : c + d = x ∨ c + d = y := by
    unfold tp at h2; by_contra hn; push Not at hn; simp [hn.1, hn.2] at h2
  rcases m1 with rfl | rfl <;> rcases m2 with e | e
  · exact absurd (by linear_combination e) hd
  · left; linear_combination e
  · right; linear_combination e
  · exact absurd (by linear_combination e) hd

omit hpf in
lemma range_s1 (n : ℕ) : 2 * ∑ i ∈ range n, (i : ℤ) = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

omit hpf in
lemma range_s2 (n : ℕ) : 6 * ∑ i ∈ range n, (i : ℤ) ^ 2 = (n - 1) * n * (2 * n - 1) := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

lemma sum_val (f : ℤ → ℤ) : ∑ c : ZMod p, f (c.val : ℤ) = ∑ i ∈ range p, f (i : ℤ) := by
  rw [TabP.sum_range_univ p]
  exact Finset.sum_congr rfl (fun i hi => by rw [ZMod.val_cast_of_lt (Finset.mem_range.1 hi)])

lemma sum_lamp (f : ℤ → ℤ) {r : ZMod p} (hr : r ≠ 0) (b : ZMod p) :
    ∑ c, f (ProjectivePlane.lamp r b c) = ∑ i ∈ range p, f (i : ℤ) := by
  unfold ProjectivePlane.lamp
  rw [← sum_val f]
  exact Equiv.sum_comp ((Equiv.subRight b).trans (Equiv.mulLeft₀ r hr)) (fun c => f (c.val : ℤ))

lemma mo1_tp {μ : ℤ} {x y r b : ZMod p} {h : ZMod p → ℤ} (hh : ∀ u, h u = μ + p * tp x y u) :
    ProjectivePlane.mo1 r h b = μ * ∑ c, ProjectivePlane.lamp r b c +
      p * (ProjectivePlane.lamp r b x + ProjectivePlane.lamp r b y) := by
  unfold ProjectivePlane.mo1
  have : ∀ c, h c * ProjectivePlane.lamp r b c = μ * ProjectivePlane.lamp r b c +
      p * ((if c = x then ProjectivePlane.lamp r b c else 0) +
        (if c = y then ProjectivePlane.lamp r b c else 0)) := by
    intro c; rw [hh c]; unfold tp; split_ifs <;> ring
  simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', mem_univ, ite_true]

lemma mo2_tp {μ : ℤ} {x y r b : ZMod p} {h : ZMod p → ℤ} (hh : ∀ u, h u = μ + p * tp x y u) :
    ProjectivePlane.mo2 r h b = μ * ∑ c, ProjectivePlane.lamp r b c ^ 2 +
      p * (ProjectivePlane.lamp r b x ^ 2 + ProjectivePlane.lamp r b y ^ 2) := by
  unfold ProjectivePlane.mo2
  have : ∀ c, h c * ProjectivePlane.lamp r b c ^ 2 = μ * ProjectivePlane.lamp r b c ^ 2 +
      p * ((if c = x then ProjectivePlane.lamp r b c ^ 2 else 0) +
        (if c = y then ProjectivePlane.lamp r b c ^ 2 else 0)) := by
    intro c; rw [hh c]; unfold tp; split_ifs <;> ring
  simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', mem_univ, ite_true]

/-- First moment of a convolution, in `ZMod p`. -/
lemma conv_mom (g1 g2 : ZMod p → ℤ) :
    ∑ s, s * ((CycP.conv g1 g2 s : ℤ) : ZMod p) =
      ((∑ u, g1 u : ℤ) : ZMod p) * ∑ w, w * (g2 w : ZMod p) +
        (∑ u, u * (g1 u : ZMod p)) * ((∑ w, g2 w : ℤ) : ZMod p) := by
  unfold CycP.conv
  push_cast
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∀ u : ZMod p, ∑ s, s * ((g1 u : ZMod p) * (g2 (s - u) : ZMod p)) =
      ∑ w, (u + w) * ((g1 u : ZMod p) * (g2 w : ZMod p)) := by
    intro u
    exact (Equiv.sum_comp (Equiv.addLeft u) (fun s => s * ((g1 u : ZMod p) * (g2 (s - u) : ZMod p)))).symm.trans
      (Finset.sum_congr rfl (fun w _ => by simp))
  rw [Finset.sum_congr rfl (fun u _ => this u), ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_mul_sum, Finset.sum_mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun w _ => by ring)

lemma mom_tp (x y : ZMod p) : ∑ w, w * ((tp x y w : ℤ) : ZMod p) = x + y := by
  unfold tp
  push_cast
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    mem_univ, ite_true]

lemma two_ne (hp : 10 < p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
  have := Nat.le_of_dvd (by norm_num) this
  omega

lemma lamp_nat {r b c : ZMod p} {k : ℕ} (hk : k < p) (h : r * (c - b) = (k : ZMod p)) :
    ProjectivePlane.lamp r b c = k := by
  unfold ProjectivePlane.lamp; rw [h, ZMod.val_cast_of_lt hk]

/-- **The case `ν = 2` is impossible** for every prime `p > 10`. -/
theorem tabKill2 (hp : 10 < p) : TabKill p 2 := by
  intro h G hG hs hc hmo
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hpf.out.ne_zero
  set g : Fin 4 → ZMod p → ℤ := fun i u => (G i u : ℤ) with hg
  have hh : ∀ i, h i = fun u => (2 : ℤ) + p * g i u := fun i => funext (fun u => by
    show _ = (2 : ℤ) + p * (G i u : ℤ)
    rw [hG i u]; norm_num)
  have sg : ∀ i, ∑ u, g i u = 2 := fun i => by simp only [hg]; exact_mod_cast hs i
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
  -- homometry of the `g i`
  have e2 : ∀ i d, CycP.corr (g i) d - CycP.corr (g i) 0 = CycP.corr (g 0) d - CycP.corr (g 0) 0 := by
    intro i d
    have e1 := CycP.homometric h nc hc i 0 d
    rw [hh i, hh 0, corr_aff, corr_aff, corr_aff, corr_aff, sg, sg] at e1
    have : (p : ℤ) ^ 2 * (CycP.corr (g i) d - CycP.corr (g i) 0 -
        (CycP.corr (g 0) d - CycP.corr (g 0) 0)) = 0 := by linear_combination e1
    linarith [(mul_eq_zero.1 this).resolve_left (pow_ne_zero 2 hp0)]
  have hom : ∀ i d, CycP.corr (g i) d = CycP.corr (g 0) d := by
    intro i d
    have s := Finset.sum_congr rfl (fun d (_ : d ∈ (univ : Finset (ZMod p))) => e2 i d)
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, DegP.sum_corr, DegP.sum_corr, sg, sg,
      Finset.sum_const, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
      nsmul_eq_mul] at s
    have : (p : ℤ) * CycP.corr (g i) 0 = p * CycP.corr (g 0) 0 := by linarith
    have := mul_left_cancel₀ hp0 this
    linarith [e2 i d]
  -- two points, common difference
  choose x y hxy using fun i => two_pts (hs i)
  have gtp : ∀ i, g i = tp (x i) (y i) := fun i => funext (fun u => by
    simp only [hg, hxy i u, tp]; push_cast; rfl)
  set Δ := y 0 - x 0 with hΔdef
  have orient : ∀ i, ∃ z, g i = tp z (z + Δ) := by
    intro i
    by_cases hΔ : Δ = 0
    · refine ⟨x i, ?_⟩
      rw [hΔ, add_zero, gtp i]
      by_cases hd : y i - x i = 0
      · rw [show y i = x i by linear_combination hd]
      · exfalso
        have p1 := corr_tp_pos (x := x i) (y := y i)
        rw [← gtp i, hom i, gtp 0] at p1
        rcases corr_tp_supp hd p1 with e | e
        · exact hd (by rw [e]; exact hΔ)
        · exact hd (by rw [e]; linear_combination -hΔ)
    · have p1 := corr_tp_pos (x := x 0) (y := y 0)
      rw [← gtp 0, ← hom i, gtp i] at p1
      rcases corr_tp_supp hΔ p1 with e | e
      · exact ⟨x i, by rw [gtp i, show y i = x i + Δ by rw [e]; ring]⟩
      · exact ⟨y i, by rw [gtp i, tp_comm, show x i = y i + Δ by rw [e]; ring]⟩
  choose z hz using orient
  -- the first moment: `∑ (2 z_i + Δ) = 0`
  have conv01 : ∀ s, CycP.conv (g 0) (g 1) s = CycP.conv (g 2) (g 3) (-s) := by
    intro s
    have e := hc 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s
    rw [hh 0, hh 1, hh 2, hh 3, conv_aff, conv_aff, sg, sg, sg, sg] at e
    have : (p : ℤ) ^ 2 * (CycP.conv (g 0) (g 1) s - CycP.conv (g 2) (g 3) (-s)) = 0 := by
      linear_combination e
    linarith [(mul_eq_zero.1 this).resolve_left (pow_ne_zero 2 hp0)]
  have M : ∀ i, ∑ w, w * ((g i w : ℤ) : ZMod p) = 2 * z i + Δ := fun i => by
    rw [hz i, mom_tp]; ring
  have mom : 2 * (∑ i, z i) + 4 * Δ = 0 := by
    have L := conv_mom (g 0) (g 1)
    have R := conv_mom (g 2) (g 3)
    have neg : ∑ s, s * ((CycP.conv (g 2) (g 3) (-s) : ℤ) : ZMod p) =
        -∑ s, s * ((CycP.conv (g 2) (g 3) s : ℤ) : ZMod p) := by
      rw [← Finset.sum_neg_distrib]
      exact (Equiv.sum_comp (Equiv.neg (ZMod p)) _).symm.trans
        (Finset.sum_congr rfl (fun s _ => by simp))
    rw [Finset.sum_congr rfl (fun s _ => by rw [conv01 s]), neg, R] at L
    rw [M 0, M 1, M 2, M 3, sg, sg, sg, sg] at L
    push_cast at L
    rw [Fin.sum_univ_four]
    have : (2 : ZMod p) * (2 * (z 0 + z 1 + z 2 + z 3) + 4 * Δ) = 0 := by linear_combination -L
    exact (mul_eq_zero.1 this).resolve_left (two_ne hp)
  -- the choice of `r, b, v`
  set q := p / 4 with hqdef
  have hodd : p % 2 = 1 := (hpf.out.eq_one_or_self_of_dvd 2 |>.mt (by omega) |> fun h => by
    rcases Nat.even_or_odd p with ⟨k, hk⟩ | ⟨k, hk⟩
    · exfalso; have := hpf.out.eq_one_or_self_of_dvd 2 ⟨k, by omega⟩; omega
    · omega)
  have hq : p = 4 * q + 1 ∨ p = 4 * q + 3 := by omega
  have q2 : 2 ≤ q := by omega
  obtain ⟨r, D, e, hrD, hrΔ, he⟩ : ∃ (r D : ZMod p) (e : ℕ), r * D = 1 ∧ r * Δ = (e : ZMod p) ∧
      (e = 0 ∨ e = 1) := by
    by_cases hΔ : Δ = 0
    · exact ⟨1, 1, 0, by ring, by rw [hΔ]; simp, Or.inl rfl⟩
    · exact ⟨Δ⁻¹, Δ, 1, inv_mul_cancel₀ hΔ, by rw [inv_mul_cancel₀ hΔ]; simp, Or.inr rfl⟩
  have r0 : r ≠ 0 := fun h0 => by rw [h0, zero_mul] at hrD; exact zero_ne_one hrD
  set b : Fin 4 → ZMod p := fun i => z i - q * D with hb
  set v : ℤ := 4 * q + 2 * e with hvdef
  have hv : (v : ZMod p) = -(r * ∑ i, b i) := by
    simp only [hvdef, hb, Fin.sum_univ_four]
    rw [Fin.sum_univ_four] at mom
    push_cast
    have h2 : (2 : ZMod p) * (z 0 + z 1 + z 2 + z 3 + 2 * Δ) = 0 := by linear_combination mom
    have hz2 := (mul_eq_zero.1 h2).resolve_left (two_ne hp)
    linear_combination (-4 * (q : ZMod p)) * hrD - 2 * hrΔ + r * hz2
  have l1 : ∀ i, ProjectivePlane.lamp r (b i) (z i) = q := fun i =>
    lamp_nat (by omega) (by simp only [hb]; linear_combination (q : ZMod p) * hrD)
  have l2 : ∀ i, ProjectivePlane.lamp r (b i) (z i + Δ) = ((q + e : ℕ) : ℤ) := fun i =>
    lamp_nat (by rcases he with rfl | rfl <;> omega)
      (by simp only [hb]; push_cast; linear_combination (q : ZMod p) * hrD + hrΔ)
  set U1 := ∑ i ∈ range p, (i : ℤ)
  set U2 := ∑ i ∈ range p, (i : ℤ) ^ 2
  have hU1 := range_s1 p
  have hU2 := range_s2 p
  have hhi : ∀ i u, h i u = 2 + p * tp (z i) (z i + Δ) u := fun i u => by
    rw [hh i, hz i]
  have X : ∀ i, ProjectivePlane.mo1 r (h i) (b i) = 2 * U1 + p * (2 * q + e) := fun i => by
    rw [mo1_tp (hhi i), l1, l2, sum_lamp (fun t => t) r0]; push_cast; ring
  have Y : ∀ i, ProjectivePlane.mo2 r (h i) (b i) = 2 * U2 + p * (q ^ 2 + (q + e) ^ 2) := fun i => by
    rw [mo2_tp (hhi i), l1, l2, sum_lamp (fun t => t ^ 2) r0]; push_cast; ring
  have H := hmo r b v hv
  rw [X, X, X, X, Y, Y, Y, Y] at H
  unfold ProjectivePlane.mov at H
  push_cast at H
  have hq2 : (2 : ℤ) ≤ q := by exact_mod_cast q2
  rcases hq with hq | hq <;> rcases he with rfl | rfl
  · have hP : (p : ℤ) = 4 * q + 1 := by exact_mod_cast hq
    have u1 : U1 = 2 * q * (4 * q + 1) := by
      have : 2 * U1 = 2 * (2 * q * (4 * q + 1)) := by rw [hU1, hP]; ring
      linarith
    rw [u1, hvdef] at H
    rw [hP] at H hU2
    have : 3 * (0 : ℤ) ≤ -16 * q * (q + 2) * (4 * q + 1) ^ 2 := by
      push_cast at H; linear_combination 3 * H + (16 * (4 * (q : ℤ) + 1)) * hU2
    nlinarith [sq_nonneg (4 * (q : ℤ) + 1)]
  · have hP : (p : ℤ) = 4 * q + 1 := by exact_mod_cast hq
    have u1 : U1 = 2 * q * (4 * q + 1) := by
      have : 2 * U1 = 2 * (2 * q * (4 * q + 1)) := by rw [hU1, hP]; ring
      linarith
    rw [u1, hvdef] at H
    rw [hP] at H hU2
    have : 3 * (0 : ℤ) ≤ -4 * (4 * q + 1) ^ 2 * (4 * q ^ 2 + 20 * q - 33) := by
      push_cast at H; linear_combination 3 * H + (16 * (4 * (q : ℤ) + 1)) * hU2
    have a : (0 : ℤ) < 4 * q ^ 2 + 20 * q - 33 := by nlinarith
    have b : (0 : ℤ) < (4 * q + 1) ^ 2 := by positivity
    nlinarith [mul_pos b a]
  · have hP : (p : ℤ) = 4 * q + 3 := by exact_mod_cast hq
    have u1 : U1 = (2 * q + 1) * (4 * q + 3) := by
      have : 2 * U1 = 2 * ((2 * q + 1) * (4 * q + 3)) := by rw [hU1, hP]; ring
      linarith
    rw [u1, hvdef] at H
    rw [hP] at H hU2
    have : 3 * (0 : ℤ) ≤ -16 * (q - 1) * (q + 1) * (4 * q + 3) ^ 2 := by
      push_cast at H; linear_combination 3 * H + (16 * (4 * (q : ℤ) + 3)) * hU2
    have a : (0 : ℤ) < (q - 1) * (q + 1) := by nlinarith
    have b : (0 : ℤ) < (4 * q + 3) ^ 2 := by positivity
    nlinarith [mul_pos a b]
  · have hP : (p : ℤ) = 4 * q + 3 := by exact_mod_cast hq
    have u1 : U1 = (2 * q + 1) * (4 * q + 3) := by
      have : 2 * U1 = 2 * ((2 * q + 1) * (4 * q + 3)) := by rw [hU1, hP]; ring
      linarith
    rw [u1, hvdef] at H
    rw [hP] at H hU2
    have : 3 * (0 : ℤ) ≤ -4 * (4 * q + 3) ^ 2 * (4 * q ^ 2 + 12 * q - 1) := by
      push_cast at H; linear_combination 3 * H + (16 * (4 * (q : ℤ) + 3)) * hU2
    have a : (0 : ℤ) < 4 * q ^ 2 + 12 * q - 1 := by nlinarith
    have b : (0 : ℤ) < (4 * q + 3) ^ 2 := by positivity
    nlinarith [mul_pos b a]

end TabGen

end MC
