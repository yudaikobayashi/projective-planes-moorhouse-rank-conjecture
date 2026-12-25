import MC.Z5

/-!
# The group ring `ℤ[C_5]` without roots of unity

Functions `a : ZMod 5 → ℤ` with the cyclic convolution `conv`. Instead of the values `a(ζ)` at the
fifth roots of unity we use `|a(ζ)|² = (A₀ − A₂) + (A₁ − A₂) τ`, where `A_d` is the autocorrelation
of `a` and `τ = ζ + ζ⁻¹ = (√5 − 1)/2`, `τ² = 1 − τ`. The map `phi a = E1 a + E2 a · τ ∈ ℝ` is
multiplicative for the convolution (a polynomial identity), invariant under reflection, and
vanishes exactly on the constant functions. Since `τ` is irrational, `phi a` determines
`(E1 a, E2 a)`.

Consequences:
* `conv_const`: if `a ∗ b` is constant then `a` or `b` is constant (the ideal of the constant
  functions is prime). This replaces "`S(f) = 0` iff `f` is balanced" in Lemma 3.1.
* `homometric`: the three convolution identities of §3.3 force `E1`, `E2` to agree on the four
  functions (Lemma 5.1).
-/

namespace MC.R5

def S5 {M : Type*} [AddCommMonoid M] (f : ZMod 5 → M) : M := f 0 + f 1 + f 2 + f 3 + f 4

def conv (x y : ZMod 5 → ℤ) (s : ZMod 5) : ℤ := S5 fun u => x u * y (s - u)

/-- autocorrelation -/
def ac (a : ZMod 5 → ℤ) (d : ZMod 5) : ℤ := S5 fun c => a c * a (c + d)

def E1 (a : ZMod 5 → ℤ) : ℤ := ac a 0 - ac a 2

def E2 (a : ZMod 5 → ℤ) : ℤ := ac a 1 - ac a 2

lemma e_mul1 (a b : ZMod 5 → ℤ) : E1 (conv a b) = E1 a * E1 b + E2 a * E2 b := by
  simp only [E1, E2, ac, conv, S5, z5]; ring

lemma e_mul2 (a b : ZMod 5 → ℤ) : E2 (conv a b) = E1 a * E2 b + E2 a * E1 b - E2 a * E2 b := by
  simp only [E1, E2, ac, conv, S5, z5]; ring

lemma e_neg (a b : ZMod 5 → ℤ) (h : ∀ s, a s = b (-s)) : E1 a = E1 b ∧ E2 a = E2 b := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
  simp only [z5] at h0 h1 h2 h3 h4
  constructor <;> simp only [E1, E2, ac, S5, z5, h0, h1, h2, h3, h4] <;> ring

lemma e_const (a : ZMod 5 → ℤ) (h : ∀ s, a s = a 0) : E1 a = 0 ∧ E2 a = 0 := by
  have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
  constructor <;> simp only [E1, E2, ac, S5, z5, h1, h2, h3, h4]

/-- `2 E1 − E2 = ½ ∑_{i<j} (a_i − a_j)²`. -/
lemma trace_eq (a : ZMod 5 → ℤ) : 2 * (2 * E1 a - E2 a) =
    (a 0 - a 1) ^ 2 + (a 0 - a 2) ^ 2 + (a 0 - a 3) ^ 2 + (a 0 - a 4) ^ 2 + (a 1 - a 2) ^ 2 +
    (a 1 - a 3) ^ 2 + (a 1 - a 4) ^ 2 + (a 2 - a 3) ^ 2 + (a 2 - a 4) ^ 2 + (a 3 - a 4) ^ 2 := by
  simp only [E1, E2, ac, S5, z5]; ring

lemma trace_nonneg (a : ZMod 5 → ℤ) : 0 ≤ 2 * E1 a - E2 a := by
  have := trace_eq a
  nlinarith [sq_nonneg (a 0 - a 1), sq_nonneg (a 0 - a 2), sq_nonneg (a 0 - a 3),
    sq_nonneg (a 0 - a 4), sq_nonneg (a 1 - a 2), sq_nonneg (a 1 - a 3), sq_nonneg (a 1 - a 4),
    sq_nonneg (a 2 - a 3), sq_nonneg (a 2 - a 4), sq_nonneg (a 3 - a 4)]

lemma const_of_trace (a : ZMod 5 → ℤ) (h : 2 * E1 a - E2 a = 0) : ∀ s, a s = a 0 := by
  have := trace_eq a
  rw [h] at this
  have k1 : (a 0 - a 1) ^ 2 = 0 := by
    nlinarith [sq_nonneg (a 0 - a 1), sq_nonneg (a 0 - a 2), sq_nonneg (a 0 - a 3),
    sq_nonneg (a 0 - a 4), sq_nonneg (a 1 - a 2), sq_nonneg (a 1 - a 3), sq_nonneg (a 1 - a 4),
    sq_nonneg (a 2 - a 3), sq_nonneg (a 2 - a 4), sq_nonneg (a 3 - a 4)]
  have k2 : (a 0 - a 2) ^ 2 = 0 := by
    nlinarith [sq_nonneg (a 0 - a 1), sq_nonneg (a 0 - a 2), sq_nonneg (a 0 - a 3),
    sq_nonneg (a 0 - a 4), sq_nonneg (a 1 - a 2), sq_nonneg (a 1 - a 3), sq_nonneg (a 1 - a 4),
    sq_nonneg (a 2 - a 3), sq_nonneg (a 2 - a 4), sq_nonneg (a 3 - a 4)]
  have k3 : (a 0 - a 3) ^ 2 = 0 := by
    nlinarith [sq_nonneg (a 0 - a 1), sq_nonneg (a 0 - a 2), sq_nonneg (a 0 - a 3),
    sq_nonneg (a 0 - a 4), sq_nonneg (a 1 - a 2), sq_nonneg (a 1 - a 3), sq_nonneg (a 1 - a 4),
    sq_nonneg (a 2 - a 3), sq_nonneg (a 2 - a 4), sq_nonneg (a 3 - a 4)]
  have k4 : (a 0 - a 4) ^ 2 = 0 := by
    nlinarith [sq_nonneg (a 0 - a 1), sq_nonneg (a 0 - a 2), sq_nonneg (a 0 - a 3),
    sq_nonneg (a 0 - a 4), sq_nonneg (a 1 - a 2), sq_nonneg (a 1 - a 3), sq_nonneg (a 1 - a 4),
    sq_nonneg (a 2 - a 3), sq_nonneg (a 2 - a 4), sq_nonneg (a 3 - a 4)]
  have j1 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 k1
  have j2 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 k2
  have j3 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 k3
  have j4 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 k4
  rw [forall_z5]
  exact ⟨rfl, by linarith, by linarith, by linarith, by linarith⟩

/-- `τ = (√5 − 1)/2`. -/
noncomputable def tau : ℝ := (Real.sqrt 5 - 1) / 2

lemma tau_sq : tau * tau = 1 - tau := by
  have h : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  unfold tau
  nlinarith

lemma tau_indep (x y : ℤ) (h : (x : ℝ) + y * tau = 0) : x = 0 ∧ y = 0 := by
  have hirr : Irrational (Real.sqrt 5) := by
    have := Nat.Prime.irrational_sqrt (p := 5) (by norm_num)
    simpa using this
  have hy : y = 0 := by
    by_contra hy
    have hy' : (y : ℝ) ≠ 0 := by exact_mod_cast hy
    apply hirr.ne_rat (((y : ℚ) - 2 * x) / y)
    have e : Real.sqrt 5 = 2 * tau + 1 := by unfold tau; ring
    rw [e]
    push_cast
    rw [eq_div_iff hy']
    linear_combination (2 : ℝ) * h
  subst hy
  refine ⟨?_, rfl⟩
  have : (x : ℝ) = 0 := by simpa using h
  exact_mod_cast this

noncomputable def phi (a : ZMod 5 → ℤ) : ℝ := (E1 a : ℝ) + (E2 a : ℝ) * tau

lemma phi_conv (a b : ZMod 5 → ℤ) : phi (conv a b) = phi a * phi b := by
  unfold phi
  rw [e_mul1, e_mul2]
  push_cast
  linear_combination (-(E2 a : ℝ) * (E2 b : ℝ)) * tau_sq

lemma phi_eq (a b : ZMod 5 → ℤ) (h : phi a = phi b) : E1 a = E1 b ∧ E2 a = E2 b := by
  have := tau_indep (E1 a - E1 b) (E2 a - E2 b) (by
    unfold phi at h; push_cast; linear_combination h)
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

lemma phi_eq_neg (a b : ZMod 5 → ℤ) (h : phi a = -phi b) : E1 a = -E1 b ∧ E2 a = -E2 b := by
  have := tau_indep (E1 a + E1 b) (E2 a + E2 b) (by
    unfold phi at h; push_cast; linear_combination h)
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

lemma phi_const (a : ZMod 5 → ℤ) (h : ∀ s, a s = a 0) : phi a = 0 := by
  unfold phi; rw [(e_const a h).1, (e_const a h).2]; simp

lemma const_of_phi (a : ZMod 5 → ℤ) (h : phi a = 0) : ∀ s, a s = a 0 := by
  have := tau_indep (E1 a) (E2 a) h
  exact const_of_trace a (by rw [this.1, this.2]; rfl)

/-- The constant functions form a prime ideal for the convolution. -/
theorem conv_const (a b : ZMod 5 → ℤ) (h : ∀ s, conv a b s = conv a b 0) :
    (∀ s, a s = a 0) ∨ (∀ s, b s = b 0) := by
  have := phi_const _ h
  rw [phi_conv] at this
  rcases mul_eq_zero.1 this with h | h
  · exact Or.inl (const_of_phi a h)
  · exact Or.inr (const_of_phi b h)

lemma phi_refl (a b : ZMod 5 → ℤ) (h : ∀ s, a s = b (-s)) : phi a = phi b := by
  unfold phi; rw [(e_neg a b h).1, (e_neg a b h).2]

/-- **Lemma 5.1 (homometry)** in the form used: the three convolution identities force
`(E1, E2)` to agree. -/
theorem homometric (g0 g1 g2 g3 : ZMod 5 → ℤ)
    (n0 : ¬ ∀ s, g0 s = g0 0) (n1 : ¬ ∀ s, g1 s = g1 0) (n2 : ¬ ∀ s, g2 s = g2 0)
    (n3 : ¬ ∀ s, g3 s = g3 0)
    (c1 : ∀ s, conv g0 g1 s = conv g2 g3 (-s)) (c2 : ∀ s, conv g0 g2 s = conv g1 g3 (-s))
    (c3 : ∀ s, conv g0 g3 s = conv g1 g2 (-s)) :
    (E1 g1 = E1 g0 ∧ E2 g1 = E2 g0) ∧ (E1 g2 = E1 g0 ∧ E2 g2 = E2 g0) ∧
      (E1 g3 = E1 g0 ∧ E2 g3 = E2 g0) := by
  have p1 := phi_refl _ _ c1
  have p2 := phi_refl _ _ c2
  have p3 := phi_refl _ _ c3
  rw [phi_conv, phi_conv] at p1 p2 p3
  have z0 : phi g0 ≠ 0 := fun h => n0 (const_of_phi _ h)
  have z1 : phi g1 ≠ 0 := fun h => n1 (const_of_phi _ h)
  have z2 : phi g2 ≠ 0 := fun h => n2 (const_of_phi _ h)
  have z3 : phi g3 ≠ 0 := fun h => n3 (const_of_phi _ h)
  have pos : ∀ g : ZMod 5 → ℤ, (¬ ∀ s, g s = g 0) → 0 < 2 * E1 g - E2 g := fun g hg =>
    lt_of_le_of_ne (trace_nonneg g) (fun h => hg (const_of_trace g h.symm))
  -- two functions with equal squares of `phi`
  have key : ∀ g h : ZMod 5 → ℤ, (¬ ∀ s, g s = g 0) → (¬ ∀ s, h s = h 0) →
      phi g ^ 2 = phi h ^ 2 → E1 g = E1 h ∧ E2 g = E2 h := by
    intro g h hg hh e
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 e with e | e
    · exact phi_eq g h e
    · have := phi_eq_neg g h e
      have a := pos g hg
      have b := pos h hh
      rw [this.1, this.2] at a
      exact absurd a (by linarith)
  have s3 : phi g0 ^ 2 = phi g3 ^ 2 := by
    have : phi g0 ^ 2 * (phi g1 * phi g2) = phi g3 ^ 2 * (phi g1 * phi g2) := by
      linear_combination (phi g0 * phi g2) * p1 + (phi g2 * phi g3) * p2
    exact mul_right_cancel₀ (mul_ne_zero z1 z2) this
  have s2 : phi g0 ^ 2 = phi g2 ^ 2 := by
    have : phi g0 ^ 2 * (phi g1 * phi g3) = phi g2 ^ 2 * (phi g1 * phi g3) := by
      linear_combination (phi g0 * phi g3) * p1 + (phi g2 * phi g3) * p3
    exact mul_right_cancel₀ (mul_ne_zero z1 z3) this
  have s1 : phi g0 ^ 2 = phi g1 ^ 2 := by
    have : phi g0 ^ 2 * (phi g2 * phi g3) = phi g1 ^ 2 * (phi g2 * phi g3) := by
      linear_combination (phi g0 * phi g3) * p2 + (phi g1 * phi g3) * p3
    exact mul_right_cancel₀ (mul_ne_zero z2 z3) this
  have k1 := key g0 g1 n0 n1 s1
  have k2 := key g0 g2 n0 n2 s2
  have k3 := key g0 g3 n0 n3 s3
  exact ⟨⟨k1.1.symm, k1.2.symm⟩, ⟨k2.1.symm, k2.2.symm⟩, ⟨k3.1.symm, k3.2.symm⟩⟩

end MC.R5
