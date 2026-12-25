import Mathlib

/-!
# Cyclic convolution on `ZMod p`, for every prime `p`

Functions `a : ZMod p → ℤ` with the cyclic convolution `conv`, and `S a = ∑ a_u ζ^u ∈ ℂ`
(`ζ = exp(2πi/p)`, through `ZMod.stdAddChar`).

* `const_of_S`: `S a = 0` only for constant `a` (irreducibility of the cyclotomic polynomial).
* `conv_const`: if `a ∗ b` is constant, then `a` or `b` is constant (Lemma 3.1).
* `homometric`: the three convolution identities of §3.3 give equal `|S|²` for the four functions, so
  their autocorrelations `corr` differ by constants (Lemma 5.1).
* `const_of_conv_const`: over `F_p`, if `F ∗ h` is constant and `∑ F ≠ 0`, then `h` is constant
  (`F` is a unit of `F_p[C_p]`, because `F^p = ∑ F`).
-/

open Finset

namespace MC.CycP

variable {p : ℕ} [Fact p.Prime]

def conv {R : Type*} [CommRing R] (x y : ZMod p → R) (s : ZMod p) : R := ∑ u, x u * y (s - u)

/-- autocorrelation -/
def corr (a : ZMod p → ℤ) (d : ZMod p) : ℤ := ∑ c, a c * a (c + d)

noncomputable def S (a : ZMod p → ℤ) : ℂ := ∑ u, (a u : ℂ) * ZMod.stdAddChar u

lemma S_conv (a b : ZMod p → ℤ) : S (conv a b) = S a * S b := by
  unfold S conv
  rw [Finset.sum_mul_sum]
  simp only [Int.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [← Equiv.sum_comp (Equiv.subRight u) (fun v => (a u : ℂ) * ZMod.stdAddChar u *
    ((b v : ℂ) * ZMod.stdAddChar v))]
  apply Finset.sum_congr rfl
  intro s _
  have : ZMod.stdAddChar s = ZMod.stdAddChar u * ZMod.stdAddChar (s - u) := by
    rw [← AddChar.map_add_eq_mul]; congr 1; ring
  simp only [Equiv.subRight_apply]
  rw [this]; push_cast; ring

lemma S_neg (a b : ZMod p → ℤ) (h : ∀ s, a s = b (-s)) : S a = (starRingEnd ℂ) (S b) := by
  unfold S
  rw [map_sum, ← Equiv.sum_comp (Equiv.neg (ZMod p))]
  apply Finset.sum_congr rfl
  intro u _
  simp only [Equiv.neg_apply, map_mul, map_intCast, h, neg_neg, AddChar.map_neg_eq_conj]

lemma S_const (a : ZMod p → ℤ) (h : ∀ s, a s = a 0) : S a = 0 := by
  unfold S
  rw [Finset.sum_congr rfl (fun u _ => by rw [h u]), ← Finset.mul_sum]
  have := AddChar.sum_eq_zero_of_ne_one (ψ := (ZMod.stdAddChar : AddChar (ZMod p) ℂ)) (by
    intro h
    have h1 := (ZMod.isPrimitive_stdAddChar p) (a := 1) one_ne_zero
    apply h1
    rw [h]; ext x; simp)
  rw [this, mul_zero]

lemma const_of_S (a : ZMod p → ℤ) (h : S a = 0) : ∀ s, a s = a 0 := by
  have hp : p.Prime := Fact.out
  set ζ : ℂ := ZMod.stdAddChar (1 : ZMod p) with hζ
  have hz : ζ = Complex.exp (2 * Real.pi * Complex.I / p) := by
    have := ZMod.stdAddChar_coe (N := p) 1
    simp only [Int.cast_one, mul_one] at this
    exact this
  have hprim : IsPrimitiveRoot ζ p := by
    rw [hz]; exact Complex.isPrimitiveRoot_exp p hp.ne_zero
  have hu : ∀ u : ZMod p, ZMod.stdAddChar u = ζ ^ u.val := by
    intro u
    rw [hζ, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  set f : Polynomial ℚ := ∑ i ∈ range p, Polynomial.C ((a (i : ZMod p) : ℚ)) * Polynomial.X ^ i
    with hf
  have h0 : Polynomial.aeval ζ f = 0 := by
    rw [hf, map_sum, ← h]
    unfold S
    symm
    apply Finset.sum_bij (fun (u : ZMod p) _ => u.val)
    · intro u _; exact Finset.mem_range.2 (ZMod.val_lt u)
    · intro u _ v _ e; exact ZMod.val_injective p e
    · intro i hi
      exact ⟨(i : ZMod p), Finset.mem_univ _, ZMod.val_cast_of_lt (Finset.mem_range.1 hi)⟩
    · intro u _
      rw [hu]; simp
  have hd : Polynomial.cyclotomic p ℚ ∣ f := by
    rw [Polynomial.cyclotomic_eq_minpoly_rat hprim hp.pos]
    exact minpoly.dvd ℚ ζ h0
  have coef : ∀ i < p, f.coeff i = a (i : ZMod p) := by
    intro i hi
    rw [hf, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp [hi]
  have hdeg : f.natDegree ≤ p - 1 := by
    rw [hf]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i hi
    have := Finset.mem_range.1 hi
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  obtain ⟨g, hg⟩ := hd
  have hmon := Polynomial.cyclotomic.monic p ℚ
  have hgdeg : g.natDegree = 0 := by
    by_cases hg0 : g = 0
    · simp [hg0]
    · have := hmon.natDegree_mul' hg0
      rw [← hg, Polynomial.natDegree_cyclotomic, Nat.totient_prime hp] at this
      omega
  have cc : ∀ i < p, f.coeff i = g.coeff 0 := by
    intro i hi
    rw [Polynomial.eq_C_of_natDegree_eq_zero hgdeg] at hg
    rw [hg, Polynomial.coeff_mul_C, Polynomial.cyclotomic_prime, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_X_pow]
    rw [Finset.sum_ite_eq]
    simp [hi]
  intro s
  have e1 := (coef s.val (ZMod.val_lt s)).symm.trans (cc _ (ZMod.val_lt s))
  have e2 := (coef 0 hp.pos).symm.trans (cc _ hp.pos)
  rw [ZMod.natCast_zmod_val] at e1
  rw [Nat.cast_zero] at e2
  exact_mod_cast e1.trans e2.symm

lemma S_eq_zero (a : ZMod p → ℤ) : S a = 0 ↔ ∀ s, a s = a 0 := ⟨const_of_S a, S_const a⟩

/-- The constant functions form a prime ideal for the convolution. -/
theorem conv_const (a b : ZMod p → ℤ) (h : ∀ s, conv a b s = conv a b 0) :
    (∀ s, a s = a 0) ∨ (∀ s, b s = b 0) := by
  have := S_const _ h
  rw [S_conv] at this
  exact (mul_eq_zero.1 this).imp (const_of_S a) (const_of_S b)

lemma S_corr (a : ZMod p → ℤ) : S (corr a) = (starRingEnd ℂ) (S a) * S a := by
  have : corr a = conv (fun u => a (-u)) a := by
    funext d
    unfold corr conv
    rw [← Equiv.sum_comp (Equiv.neg (ZMod p))]
    apply Finset.sum_congr rfl
    intro u _
    simp only [Equiv.neg_apply]
    rw [show -u + d = d - u by ring]
  rw [this, S_conv, S_neg (fun u => a (-u)) a (fun _ => rfl)]

lemma S_sub (a b : ZMod p → ℤ) : S (fun u => a u - b u) = S a - S b := by
  unfold S; rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun u _ => by push_cast; ring

lemma corr_of_norm (a b : ZMod p → ℤ) (h : ‖S a‖ = ‖S b‖) (d : ZMod p) :
    corr a d - corr a 0 = corr b d - corr b 0 := by
  have e : S (fun u => corr a u - corr b u) = 0 := by
    rw [S_sub, S_corr, S_corr, mul_comm, mul_comm _ (S b), Complex.mul_conj, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, h, sub_self]
  have := const_of_S _ e d
  linarith

/-- **Lemma 5.1 (homometry)**: the three convolution identities of a relation of a 4-net make the
autocorrelations of the four (non-constant) multiplicity functions agree up to a constant. -/
theorem homometric (g : Fin 4 → ZMod p → ℤ) (nc : ∀ i, ¬ ∀ s, g i s = g i 0)
    (hc : ∀ i j k l : Fin 4, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l → ∀ s,
      conv (g i) (g j) s = conv (g k) (g l) (-s)) (i j : Fin 4) (d : ZMod p) :
    corr (g i) d - corr (g i) 0 = corr (g j) d - corr (g j) 0 := by
  have N : ∀ i j k l : Fin 4, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ‖S (g i)‖ * ‖S (g j)‖ = ‖S (g k)‖ * ‖S (g l)‖ := by
    intro i j k l h1 h2 h3 h4 h5 h6
    have := congrArg norm (S_neg _ _ (hc i j k l h1 h2 h3 h4 h5 h6))
    rwa [S_conv, S_conv, map_mul, norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj] at this
  have pos : ∀ i, 0 < ‖S (g i)‖ := fun i =>
    norm_pos_iff.2 (fun h => nc i (const_of_S _ h))
  apply corr_of_norm
  by_cases hij : i = j
  · rw [hij]
  · obtain ⟨k, l, h1, h2, h3, h4, h5⟩ : ∃ k l : Fin 4, i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l := by
      revert i j; decide
    have e1 := N i k j l h1 hij h2 (Ne.symm h3) h5 h4
    have e2 := N i l j k h2 hij h1 (Ne.symm h4) (Ne.symm h5) h3
    have pk := pos k
    have pl := pos l
    have pi := pos i
    have pj := pos j
    have : ‖S (g i)‖ ^ 2 = ‖S (g j)‖ ^ 2 := by
      have : ‖S (g i)‖ ^ 2 * (‖S (g k)‖ * ‖S (g l)‖) = ‖S (g j)‖ ^ 2 * (‖S (g k)‖ * ‖S (g l)‖) := by
        linear_combination (‖S (g i)‖ * ‖S (g l)‖) * e1 + (‖S (g j)‖ * ‖S (g l)‖) * e2
      exact mul_right_cancel₀ (mul_pos pk pl).ne' this
    exact (sq_eq_sq₀ pi.le pj.le).1 this

/-! ## Units of `F_p[C_p]` -/

/-- `x` as an element of the group algebra. -/
noncomputable def el (x : ZMod p → ZMod p) : AddMonoidAlgebra (ZMod p) (ZMod p) :=
  ∑ u, AddMonoidAlgebra.single u (x u)

lemma el_apply (x : ZMod p → ZMod p) (s : ZMod p) : (el x).coeff s = x s := by
  classical
  unfold el
  simp [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finsupp.single_apply]

lemma el_conv (x y : ZMod p → ZMod p) : el x * el y = el (conv x y) := by
  unfold el conv
  rw [Finset.sum_mul_sum]
  simp only [AddMonoidAlgebra.single_mul_single]
  have : ∀ s : ZMod p, (AddMonoidAlgebra.single s (∑ u, x u * y (s - u)) :
      AddMonoidAlgebra (ZMod p) (ZMod p)) = ∑ u, AddMonoidAlgebra.single s (x u * y (s - u)) :=
    fun s => map_sum (AddMonoidAlgebra.singleAddHom s) _ _
  simp only [this]
  rw [Finset.sum_comm (f := fun s u => AddMonoidAlgebra.single s (x u * y (s - u)))]
  apply Finset.sum_congr rfl
  intro u _
  symm
  rw [← Equiv.sum_comp (Equiv.addLeft u)]
  apply Finset.sum_congr rfl
  intro v _
  simp

lemma el_pow (x : ZMod p → ZMod p) :
    el x ^ p = algebraMap (ZMod p) (AddMonoidAlgebra (ZMod p) (ZMod p)) (∑ u, x u) := by
  have : CharP (AddMonoidAlgebra (ZMod p) (ZMod p)) p := charP_of_injective_algebraMap
    (algebraMap (ZMod p) (AddMonoidAlgebra (ZMod p) (ZMod p))).injective p
  unfold el
  rw [sum_pow_char, map_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [AddMonoidAlgebra.single_pow, ZMod.pow_card, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  simp

/-- Over `F_p`: if `F ∗ h` is constant and `∑ F ≠ 0`, then `h` is constant. -/
theorem const_of_conv_const (F h : ZMod p → ZMod p) (hF : ∑ u, F u ≠ 0)
    (hc : ∀ s, conv F h s = conv F h 0) : ∀ s, h s = h 0 := by
  -- `h' = h − c / ∑ F` satisfies `F ∗ h' = 0`
  set c := conv F h 0 with hcdef
  set σ := ∑ u, F u with hσ
  set h' : ZMod p → ZMod p := fun s => h s - c / σ with hh'
  have e0 : el F * el h' = 0 := by
    rw [el_conv]
    have : conv F h' = fun _ => 0 := by
      funext s
      have := hc s
      unfold conv at this ⊢
      simp only [hh', mul_sub, Finset.sum_sub_distrib, this, ← Finset.sum_mul, ← hσ]
      field_simp; ring
    rw [this]; unfold el; simp
  have e1 : el F ^ p * el h' = 0 := by
    obtain ⟨q, hq⟩ : ∃ q, q + 1 = p := ⟨p - 1, by have := (Fact.out : p.Prime).pos; omega⟩
    have : ∀ k, k = q + 1 → el F ^ k * el h' = 0 := by
      rintro k rfl
      rw [pow_succ, mul_assoc, e0, mul_zero]
    exact this p hq.symm
  rw [el_pow, ← hσ, ← Algebra.smul_def] at e1
  have e2 : el h' = 0 := (smul_eq_zero.1 e1).resolve_left hF
  have : ∀ s, h s = c / σ := by
    intro s
    have := el_apply h' s
    rw [e2] at this
    exact (sub_eq_zero.1 this.symm)
  intro s; rw [this s, this 0]

end MC.CycP
