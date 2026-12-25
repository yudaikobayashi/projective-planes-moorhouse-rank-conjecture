import MC.CycP

/-!
# Degrees mod `p` by differences, and the top-degree argument (replaces Lemma 8.1 / Prop. 8.2)

For `f : F_p → F_p` let `J` be the least `j` with `Δ^{j+1} f = 0` (`Δ = D 1`, `Δ^p = 0`). Then
`Δ^J f` is a constant `λ`, nonzero if `J ≥ 1`.

* `lemQ`: for `a, b : F_p → ℤ` with sum `0`, constant mod `p` (values `α`, `β`) and
  `S (corr a) = S (corr b)`, we get `α² = β²`. With `S (corr (Δ a)) = |1 − ζ|² S (corr a)` this
  compares the leading coefficients `λ` of two homometric functions. No valuations are used.
* `fam_const`: a family `h_s` (`s ∈ A`, `A` closed under `(x, y, z) ↦ y z / x`) whose sum along
  the lines `x + s y` is constant mod `p`, which is homometric and whose autocorrelation is
  invariant under the ratios `s / r`, is constant mod `p`. (The degree is common (`lemQ`), the
  ratios are `2J`-th roots of unity, so `|A| ≤ 2J`; the top-degree identities
  `∑_s λ_s s^i = 0` (`i ≤ J`) contradict a discrete Fourier transform on the ratios.)
-/

open Finset

namespace MC.DegP

variable {p : ℕ} [hp : Fact p.Prime]

/-! ## Differences -/

section diff

variable {R : Type*} [AddCommGroup R]

/-- The difference with step `c`. -/
def D (c : ZMod p) (f : ZMod p → R) : ZMod p → R := fun z => f (z + c) - f z

/-- `N_c f z = ∑_{t < c} f (z + t)`, so that `D c = N_c ∘ D 1`. -/
def Nc (c : ZMod p) (f : ZMod p → R) : ZMod p → R := fun z => ∑ t ∈ range c.val, f (z + t)

lemma D_eq_Nc (c : ZMod p) (f : ZMod p → R) : D c f = Nc c (D 1 f) := by
  funext z
  simp only [D, Nc]
  have := Finset.sum_range_sub (fun t : ℕ => f (z + t)) c.val
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, ZMod.natCast_zmod_val] at this
  rw [← this]
  apply Finset.sum_congr rfl
  intro t _
  rw [add_assoc]

lemma D1_Nc (c : ZMod p) : Function.Commute (D (R := R) (1 : ZMod p)) (Nc c) := by
  intro f
  funext z
  simp only [D, Nc]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t _
  rw [add_right_comm]

lemma D_comm (c d : ZMod p) : Function.Commute (D (R := R) c) (D d) := by
  intro f
  funext z
  simp only [D]
  rw [add_right_comm z c d]
  abel

lemma Dc_iter (c : ZMod p) (i : ℕ) (f : ZMod p → R) :
    (D c)^[i] f = (Nc c)^[i] ((D 1)^[i] f) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, D_eq_Nc, Function.iterate_succ_apply',
      Function.iterate_succ_apply', ((D1_Nc c).iterate_right i) ((D 1)^[i] f)]

lemma D_const (c : ZMod p) (x : R) : D c (fun _ => x) = fun _ => 0 := by
  funext z; simp [D]

lemma Diter_zero (c : ZMod p) (n : ℕ) : (D (R := R) c)^[n] (fun _ => 0) = fun _ => 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, D_const]

lemma Diter_const (c : ZMod p) (n : ℕ) (hn : 1 ≤ n) (x : R) :
    (D c)^[n] (fun _ => x) = fun _ => 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Function.iterate_succ_apply, D_const, Diter_zero]

lemma sum_D (c : ZMod p) (f : ZMod p → R) : ∑ z, D c f z = 0 := by
  simp only [D, Finset.sum_sub_distrib]
  rw [sub_eq_zero]
  exact Equiv.sum_comp (Equiv.addRight c) f

lemma sum_Diter (n : ℕ) (hn : 1 ≤ n) (f : ZMod p → R) : ∑ z, (D 1)^[n] f z = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Function.iterate_succ_apply']
  exact sum_D 1 _

end diff

lemma Nc_const (c x : ZMod p) : Nc c (fun _ => x) = fun _ => c * x := by
  funext z
  simp only [Nc, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ZMod.natCast_zmod_val]

lemma Nc_iter_const (c x : ZMod p) (i : ℕ) : (Nc c)^[i] (fun _ => x) = fun _ => c ^ i * x := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply', ih, Nc_const, pow_succ]; ring_nf

/-- The leading coefficients of the mixed differences. -/
lemma top (f : ZMod p → ZMod p) {J : ℕ} {x : ZMod p} (hJ : (D 1)^[J] f = fun _ => x) (c : ZMod p)
    {i : ℕ} (hi : i ≤ J) : (D 1)^[J - i] ((D c)^[i] f) = fun _ => c ^ i * x := by
  rw [Dc_iter c i f, ((D1_Nc c).iterate_iterate (J - i) i) _, ← Function.iterate_add_apply,
    Nat.sub_add_cancel hi, hJ, Nc_iter_const]

lemma D1_pow_p (f : ZMod p → ZMod p) : (D 1)^[p] f = fun _ => 0 := by
  funext y
  have e : (D (1 : ZMod p))^[p] f y = (fwdDiff (1 : ZMod p))^[p] f y := rfl
  rw [e, fwdDiff_iter_eq_sum_shift]
  have hpr : p.Prime := Fact.out
  have mid : ∀ k ∈ range (p - 1), ((-1 : ℤ) ^ (p - (k + 1)) * (p.choose (k + 1) : ℤ)) •
      f (y + (k + 1) • (1 : ZMod p)) = 0 := by
    intro k hk
    have hk' : k + 1 < p := by rw [Finset.mem_range] at hk; omega
    obtain ⟨e, he⟩ := hpr.dvd_choose_self (by omega) hk'
    rw [he, zsmul_eq_mul]
    push_cast
    rw [ZMod.natCast_self]
    ring
  have hq : p + 1 = (p - 1) + 1 + 1 := by have := hpr.one_lt; omega
  rw [hq, Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_eq_zero mid, zero_add,
    Nat.sub_add_cancel hpr.one_lt.le]
  simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, zero_smul, add_zero,
    Nat.sub_self, pow_zero, Nat.choose_self, one_smul, nsmul_eq_mul, ZMod.natCast_self, mul_one]
  rw [zsmul_eq_mul]
  push_cast
  rw [ZMod.pow_card]
  ring

lemma const_of_period1 {M : Type*} {h : ZMod p → M}
    (H : ∀ y, h (y + 1) = h y) (u : ZMod p) : h u = h 0 := by
  have : ∀ k : ℕ, h k = h 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [← ih, ← H (k : ZMod p)]; push_cast; rfl
  have e := this u.val
  rwa [ZMod.natCast_zmod_val] at e

/-- The degree: the least `J` with `Δ^{J+1} f = 0`; then `Δ^J f` is a constant, nonzero if
`J ≥ 1`, and `J = 0` iff `f` is constant. -/
lemma exists_deg (f : ZMod p → ZMod p) : ∃ (J : ℕ) (x : ZMod p), (D 1)^[J] f = (fun _ => x) ∧
    (D 1)^[J + 1] f = (fun _ => 0) ∧ (1 ≤ J → x ≠ 0) ∧ (J = 0 → ∀ u, f u = f 0) := by
  classical
  have ex : ∃ n, (D (1 : ZMod p))^[n + 1] f = fun _ => 0 := by
    refine ⟨p - 1, ?_⟩
    rw [Nat.sub_add_cancel (Fact.out : p.Prime).one_lt.le]
    exact D1_pow_p f
  set J := Nat.find ex with hJ
  have hJ1 : (D (1 : ZMod p))^[J + 1] f = fun _ => 0 := Nat.find_spec ex
  set g := (D (1 : ZMod p))^[J] f with hg
  have hg1 : D 1 g = fun _ => 0 := by rw [hg, ← Function.iterate_succ_apply' (D 1)]; exact hJ1
  have gc : ∀ z, g z = g 0 := by
    intro z
    apply const_of_period1
    intro y
    have := congrFun hg1 y
    simp only [D] at this
    exact sub_eq_zero.1 this
  refine ⟨J, g 0, funext gc, hJ1, fun h1 h0 => ?_, fun h0 u => ?_⟩
  · have : (D (1 : ZMod p))^[(J - 1) + 1] f = fun _ => 0 := by
      rw [Nat.sub_add_cancel h1, ← hg]
      funext z; rw [gc z, h0]
    have := Nat.find_min ex (show J - 1 < J by omega)
    contradiction
  · have : g = f := by rw [hg, h0]; rfl
    rw [← this]; exact gc u

/-! ## Integers -/

lemma cast_D (c : ZMod p) (h : ZMod p → ℤ) :
    (fun z => ((D c h z : ℤ) : ZMod p)) = D c (fun z => (h z : ZMod p)) := by
  funext z; simp [D]

lemma cast_Diter (c : ZMod p) (n : ℕ) (h : ZMod p → ℤ) :
    (fun z => (((D c)^[n] h z : ℤ) : ZMod p)) = (D c)^[n] (fun z => (h z : ZMod p)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, cast_D]

open CycP

lemma S_shift1 (a : ZMod p → ℤ) :
    S (fun z => a (z + 1)) = ZMod.stdAddChar (-1 : ZMod p) * S a := by
  unfold S
  rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.addRight (1 : ZMod p))
    (fun u => ZMod.stdAddChar (-1 : ZMod p) * ((a u : ℂ) * ZMod.stdAddChar u))]
  apply Finset.sum_congr rfl
  intro u _
  simp only [Equiv.coe_addRight]
  have : ZMod.stdAddChar (-1 : ZMod p) * ZMod.stdAddChar (u + 1) = ZMod.stdAddChar u := by
    rw [← AddChar.map_add_eq_mul]; congr 1; ring
  rw [← this]; ring

lemma S_D1 (a : ZMod p → ℤ) : S (D 1 a) = (ZMod.stdAddChar (-1 : ZMod p) - 1) * S a := by
  have : D 1 a = fun z => a (z + 1) - a z := rfl
  rw [this, S_sub, S_shift1]; ring

lemma S_corr_D1 {a b : ZMod p → ℤ} (h : S (corr a) = S (corr b)) :
    S (corr (D 1 a)) = S (corr (D 1 b)) := by
  rw [S_corr, S_corr, S_D1, S_D1, map_mul, map_mul]
  rw [S_corr, S_corr] at h
  linear_combination ((starRingEnd ℂ) (ZMod.stdAddChar (-1 : ZMod p) - 1) *
    (ZMod.stdAddChar (-1 : ZMod p) - 1)) * h

lemma S_corr_Diter {a b : ZMod p → ℤ} (h : S (corr a) = S (corr b)) (n : ℕ) :
    S (corr ((D 1)^[n] a)) = S (corr ((D 1)^[n] b)) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact S_corr_D1 ih

lemma S_affine (K c : ℤ) (x : ZMod p → ℤ) : S (fun u => K + c * x u) = c * S x := by
  have h1 : S (p := p) (fun _ => K) = 0 := S_const _ (fun _ => rfl)
  unfold S at h1 ⊢
  simp only [Int.cast_add, Int.cast_mul, add_mul, Finset.sum_add_distrib, h1, zero_add,
    Finset.mul_sum]
  apply Finset.sum_congr rfl; intro u _; ring

lemma sum_corr (g : ZMod p → ℤ) : ∑ d, corr g d = (∑ u, g u) ^ 2 := by
  unfold corr
  rw [Finset.sum_comm, sq, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro c _
  rw [← Finset.mul_sum]
  congr 1
  exact Equiv.sum_comp (Equiv.addLeft c) g

lemma S_eq_of_corr {a b : ZMod p → ℤ} (h : ∀ d, corr a d - corr a 0 = corr b d - corr b 0) :
    S (corr a) = S (corr b) := by
  have : S (fun d => corr a d - corr b d) = 0 :=
    S_const _ (fun d => by linear_combination h d)
  rw [S_sub] at this
  exact sub_eq_zero.1 this

/-- **Lemma Q.** -/
theorem lemQ (a b : ZMod p → ℤ) (ha : ∑ u, a u = 0) (hb : ∑ u, b u = 0) {α β : ZMod p}
    (ha' : ∀ y, (a y : ZMod p) = α) (hb' : ∀ y, (b y : ZMod p) = β)
    (hS : S (corr a) = S (corr b)) : α ^ 2 = β ^ 2 := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have dec : ∀ (a : ZMod p → ℤ) (α : ZMod p), (∀ y, (a y : ZMod p) = α) →
      ∃ g : ZMod p → ℤ, ∀ y, a y = a 0 + p * g y := by
    intro a α h
    refine ⟨fun y => (a y - a 0) / p, fun y => ?_⟩
    have hd : (p : ℤ) ∣ a y - a 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (by push_cast; rw [h, h]; ring)
    rw [Int.mul_ediv_cancel' hd]; ring
  obtain ⟨ga, hga⟩ := dec a α ha'
  obtain ⟨gb, hgb⟩ := dec b β hb'
  have cform : ∀ (a g : ZMod p → ℤ), (∀ y, a y = a 0 + p * g y) →
      corr a = fun d => (p * a 0 ^ 2 + 2 * a 0 * p * ∑ u, g u) + (p : ℤ) ^ 2 * corr g d := by
    intro a g hg
    funext d
    unfold corr
    have sh : ∑ c, g (c + d) = ∑ u, g u := Equiv.sum_comp (Equiv.addRight d) g
    have : ∀ c, a c * a (c + d) =
        a 0 ^ 2 + a 0 * p * g c + a 0 * p * g (c + d) + (p : ℤ) ^ 2 * (g c * g (c + d)) := by
      intro c; rw [hg c, hg (c + d)]; ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, sh, Finset.sum_const,
      Finset.card_univ, ZMod.card, nsmul_eq_mul]
    ring
  have Sa := cform a ga hga
  have Sb := cform b gb hgb
  rw [Sa, Sb, S_affine, S_affine] at hS
  have hS' : S (corr ga) = S (corr gb) := by
    have : ((p : ℤ) ^ 2 : ℂ) ≠ 0 := by push_cast; exact pow_ne_zero 2 hp0
    exact mul_left_cancel₀ this (by exact_mod_cast hS)
  have z : S (fun d => corr ga d - corr gb d) = 0 := by rw [S_sub, hS', sub_self]
  have cst := const_of_S _ z
  have tot : (∑ u, ga u) ^ 2 - (∑ u, gb u) ^ 2 = p * (corr ga 0 - corr gb 0) := by
    rw [← sum_corr, ← sum_corr, ← Finset.sum_sub_distrib,
      Finset.sum_congr rfl (fun d _ => cst d), Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul]
  have sa : ∑ u, ga u = - a 0 := by
    have e := ha
    rw [Finset.sum_congr rfl (fun y _ => hga y), Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, ZMod.card, nsmul_eq_mul, ← Finset.mul_sum] at e
    have hp' : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    have : (p : ℤ) * (a 0 + ∑ u, ga u) = 0 := by linear_combination e
    have := (mul_eq_zero.1 this).resolve_left hp'
    linarith
  have sb : ∑ u, gb u = - b 0 := by
    have e := hb
    rw [Finset.sum_congr rfl (fun y _ => hgb y), Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, ZMod.card, nsmul_eq_mul, ← Finset.mul_sum] at e
    have hp' : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    have : (p : ℤ) * (b 0 + ∑ u, gb u) = 0 := by linear_combination e
    have := (mul_eq_zero.1 this).resolve_left hp'
    linarith
  rw [sa, sb] at tot
  have := congrArg (Int.cast : ℤ → ZMod p) tot
  push_cast at this
  rw [ZMod.natCast_self, zero_mul, ha' 0, hb' 0] at this
  linear_combination this

/-! ## Roots of unity and the discrete Fourier transform on the ratios -/

section closed

variable (A : Finset (ZMod p))

/-- `A` is closed under `(x, y, z) ↦ y z / x`. -/
def Closed : Prop := ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ∀ w : ZMod p, w * x = y * z → w ∈ A

variable {A}

lemma ratio_pow_card (h0 : (0 : ZMod p) ∉ A) (hc : Closed A) {r r' : ZMod p} (hr : r ∈ A)
    (hr' : r' ∈ A) : (r / r') ^ A.card = 1 := by
  have nz : ∀ y ∈ A, y ≠ 0 := fun y hy e => h0 (e ▸ hy)
  have r0 := nz r hr
  have r'0 := nz r' hr'
  set x := r / r' with hx
  have x0 : x ≠ 0 := div_ne_zero r0 r'0
  have e : ∏ y ∈ A, (x * y) = ∏ y ∈ A, y := by
    apply Finset.prod_nbij' (fun y => x * y) (fun y => y / x)
    · intro y hy
      exact hc r' hr' r hr y hy _ (by rw [hx]; field_simp)
    · intro y hy
      exact hc r hr r' hr' y hy _ (by rw [hx]; field_simp)
    · intro y _; field_simp
    · intro y _; field_simp
    · intro y _; rfl
  rw [Finset.prod_mul_distrib, Finset.prod_const] at e
  have hP : ∏ y ∈ A, y ≠ 0 := Finset.prod_ne_zero_iff.2 nz
  have := mul_right_cancel₀ hP (e.trans (one_mul _).symm)
  exact this

lemma card_cast_ne (h0 : (0 : ZMod p) ∉ A) (hne : A.Nonempty) : (A.card : ZMod p) ≠ 0 := by
  intro h
  have hle : A.card ≤ p - 1 := by
    have : A ⊆ univ.erase 0 := fun x hx => Finset.mem_erase.2 ⟨fun e => h0 (e ▸ hx), mem_univ _⟩
    have := Finset.card_le_card this
    rwa [Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, ZMod.card] at this
  have hpos : 0 < A.card := Finset.card_pos.2 hne
  have := (ZMod.natCast_eq_zero_iff _ _).1 h
  have := Nat.le_of_dvd hpos this
  have := (Fact.out : p.Prime).one_lt
  omega

/-- **The discrete Fourier transform on the ratios.** -/
theorem dft_false (h0 : (0 : ZMod p) ∉ A) (hc : Closed A) (b : ZMod p → ZMod p) {s0 : ZMod p}
    (hs0 : s0 ∈ A) (hb : ∀ r ∈ A, b r ^ 2 = b s0 ^ 2) (hb0 : b s0 ≠ 0) (J : ℕ)
    (hJ : A.card ≤ 2 * J + 1) (heq : ∀ i ≤ J, ∑ r ∈ A, b r * r ^ i = 0) : False := by
  set k := A.card with hk
  have nz : ∀ y ∈ A, y ≠ 0 := fun y hy e => h0 (e ▸ hy)
  have kz : (k : ZMod p) ≠ 0 := card_cast_ne h0 ⟨s0, hs0⟩
  -- every term vanishes
  have T0 : ∑ i ∈ range k, (∑ r ∈ A, b r * r ^ i) * (∑ r ∈ A, b r * r ^ (k - i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hi
    by_cases h : i ≤ J
    · rw [heq i h, zero_mul]
    · rw [heq (k - i) (by omega), mul_zero]
  -- the inner geometric sums
  have inner : ∀ r ∈ A, ∀ r' ∈ A, ∑ i ∈ range k, r ^ i * r' ^ (k - i) =
      if r = r' then k * s0 ^ k else 0 := by
    intro r hr r' hr'
    have r'0 := nz r' hr'
    have e : ∀ i ∈ range k, r ^ i * r' ^ (k - i) = r' ^ k * (r / r') ^ i := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [div_pow, ← pow_sub_mul_pow r' (le_of_lt hi)]
      field_simp
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
    by_cases hrr : r = r'
    · subst hrr
      rw [if_pos rfl, div_self r'0]
      simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have := ratio_pow_card h0 hc hr hs0
      rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ (nz s0 hs0))] at this
      rw [this]; ring
    · rw [if_neg hrr]
      have x1 : r / r' ≠ 1 := fun e => hrr ((div_eq_one_iff_eq r'0).1 e)
      rw [geom_sum_eq x1, ratio_pow_card h0 hc hr hr', sub_self, zero_div, mul_zero]
  have T1 : ∑ i ∈ range k, (∑ r ∈ A, b r * r ^ i) * (∑ r ∈ A, b r * r ^ (k - i)) =
      k * k * b s0 ^ 2 * s0 ^ k := by
    have e1 : ∀ i ∈ range k, (∑ r ∈ A, b r * r ^ i) * (∑ r ∈ A, b r * r ^ (k - i)) =
        ∑ r ∈ A, ∑ r' ∈ A, b r * b r' * (r ^ i * r' ^ (k - i)) := by
      intro i _
      rw [Finset.sum_mul_sum]
      apply Finset.sum_congr rfl; intro r _; apply Finset.sum_congr rfl; intro r' _; ring
    rw [Finset.sum_congr rfl e1, Finset.sum_comm]
    have e2 : ∀ r ∈ A, ∑ i ∈ range k, ∑ r' ∈ A, b r * b r' * (r ^ i * r' ^ (k - i)) =
        b s0 ^ 2 * (k * s0 ^ k) := by
      intro r hr
      rw [Finset.sum_comm]
      have e3 : ∀ r' ∈ A, ∑ i ∈ range k, b r * b r' * (r ^ i * r' ^ (k - i)) =
          if r = r' then b r * b r * (k * s0 ^ k) else 0 := by
        intro r' hr'
        rw [← Finset.mul_sum, inner r hr r' hr']
        split_ifs with h
        · rw [h]
        · ring
      rw [Finset.sum_congr rfl e3, Finset.sum_ite_eq A r, if_pos hr, ← hb r hr]
      ring
    rw [Finset.sum_congr rfl e2, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [T1] at T0
  have : (k : ZMod p) * k * b s0 ^ 2 * s0 ^ k ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero kz kz) (pow_ne_zero _ hb0))
      (pow_ne_zero _ (nz s0 hs0))
  exact this T0

end closed

/-! ## The ridge identity -/

/-- `∑_{s ∈ A} F_s (x + s y) = c` for all `x, y`. -/
def Rid (A : Finset (ZMod p)) (F : ZMod p → ZMod p → ZMod p) (c : ZMod p) : Prop :=
  ∀ x y, ∑ s ∈ A, F s (x + s * y) = c

lemma rid_D1 {A : Finset (ZMod p)} {F : ZMod p → ZMod p → ZMod p} {c : ZMod p} (h : Rid A F c) :
    Rid A (fun s => D 1 (F s)) 0 := by
  intro x y
  simp only [D, Finset.sum_sub_distrib]
  have := h (x + 1) y
  rw [h x y, sub_eq_zero, ← this]
  apply Finset.sum_congr rfl; intro s _; congr 1; ring

lemma rid_Ds {A : Finset (ZMod p)} {F : ZMod p → ZMod p → ZMod p} {c : ZMod p} (h : Rid A F c) :
    Rid A (fun s => D s (F s)) 0 := by
  intro x y
  simp only [D, Finset.sum_sub_distrib]
  have := h x (y + 1)
  rw [h x y, sub_eq_zero, ← this]
  apply Finset.sum_congr rfl; intro s _; congr 1; ring

lemma rid_iter1 {A : Finset (ZMod p)} {F : ZMod p → ZMod p → ZMod p} {c : ZMod p} (h : Rid A F c)
    (n : ℕ) : ∃ c', Rid A (fun s => (D 1)^[n] (F s)) c' ∧ (1 ≤ n → c' = 0) := by
  induction n with
  | zero => exact ⟨c, h, fun h => absurd h (by omega)⟩
  | succ n ih =>
    obtain ⟨c', h', -⟩ := ih
    refine ⟨0, ?_, fun _ => rfl⟩
    have := rid_D1 h'
    simpa only [Function.iterate_succ_apply'] using this

lemma rid_iterS {A : Finset (ZMod p)} {F : ZMod p → ZMod p → ZMod p} {c : ZMod p} (h : Rid A F c)
    (n : ℕ) : ∃ c', Rid A (fun s => (D s)^[n] (F s)) c' ∧ (1 ≤ n → c' = 0) := by
  induction n with
  | zero => exact ⟨c, h, fun h => absurd h (by omega)⟩
  | succ n ih =>
    obtain ⟨c', h', -⟩ := ih
    refine ⟨0, ?_, fun _ => rfl⟩
    have := rid_Ds h'
    simpa only [Function.iterate_succ_apply'] using this

lemma rid_mixed {A : Finset (ZMod p)} {F : ZMod p → ZMod p → ZMod p} {c : ZMod p} (h : Rid A F c)
    (a b : ℕ) (hab : 1 ≤ a + b) : ∑ s ∈ A, (D 1)^[a] ((D s)^[b] (F s)) 0 = 0 := by
  obtain ⟨c1, h1, e1⟩ := rid_iterS h b
  obtain ⟨c2, h2, e2⟩ := rid_iter1 h1 a
  have := h2 0 0
  simp only [mul_zero, add_zero] at this
  rw [this]
  rcases Nat.eq_zero_or_pos a with ha | ha
  · subst ha
    simp only [Function.iterate_zero, id] at h2 ⊢
    have := e1 (by omega)
    subst this
    obtain rfl : c2 = 0 := by
      have := h2 0 0; have := h1 0 0; simp only [mul_zero, add_zero] at *; simp_all
    rfl
  · exact e2 ha

/-! ## The family lemma -/

lemma scale_D1 (g : ZMod p) (f : ZMod p → ZMod p) (n : ℕ) :
    (D 1)^[n] (fun u => f (g * u)) = fun u => ((D g)^[n] f) (g * u) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    funext u
    simp only [D, mul_add, mul_one]

lemma corr_scale' (A : ZMod p → ℤ) {c : ZMod p} (hc : c ≠ 0) (d : ZMod p) :
    corr (fun u => A (c * u)) d = corr A (c * d) := by
  unfold corr
  rw [← Equiv.sum_comp (Equiv.mulLeft₀ c hc) (fun u => A u * A (u + c * d))]
  apply Finset.sum_congr rfl
  intro u _
  show A (c * u) * A (c * (u + d)) = A (c * u) * A (c * u + c * d)
  rw [mul_add]

/-- **The family lemma** (Lemma 8.1 and Prop. 8.2 by elementary means): the members of the family
are constant mod `p`. -/
theorem fam_const {A : Finset (ZMod p)} (h0 : (0 : ZMod p) ∉ A) (hc : Closed A)
    (H : ZMod p → ZMod p → ℤ) {c : ZMod p}
    (hR : Rid A (fun s u => (H s u : ZMod p)) c)
    (hHo : ∀ s ∈ A, ∀ s' ∈ A, ∀ d, corr (H s) d - corr (H s) 0 = corr (H s') d - corr (H s') 0)
    (hInv : ∀ s ∈ A, ∀ r ∈ A, ∀ d, corr (H s) (s / r * d) = corr (H s) d) :
    ∀ s ∈ A, ∀ u, (H s u : ZMod p) = H s 0 := by
  classical
  have nz : ∀ y ∈ A, y ≠ 0 := fun y hy e => h0 (e ▸ hy)
  set f : ZMod p → ZMod p → ZMod p := fun s u => (H s u : ZMod p) with hf
  choose J x hJ hJ1 hx hJ0 using fun s => exists_deg (f s)
  by_contra hne
  push_neg at hne
  obtain ⟨s1, hs1, u1, hu1⟩ := hne
  have J1 : 1 ≤ J s1 := by
    by_contra h
    exact hu1 (hJ0 s1 (by omega) u1)
  have castJ : ∀ s n, (fun z => (((D 1)^[n] (H s) z : ℤ) : ZMod p)) = (D 1)^[n] (f s) :=
    fun s n => cast_Diter 1 n (H s)
  have hS : ∀ s ∈ A, ∀ s' ∈ A, S (corr (H s)) = S (corr (H s')) :=
    fun s hs s' hs' => S_eq_of_corr (hHo s hs s' hs')
  -- (i) the degree is common
  have lt_false : ∀ s ∈ A, ∀ t ∈ A, J s < J t → False := by
    intro s hs t ht hlt
    have e0 : (D (1 : ZMod p))^[J t] (f s) = fun _ => 0 := by
      have : J t = (J t - (J s + 1)) + (J s + 1) := by omega
      rw [this, Function.iterate_add_apply, hJ1 s, Diter_zero]
    have Q := lemQ ((D 1)^[J t] (H s)) ((D 1)^[J t] (H t)) (sum_Diter _ (by omega) _)
      (sum_Diter _ (by omega) _) (α := 0) (β := x t)
      (fun y => by have := congrFun (castJ s (J t)) y; rw [this, e0])
      (fun y => by have := congrFun (castJ t (J t)) y; rw [this, hJ t])
      (S_corr_Diter (hS s hs t ht) _)
    have := hx t (by omega)
    apply this
    have : x t ^ 2 = 0 := by rw [← Q]; ring
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  have Jeq : ∀ s ∈ A, J s = J s1 := by
    intro s hs
    rcases lt_trichotomy (J s) (J s1) with h | h | h
    · exact absurd h (fun h => lt_false s hs s1 hs1 h)
    · exact h
    · exact absurd h (fun h => lt_false s1 hs1 s hs h)
  set Jc := J s1 with hJc
  have hJs : ∀ s ∈ A, (D 1)^[Jc] (f s) = fun _ => x s := fun s hs => Jeq s hs ▸ hJ s
  have xs0 : ∀ s ∈ A, x s ≠ 0 := fun s hs => hx s (by rw [Jeq s hs]; exact J1)
  -- (ii) the leading coefficients agree up to sign
  have sq : ∀ s ∈ A, x s ^ 2 = x s1 ^ 2 := by
    intro s hs
    exact lemQ ((D 1)^[Jc] (H s)) ((D 1)^[Jc] (H s1)) (sum_Diter _ J1 _) (sum_Diter _ J1 _)
      (fun y => by have := congrFun (castJ s Jc) y; rw [this, hJs s hs])
      (fun y => by have := congrFun (castJ s1 Jc) y; rw [this, hJs s1 hs1])
      (S_corr_Diter (hS s hs s1 hs1) _)
  -- (iii) the ratios are `2J`-th roots of unity
  have roots : ∀ r ∈ A, (s1 / r) ^ (2 * Jc) = 1 := by
    intro r hr
    set g := s1 / r with hg
    have g0 : g ≠ 0 := div_ne_zero (nz s1 hs1) (nz r hr)
    set h' : ZMod p → ℤ := fun u => H s1 (g * u) with hh'
    have ec : corr h' = corr (H s1) := by
      funext d; rw [hh', corr_scale' _ g0, hInv s1 hs1 r hr]
    have c1 : (D (1 : ZMod p))^[Jc] (fun u => (h' u : ZMod p)) = fun _ => g ^ Jc * x s1 := by
      have : (fun u => (h' u : ZMod p)) = fun u => f s1 (g * u) := rfl
      rw [this, scale_D1]
      have := top (f s1) (hJ s1) g (le_refl Jc)
      rw [Nat.sub_self, Function.iterate_zero, id] at this
      rw [this]
    have Q := lemQ ((D 1)^[Jc] (H s1)) ((D 1)^[Jc] h') (sum_Diter _ J1 _) (sum_Diter _ J1 _)
      (fun y => by have := congrFun (castJ s1 Jc) y; rw [this, hJ s1])
      (fun y => by have := congrFun (cast_Diter 1 Jc h') y; rw [this, c1])
      (S_corr_Diter (by rw [ec]) _)
    have hx1 := xs0 s1 hs1
    have : (x s1) ^ 2 * ((g ^ (2 * Jc)) - 1) = 0 := by rw [pow_mul]; linear_combination -Q
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h) hx1
    · exact sub_eq_zero.1 h
  have cardle : A.card ≤ 2 * Jc := by
    have sub : A.image (fun r => s1 / r) ⊆ Polynomial.nthRootsFinset (2 * Jc) (1 : ZMod p) := by
      intro y hy
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hy
      rw [Polynomial.mem_nthRootsFinset (by omega)]
      exact roots r hr
    have inj : (A.image (fun r => s1 / r)).card = A.card := by
      apply Finset.card_image_of_injOn
      intro r hr r' hr' e
      have s0 := nz s1 hs1
      have := (div_eq_div_iff (nz r hr) (nz r' hr')).1 e
      exact (mul_left_cancel₀ s0 this).symm
    rw [← inj]
    refine (Finset.card_le_card sub).trans ?_
    rw [Polynomial.nthRootsFinset_def]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  -- (iv) the top-degree identities
  have heq : ∀ i ≤ Jc, ∑ r ∈ A, x r * r ^ i = 0 := by
    intro i hi
    have := rid_mixed hR (Jc - i) i (by omega)
    rw [← this]
    apply Finset.sum_congr rfl
    intro r hr
    have := congrFun (top (f r) (hJs r hr) r hi) 0
    simp only [hf] at this ⊢
    rw [this]; ring
  exact dft_false h0 hc x hs1 sq (xs0 s1 hs1) Jc (by omega) heq

end MC.DegP
