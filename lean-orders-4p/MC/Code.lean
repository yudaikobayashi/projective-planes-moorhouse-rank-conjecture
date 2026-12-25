import MC.Affine

/-!
# The code of the plane (the part of Prop. 1.1 that is used) and Lemma 1.2

* `dcount`: double counting in a projective plane,
  `∑_{ℓ ∋ R} ∑_{Q ∈ ℓ} x Q = n x R + ∑_Q x Q` (and dually for lines).
* `ker_isotropic`: if `p ∣ n`, `p² ∤ n`, the functions `x` on points with `∑_{Q ∈ ℓ} x Q = 0` for
  every line form a totally isotropic subspace (integer lift; this replaces the Smith normal form).
* `exists_W`: a subspace `W` of the image of `T : x ↦ (ℓ ↦ ∑_{Q ∈ ℓ} x Q)` with all pencil sums `0`
  and `2 dim W ≥ n² + n`.
* `psum_zero_of_rel` (Lemma 1.2): a relation of a net that misses a class has pencil sum `0` at
  every point of `Π`, including the points of `a`.
-/

open Finset Module
open scoped Classical

namespace MC

/-- Double counting for an incidence structure in which two distinct `α`'s have exactly one
common `β` and every `α` is on `m + 1` `β`'s. -/
lemma dcount {α β : Type*} [Fintype α] [Fintype β] (I : α → β → Prop) (m : ℕ)
    (h1 : ∀ a a', a ≠ a' → ∃! b, I a b ∧ I a' b) (h2 : ∀ a, (univ.filter (I a)).card = m + 1)
    {R : Type*} [CommRing R] (x : α → R) (a0 : α) :
    ∑ b ∈ univ.filter (I a0), ∑ a ∈ univ.filter (fun a => I a b), x a =
      m * x a0 + ∑ a, x a := by
  have hc : ∀ a, (univ.filter fun b => I a0 b ∧ I a b).card = if a = a0 then m + 1 else 1 := by
    intro a
    split_ifs with h
    · subst h; simpa using h2 a
    · rw [Finset.card_eq_one]
      obtain ⟨b, hb, hu⟩ := h1 a0 a (Ne.symm h)
      exact ⟨b, by
        ext b'
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        exact ⟨fun h => hu b' h, fun h => h ▸ hb⟩⟩
  calc ∑ b ∈ univ.filter (I a0), ∑ a ∈ univ.filter (fun a => I a b), x a
      = ∑ b, ∑ a, if I a0 b ∧ I a b then x a else 0 := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro b _
        split_ifs with hb
        · rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro a _
          simp [hb]
        · simp [hb]
    _ = ∑ a, ∑ b, if I a0 b ∧ I a b then x a else 0 := Finset.sum_comm
    _ = ∑ a, ((univ.filter fun b => I a0 b ∧ I a b).card : R) * x a := by
        apply Finset.sum_congr rfl
        intro a _
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ = ∑ a, (x a + if a = a0 then (m : R) * x a else 0) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [hc a]
        split_ifs <;> push_cast <;> ring
    _ = m * x a0 + ∑ a, x a := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp only [mem_univ, ite_true]
        ring

variable {P L : Type*} [Fintype P] [Fintype L] {n : ℕ}

namespace ProjectivePlane

variable (pl : ProjectivePlane P L n)

/-- `T x ℓ = ∑_{Q ∈ ℓ} x Q` (over any commutative ring). -/
noncomputable def Tm {R : Type*} [CommRing R] (x : P → R) (ℓ : L) : R :=
  ∑ Q ∈ univ.filter (fun Q => pl.inc Q ℓ), x Q

/-- `Pm f Q = ∑_{ℓ ∋ Q} f ℓ` (over any commutative ring). -/
noncomputable def Pm {R : Type*} [CommRing R] (f : L → R) (Q : P) : R :=
  ∑ ℓ ∈ univ.filter (fun ℓ => pl.inc Q ℓ), f ℓ

lemma Pm_Tm {R : Type*} [CommRing R] (x : P → R) (Q0 : P) :
    pl.Pm (pl.Tm x) Q0 = n * x Q0 + ∑ Q, x Q :=
  dcount pl.inc n pl.line_through pl.card_through x Q0

lemma Tm_Pm {R : Type*} [CommRing R] (f : L → R) (ℓ0 : L) :
    pl.Tm (pl.Pm f) ℓ0 = n * f ℓ0 + ∑ ℓ, f ℓ :=
  dcount (fun ℓ Q => pl.inc Q ℓ) n pl.point_on pl.card_on_line f ℓ0

lemma dot_Tm {R : Type*} [CommRing R] (f : L → R) (y : P → R) :
    ∑ ℓ, f ℓ * pl.Tm y ℓ = ∑ Q, y Q * pl.Pm f Q := by
  simp only [Tm, Pm, Finset.mul_sum, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro Q _
  apply Finset.sum_congr rfl
  intro ℓ _
  split_ifs <;> ring

lemma sum_Tm {R : Type*} [CommRing R] (y : P → R) :
    ∑ ℓ, pl.Tm y ℓ = (n + 1) * ∑ Q, y Q := by
  have := pl.dot_Tm (fun _ => (1 : R)) y
  simp only [one_mul] at this
  rw [this, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro Q _
  simp only [Pm, Finset.sum_const, pl.card_through, nsmul_eq_mul]
  push_cast; ring

/-- The linear map `T` over a field. -/
noncomputable def TL (F : Type*) [Field F] : (P → F) →ₗ[F] (L → F) where
  toFun x := pl.Tm x
  map_add' x y := by funext ℓ; simp [Tm, Finset.sum_add_distrib]
  map_smul' c x := by funext ℓ; simp [Tm, Finset.mul_sum]

@[simp] lemma TL_apply (F : Type*) [Field F] (x : P → F) : pl.TL F x = pl.Tm x := rfl

/-- **The isotropy of `ker T`** (this is where `p ∥ n` is used). -/
lemma ker_isotropic {p : ℕ} [hp : Fact p.Prime] (hpn : p ∣ n) (hpn2 : ¬ p ^ 2 ∣ n)
    {x y : P → ZMod p} (hx : ∀ ℓ, pl.Tm x ℓ = 0) (hy : ∀ ℓ, pl.Tm y ℓ = 0) :
    ∑ Q, x Q * y Q = 0 := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  set X : P → ℤ := fun Q => ((x Q).val : ℤ) with hX
  set Y : P → ℤ := fun Q => ((y Q).val : ℤ) with hY
  have cX : ∀ Q, ((X Q : ℤ) : ZMod p) = x Q := by intro Q; simp [hX]
  have cY : ∀ Q, ((Y Q : ℤ) : ZMod p) = y Q := by intro Q; simp [hY]
  have dvdT : ∀ (Z : P → ℤ) (z : P → ZMod p), (∀ Q, ((Z Q : ℤ) : ZMod p) = z Q) →
      (∀ ℓ, pl.Tm z ℓ = 0) → ∀ ℓ, (p : ℤ) ∣ pl.Tm Z ℓ := by
    intro Z z hZ hz ℓ
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have := hz ℓ
    simp only [Tm, Int.cast_sum, hZ] at this ⊢
    exact this
  have hA := dvdT X x cX hx
  have hB := dvdT Y y cY hy
  obtain ⟨u, hu⟩ := hpn
  have hpu : ¬ (p : ℤ) ∣ (u : ℤ) := by
    rw [Int.natCast_dvd_natCast]
    rintro ⟨v, hv⟩
    exact hpn2 ⟨v, by rw [hu, hv]; ring⟩
  have hnot1 : ¬ (p : ℤ) ∣ ((n : ℤ) + 1) := by
    intro h
    have h2 : (p : ℤ) ∣ (n : ℤ) := ⟨u, by rw [hu]; push_cast; ring⟩
    have : (p : ℤ) ∣ 1 := by
      have := dvd_sub h h2
      simpa using this
    exact hpZ.not_dvd_one this
  have sumdvd : ∀ (Z : P → ℤ), (∀ ℓ, (p : ℤ) ∣ pl.Tm Z ℓ) → (p : ℤ) ∣ ∑ Q, Z Q := by
    intro Z hZ
    have h := Finset.dvd_sum (s := univ) (fun ℓ _ => hZ ℓ)
    rw [pl.sum_Tm] at h
    rcases hpZ.dvd_or_dvd h with h | h
    · exact absurd h hnot1
    · exact h
  have hsX := sumdvd X hA
  have hsY := sumdvd Y hB
  -- the integer identity
  have hid : ∑ ℓ, pl.Tm X ℓ * pl.Tm Y ℓ = n * ∑ Q, X Q * Y Q + (∑ Q, Y Q) * (∑ Q, X Q) := by
    rw [pl.dot_Tm (pl.Tm X) Y]
    simp only [pl.Pm_Tm]
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro Q _
    ring
  have hp2L : (p : ℤ) ^ 2 ∣ ∑ ℓ, pl.Tm X ℓ * pl.Tm Y ℓ := by
    apply Finset.dvd_sum
    intro ℓ _
    rw [pow_two]
    exact mul_dvd_mul (hA ℓ) (hB ℓ)
  have hp2R : (p : ℤ) ^ 2 ∣ (∑ Q, Y Q) * (∑ Q, X Q) := by
    rw [pow_two]; exact mul_dvd_mul hsY hsX
  have hp2 : (p : ℤ) ^ 2 ∣ (n : ℤ) * ∑ Q, X Q * Y Q := by
    have := dvd_sub hp2L hp2R
    rw [hid] at this
    simpa using this
  have hS : (p : ℤ) ∣ ∑ Q, X Q * Y Q := by
    rw [hu] at hp2
    push_cast at hp2
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    have : (p : ℤ) ∣ u * ∑ Q, X Q * Y Q := by
      rw [pow_two, mul_assoc] at hp2
      exact (mul_dvd_mul_iff_left hp0).1 hp2
    rcases hpZ.dvd_or_dvd this with h | h
    · exact absurd h hpu
    · exact h
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hS
  push_cast at this
  simpa [cX, cY] using this

/-- If `A ⊥ B` for the standard dot product on `ι → F`, then `dim A + dim B ≤ |ι|`. -/
lemma finrank_add_le_of_orth {F : Type*} [Field F] {ι : Type*} [Fintype ι]
    (A B : Submodule F (ι → F)) (h : ∀ x ∈ A, ∀ y ∈ B, ∑ i, x i * y i = 0) :
    finrank F A + finrank F B ≤ Fintype.card ι := by
  let φ : (ι → F) →ₗ[F] Module.Dual F (ι → F) :=
    LinearMap.mk₂ F (fun x y => ∑ i, x i * y i)
      (fun x x' y => by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
      (fun c x y => by simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc])
      (fun x y y' => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib])
      (fun c x y => by
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by ring))
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    funext i
    have := LinearMap.congr_fun hx (Pi.single i 1)
    simpa [φ, Pi.single_apply] using this
  have hle : A.map φ ≤ B.dualAnnihilator := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    intro y hy
    exact h x hx y hy
  have h1 : finrank F (A.map φ) = finrank F A :=
    (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective φ hinj A)).symm
  have h2 := Submodule.finrank_mono hle
  have h3 := Subspace.finrank_add_finrank_dualAnnihilator_eq B
  rw [Module.finrank_fintype_fun_eq_card] at h3
  omega

/-- The subspace `W` (contained in the image of `T`, all pencil sums `0`, `2 dim W ≥ n² + n`). -/
theorem exists_W {p : ℕ} [hp : Fact p.Prime] (hpn : p ∣ n) (hpn2 : ¬ p ^ 2 ∣ n) :
    ∃ W : Submodule (ZMod p) (L → ZMod p),
      W ≤ LinearMap.range (pl.TL (ZMod p)) ∧ (∀ w ∈ W, ∀ Q, pl.Pm w Q = 0) ∧
      n ^ 2 + n ≤ 2 * finrank (ZMod p) W := by
  set F := ZMod p
  have hn0 : (n : F) = 0 := by
    obtain ⟨u, hu⟩ := hpn; rw [hu]; push_cast; simp
  -- a point
  have hP : Nonempty P := by
    rw [← Fintype.card_pos_iff, pl.card_points]; positivity
  obtain ⟨R0⟩ := hP
  let χ : (L → F) →ₗ[F] F :=
    { toFun := fun f => pl.Pm f R0
      map_add' := fun f g => by simp [Pm, Finset.sum_add_distrib]
      map_smul' := fun c f => by simp [Pm, Finset.mul_sum] }
  refine ⟨LinearMap.range (pl.TL F) ⊓ LinearMap.ker χ, inf_le_left, ?_, ?_⟩
  · intro w hw Q
    rw [Submodule.mem_inf, LinearMap.mem_range, LinearMap.mem_ker] at hw
    obtain ⟨⟨x, rfl⟩, hw⟩ := hw
    have hw' : pl.Pm (pl.Tm x) R0 = 0 := hw
    have e : ∀ Q, pl.Pm (pl.Tm x) Q = ∑ Q, x Q := by
      intro Q; rw [pl.Pm_Tm, hn0, zero_mul, zero_add]
    show pl.Pm (pl.Tm x) Q = 0
    rw [e]; rw [e] at hw'; exact hw'
  · -- dimension count
    change n ^ 2 + n ≤ 2 * finrank F ↥(LinearMap.range (pl.TL F) ⊓ LinearMap.ker χ)
    have hk : 2 * finrank F (LinearMap.ker (pl.TL F)) ≤ n ^ 2 + n + 1 := by
      have := finrank_add_le_of_orth (LinearMap.ker (pl.TL F)) (LinearMap.ker (pl.TL F))
        (fun x hx y hy => pl.ker_isotropic hpn hpn2
          (fun ℓ => by simpa using congrFun (LinearMap.mem_ker.1 hx) ℓ)
          (fun ℓ => by simpa using congrFun (LinearMap.mem_ker.1 hy) ℓ))
      rw [pl.card_points] at this
      generalize n ^ 2 = s at *
      omega
    have hrn := LinearMap.finrank_range_add_finrank_ker (pl.TL F)
    rw [Module.finrank_fintype_fun_eq_card, pl.card_points] at hrn
    have hχ := LinearMap.finrank_range_add_finrank_ker χ
    rw [Module.finrank_fintype_fun_eq_card, pl.card_lines] at hχ
    have hχ1 : finrank F (LinearMap.range χ) ≤ 1 := by
      have := Submodule.finrank_le (LinearMap.range χ)
      rwa [Module.finrank_self] at this
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range (pl.TL F))
      (LinearMap.ker χ)
    have hsup2 : finrank F ↥(LinearMap.range (pl.TL F) ⊔ LinearMap.ker χ) ≤ n ^ 2 + n + 1 := by
      have := Submodule.finrank_le (LinearMap.range (pl.TL F) ⊔ LinearMap.ker χ)
      rwa [Module.finrank_fintype_fun_eq_card, pl.card_lines] at this
    have hev : (n ^ 2 + n) % 2 = 0 := by
      have : n ^ 2 + n = n * (n + 1) := by ring
      rw [this, Nat.mul_mod]
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h, Nat.add_mod]
    generalize n ^ 2 = s at *
    omega

variable {pl}
variable {a : L} {F : Type*} [Field F]

lemma psum_eq_Pm (g : L → F) (x : P) : pl.psum F g x = pl.Pm g x := rfl

/-- Every line `ℓ ≠ a` meets `a` in a point `i`, and `ℓ` is a line of class `i`. -/
lemma exists_cls_of_ne {ℓ : L} (hℓ : ℓ ≠ a) : ∃ i, pl.inc i a ∧ pl.IsCls a i ℓ := by
  obtain ⟨i, h1, h2⟩ := (pl.point_on ℓ a hℓ).exists
  exact ⟨i, h2, hℓ, h1⟩

/-- **Lemma 1.2.** If `p ∣ n` (i.e. `n = 0` in `F`) and the net `K` misses a class `j0`, then every
relation of `K` has pencil sum `0` at every point of `Π`. -/
lemma psum_zero_of_rel (hn1 : 1 ≤ n) (hF : (n : F) = 0) {K : Finset P}
    {j0 : P} (hj0 : pl.inc j0 a) (hj0K : j0 ∉ K) (hK : ∀ k ∈ K, pl.inc k a)
    {u : L → F} (hu : u ∈ pl.rel a F K) (Q : P) : pl.psum F u Q = 0 := by
  by_cases hQ : pl.inc Q a
  swap
  · exact hu.2 Q hQ
  -- `psum u` at a point of `a` equals the total sum
  have tot : ∀ i, pl.inc i a → pl.psum F u i = ∑ ℓ, u ℓ := by
    intro i hi
    obtain ⟨ℓ0, h0⟩ := exists_cls (pl := pl) (a := a) hn1 i
    have e := pl.Tm_Pm u ℓ0
    rw [hF, zero_mul, zero_add] at e
    rw [← e, Tm, Finset.sum_eq_single i]
    · rfl
    · intro x hx hxi
      simp only [mem_filter, mem_univ, true_and] at hx
      have hxa : ¬ pl.inc x a := fun hxa => hxi (eq_of_cls hi hxa h0 hx)
      exact hu.2 x hxa
    · intro h; simp [h0.2] at h
  have h0 : pl.psum F u j0 = 0 := by
    apply Finset.sum_eq_zero
    intro ℓ hℓ
    simp only [mem_filter, mem_univ, true_and] at hℓ
    apply hu.1
    rintro ⟨hℓa, k, hk, hkℓ⟩
    exact hj0K (eq_of_cls hj0 (hK k hk) ⟨hℓa, hℓ⟩ hkℓ ▸ hk)
  rw [tot Q hQ, ← tot j0 hj0, h0]

end ProjectivePlane

end MC
