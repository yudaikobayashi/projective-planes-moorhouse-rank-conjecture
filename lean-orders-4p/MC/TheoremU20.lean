import MC.Pat5
import MC.Struct20
import MC.Rank

/-!
# Theorem U, Lemma X, Theorems A and C for order 20 (`p = 5`)

Let `t j` be the non-constant relation of the 3-subnet without the class `κ j`, and
`wd t δ = ∑ δ_j t_j`. The rules (F1), (F2), (R) hold for all `δ`, whether or not the `t j` are
dependent, so `Pat5.pattern` gives a line `Λ = ⟨d, e⟩` of the coefficient space. For `δ ∈ Λ` every
component of `wd t δ` has multiplicities divisible by 5 (`star_t`), so by Prop. 3.3 `wd t δ` is a
constant relation or all its components have the multiplicities `J − x^u` (`dich`). Three cases:

* all words of `Λ` are constant: coherent type (`coh_of_two`);
* some non-zero word of `Λ` is constant, another is not: Prop. 3.5 (`mixed_false`);
* no non-zero word of `Λ` is constant: two of the four lines with `t 1 = 0` of the class `κ 0`
  coincide in some direction of `Λ` (`none_false`, §6.5).

The three types of §6.1 are not distinguished.
-/

open Finset Module
open scoped Classical

namespace MC

namespace ProjectivePlane

open Pat5 (V dot unit lin)

variable {P L : Type*} [Fintype P] [Fintype L] {pl : ProjectivePlane P L 20} {a : L}

/-- The word `∑ δ_j t_j`. -/
def wd (t : Fin 4 → L → ZMod 5) (δ : V) : L → ZMod 5 := fun ℓ => ∑ j, δ j * t j ℓ

lemma wd_eq (t : Fin 4 → L → ZMod 5) (δ : V) : wd t δ = ∑ j, δ j • t j := by
  funext ℓ; simp [wd, Finset.sum_apply]

lemma wd_unit (t : Fin 4 → L → ZMod 5) (j : Fin 4) (ℓ : L) : wd t (unit j) ℓ = t j ℓ := by
  simp only [wd, Fin.sum_univ_four]
  fin_cases j <;> simp [unit, Pat5.v4]

lemma wd_lin (t : Fin 4 → L → ZMod 5) (f h : V) (s : ZMod 5) (ℓ : L) :
    wd t (lin f h s) ℓ = wd t f ℓ + s * wd t h ℓ := by
  simp only [wd, Pat5.lin_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma dot_unit (n : V) (j : Fin 4) : dot n (unit j) = n j := by
  fin_cases j <;> simp [dot, unit, Pat5.v4]

lemma dot_lin (n f h : V) (s : ZMod 5) : dot n (lin f h s) = dot n f + s * dot n h := by
  simp only [dot, Pat5.lin_apply]; ring

variable (pl a) in
/-- The data of a 4-net with four special 3-subnets. -/
structure Net4 (κ : Fin 4 → P) (t : Fin 4 → L → ZMod 5) : Prop where
  inj : Function.Injective κ
  ha : ∀ i, pl.inc (κ i) a
  mem : ∀ j, t j ∈ pl.rel a (ZMod 5) {κ 0, κ 1, κ 2, κ 3}
  zero : ∀ i ℓ, pl.IsCls a (κ i) ℓ → t i ℓ = 0
  sum : ∀ j x, ¬ pl.inc x a → ∑ i, t j (pl.jn a x (κ i)) = 0
  bal : ∀ i j, i ≠ j → pl.Bal5 a (κ i) (t j)

/-- All components of `w` are constant. -/
def AllConst (pl : ProjectivePlane P L 20) (a : L) (κ : Fin 4 → P) (w : L → ZMod 5) : Prop :=
  ∀ i, pl.ConstOn a (ZMod 5) w (κ i)

lemma net4_of {κ : Fin 4 → P} (hκ : Function.Injective κ) (ha : ∀ i, pl.inc (κ i) a)
    {t : Fin 4 → L → ZMod 5}
    (ht : ∀ i, t i ∈ pl.rel a (ZMod 5) (sub3 κ i) ∧ t i ∉ pl.CC a (ZMod 5)) : pl.Net4 a κ t := by
  have hn : 1 ≤ 20 := by norm_num
  have d01 : κ 0 ≠ κ 1 := hκ.ne (by decide)
  have d02 : κ 0 ≠ κ 2 := hκ.ne (by decide)
  have d03 : κ 0 ≠ κ 3 := hκ.ne (by decide)
  have d12 : κ 1 ≠ κ 2 := hκ.ne (by decide)
  have d13 : κ 1 ≠ κ 3 := hκ.ne (by decide)
  have d23 : κ 2 ≠ κ 3 := hκ.ne (by decide)
  have r0 : t 0 ∈ pl.rel a (ZMod 5) {κ 1, κ 2, κ 3} := (ht 0).1
  have r1 : t 1 ∈ pl.rel a (ZMod 5) {κ 0, κ 2, κ 3} := (ht 1).1
  have r2 : t 2 ∈ pl.rel a (ZMod 5) {κ 0, κ 1, κ 3} := (ht 2).1
  have r3 : t 3 ∈ pl.rel a (ZMod 5) {κ 0, κ 1, κ 2} := (ht 3).1
  have hK : ∀ (K : Finset P), K ⊆ {κ 0, κ 1, κ 2, κ 3} → ∀ k ∈ K, pl.inc k a := by
    intro K hKs k hk
    have := hKs hk
    simp only [mem_insert, mem_singleton] at this
    rcases this with rfl | rfl | rfl | rfl <;> exact ha _
  have ht4 : ∀ i, t i ∈ pl.rel a (ZMod 5) {κ 0, κ 1, κ 2, κ 3} := by
    intro i
    fin_cases i
    · exact rel_mono (by intro x; simp only [mem_insert, mem_singleton]; tauto) r0
    · exact rel_mono (by intro x; simp only [mem_insert, mem_singleton]; tauto) r1
    · exact rel_mono (by intro x; simp only [mem_insert, mem_singleton]; tauto) r2
    · exact rel_mono (by intro x; simp only [mem_insert, mem_singleton]; tauto) r3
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
  have nc0 : ∀ k, k = κ 1 ∨ k = κ 2 ∨ k = κ 3 → ¬ pl.ConstOn a (ZMod 5) (t 0) k := fun k hk h =>
    (ht 0).2 (three_mem_CC hn (ha 1) (ha 2) (ha 3) d12 d13 d23 r0 hk h)
  have nc1 : ∀ k, k = κ 0 ∨ k = κ 2 ∨ k = κ 3 → ¬ pl.ConstOn a (ZMod 5) (t 1) k := fun k hk h =>
    (ht 1).2 (three_mem_CC hn (ha 0) (ha 2) (ha 3) d02 d03 d23 r1 hk h)
  have nc2 : ∀ k, k = κ 0 ∨ k = κ 1 ∨ k = κ 3 → ¬ pl.ConstOn a (ZMod 5) (t 2) k := fun k hk h =>
    (ht 2).2 (three_mem_CC hn (ha 0) (ha 1) (ha 3) d01 d03 d13 r2 hk h)
  have nc3 : ∀ k, k = κ 0 ∨ k = κ 1 ∨ k = κ 2 → ¬ pl.ConstOn a (ZMod 5) (t 3) k := fun k hk h =>
    (ht 3).2 (three_mem_CC hn (ha 0) (ha 1) (ha 2) d01 d02 d12 r3 hk h)
  have hnc : ∀ i j : Fin 4, i ≠ j → ¬ pl.ConstOn a (ZMod 5) (t j) (κ i) := by
    intro i j hij
    fin_cases j
    · exact nc0 _ (by fin_cases i <;> first | exact absurd rfl hij | simp)
    · exact nc1 _ (by fin_cases i <;> first | exact absurd rfl hij | simp)
    · exact nc2 _ (by fin_cases i <;> first | exact absurd rfl hij | simp)
    · exact nc3 _ (by fin_cases i <;> first | exact absurd rfl hij | simp)
  have hs : ∀ j x, ¬ pl.inc x a → ∑ i, t j (pl.jn a x (κ i)) = 0 := by
    intro j x hx
    have := rel_sum (hK _ (fun _ h => h)) (ht4 j) hx
    rw [Finset.sum_insert (by simp [d01, d02, d03]), Finset.sum_insert (by simp [d12, d13]),
      Finset.sum_insert (by simp [d23]), Finset.sum_singleton] at this
    rw [Fin.sum_univ_four]
    linear_combination this
  refine ⟨hκ, ha, ht4, hz, hs, fun i j hij => ?_⟩
  -- two further classes `u, v`
  have two : ∀ i j : Fin 4, i ≠ j → ∃ u v, u ≠ v ∧ u ≠ i ∧ u ≠ j ∧ v ≠ i ∧ v ≠ j := by decide
  obtain ⟨u, v, huv, hui, huj, hvi, hvj⟩ := two i j hij
  refine bal5_of_rel (ha u) (ha v) (ha i) (hκ.ne huv) (hκ.ne hui) (fun x hx => ?_) (hnc u j huj)
  have := hs j x hx
  rw [sum4 u v i j huv hui huj hvi hvj hij, hz j _ (isCls_jn hx (ha j)), add_zero] at this
  exact this

section net

variable {κ : Fin 4 → P} {t : Fin 4 → L → ZMod 5} (N : pl.Net4 a κ t)

include N

lemma wd_mem (δ : V) : wd t δ ∈ pl.rel a (ZMod 5) {κ 0, κ 1, κ 2, κ 3} := by
  rw [wd_eq]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (N.mem j)

lemma wd_sum (δ : V) (x : P) (hx : ¬ pl.inc x a) : ∑ i, wd t δ (pl.jn a x (κ i)) = 0 := by
  simp only [wd]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, N.sum _ x hx, mul_zero, Finset.sum_const_zero]

/-- On the class `κ i`, `wd t` depends only on the coefficients off `i`. -/
lemma wd_scale {i : Fin 4} {α β : V} {c : ZMod 5} (h : ∀ j, j ≠ i → α j = c * β j) {ℓ : L}
    (hℓ : pl.IsCls a (κ i) ℓ) : wd t α ℓ = c * wd t β ℓ := by
  simp only [wd, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j = i
  · subst hj; rw [N.zero j ℓ hℓ]; ring
  · rw [h j hj]; ring

/-- The pattern (Prop. 6.2) for the net. -/
lemma exists_line : ∃ Λ : Pat5.Lam, Λ.Good ∧
    ∀ i δ, ¬ pl.Bal5 a (κ i) (wd t δ) ↔ dot (Λ.n i) δ = 0 := by
  apply Pat5.pattern (fun i δ => ¬ pl.Bal5 a (κ i) (wd t δ))
  · intro i α β c hc h
    exact not_congr (bal5_smul_iff hc (fun ℓ hℓ => wd_scale N h hℓ))
  · intro i j hij h
    apply h
    intro u
    rw [cnt5_congr (fun ℓ _ => wd_unit t j ℓ)]
    exact N.bal i j hij u
  · intro i f h
    rcases rule_F2 (N.ha i) (wd t f) (wd t h) with h1 | ⟨s, h1⟩
    · exact Or.inl h1
    · refine Or.inr ⟨s, fun hb => h1 fun u => ?_⟩
      rw [← hb u]
      exact (cnt5_congr (fun ℓ _ => wd_lin t f h s ℓ) u).symm
  · intro δ i j hij h1 h2 k
    exact rule_R N.inj N.ha (wd_sum N δ) hij h1 h2 k

/-- (∗): for `δ ∈ Λ`, the pair `(t j, wd t δ)` on the class `κ i`, `i ≠ j`. -/
lemma star_t {Λ : Pat5.Lam} (hΛ : Λ.Good)
    (hp : ∀ i δ, ¬ pl.Bal5 a (κ i) (wd t δ) ↔ dot (Λ.n i) δ = 0) {δ : V}
    (hδ : ∀ i, dot (Λ.n i) δ = 0) {i j : Fin 4} (hij : i ≠ j) (r c : ZMod 5) :
    pl.cnt5 a (κ i) (wd t δ) c = 5 * pl.cnt2 a (κ i) (t j) (wd t δ) r c := by
  refine star_count (N.ha i) (fun s => ?_) r c
  have h : pl.Bal5 a (κ i) (wd t (lin (unit j) δ s)) := by
    by_contra hb
    rw [hp, dot_lin, dot_unit, hδ i, mul_zero, add_zero] at hb
    exact hΛ.nn i j hij hb
  intro u
  rw [← h u]
  exact cnt5_congr (fun ℓ _ => by rw [wd_lin, wd_unit]) u

lemma const_of_card {i : Fin 4} {w : L → ZMod 5} {z : ZMod 5} (h : pl.cnt5 a (κ i) w z = 20) :
    pl.ConstOn a (ZMod 5) w (κ i) := by
  refine ⟨z, fun ℓ hℓ => ?_⟩
  have e : (pl.cls a (κ i)).filter (fun ℓ => w ℓ = z) = pl.cls a (κ i) :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by
      rw [card_cls (N.ha i)]; exact le_of_eq h.symm)
  have := mem_cls.2 hℓ
  rw [← e] at this
  exact (Finset.mem_filter.1 this).2

lemma dich {Λ : Pat5.Lam} (hΛ : Λ.Good)
    (hp : ∀ i δ, ¬ pl.Bal5 a (κ i) (wd t δ) ↔ dot (Λ.n i) δ = 0) {δ : V}
    (hδ : ∀ i, dot (Λ.n i) δ = 0) : AllConst pl a κ (wd t δ) ∨
    ∃ u : Fin 4 → ZMod 5, ∑ i, u i = 0 ∧
      ∀ i c, pl.cnt5 a (κ i) (wd t δ) c = if c = u i then 0 else 5 := by
  have ne : ∀ i : Fin 4, i ≠ i + 1 := by decide
  rcases lp_word N.inj N.ha (wd_sum N δ) (fun i c => pl.cnt2 a (κ i) (t (i + 1)) (wd t δ) 0 c)
    (fun i c => star_t N hΛ hp hδ (ne i) 0 c) with h | h
  · left
    intro i
    obtain ⟨z, hz⟩ := h i
    exact const_of_card N hz
  · exact Or.inr h

/-! ### All words of `Λ` constant -/

lemma coh_of_two {d e : V} (hm : d 0 * e 1 - d 1 * e 0 ≠ 0) (hd : AllConst pl a κ (wd t d))
    (he : AllConst pl a κ (wd t e)) : pl.CoherentType a (ZMod 5) t := by
  have hK : ∀ k ∈ ({κ 0, κ 1, κ 2, κ 3} : Finset P), pl.inc k a := by
    intro k hk
    simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> exact N.ha _
  have cc : ∀ δ, AllConst pl a κ (wd t δ) → wd t δ ∈ pl.CC a (ZMod 5) := by
    intro δ h
    apply mem_CC_of_constOn hK (wd_mem N δ)
    intro k hk
    simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> exact h _
  set q := (pl.CC a (ZMod 5)).mkQ with hq
  set Φ : (Fin 4 → ZMod 5) →ₗ[ZMod 5] ((L → ZMod 5) ⧸ pl.CC a (ZMod 5)) :=
    Fintype.linearCombination (ZMod 5) (fun i => q (t i)) with hΦ
  have ker : ∀ δ, AllConst pl a κ (wd t δ) → δ ∈ LinearMap.ker Φ := by
    intro δ h
    rw [LinearMap.mem_ker, hΦ, Fintype.linearCombination_apply]
    have : q (wd t δ) = 0 := (Submodule.Quotient.mk_eq_zero _).2 (cc δ h)
    rw [wd_eq, map_sum] at this
    simpa only [map_smul] using this
  have hli : LinearIndependent (ZMod 5) ![(⟨d, ker d hd⟩ : LinearMap.ker Φ), ⟨e, ker e he⟩] := by
    rw [LinearIndependent.pair_iff]
    intro s r hsr
    have h0 : s * d 0 + r * e 0 = 0 := by
      have := congrFun (congrArg Subtype.val hsr) 0
      simpa using this
    have h1 : s * d 1 + r * e 1 = 0 := by
      have := congrFun (congrArg Subtype.val hsr) 1
      simpa using this
    constructor
    · exact (mul_eq_zero.1 (by linear_combination e 1 * h0 - e 0 * h1 :
        s * (d 0 * e 1 - d 1 * e 0) = 0)).resolve_right hm
    · exact (mul_eq_zero.1 (by linear_combination d 0 * h1 - d 1 * h0 :
        r * (d 0 * e 1 - d 1 * e 0) = 0)).resolve_right hm
  have h2 : 2 ≤ finrank (ZMod 5) (LinearMap.ker Φ) := by
    simpa using hli.fintype_card_le_finrank
  have h4 := LinearMap.finrank_range_add_finrank_ker Φ
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h4
  have hr : LinearMap.range Φ = Submodule.span (ZMod 5) (Set.range fun i => q (t i)) :=
    Fintype.range_linearCombination _ _
  show finrank (ZMod 5) (Submodule.span (ZMod 5) (Set.range fun i => q (t i))) ≤ 2
  rw [← hr]; omega

/-! ### No word of `Λ ∖ 0` constant -/

lemma none_false {Λ : Pat5.Lam} (hΛ : Λ.Good)
    (hp : ∀ i δ, ¬ pl.Bal5 a (κ i) (wd t δ) ↔ dot (Λ.n i) δ = 0)
    (hno : ∀ α β : ZMod 5, ¬ (α = 0 ∧ β = 0) →
      ¬ AllConst pl a κ (wd t (fun x => α * Λ.d x + β * Λ.e x))) : False := by
  have hc : 1 < ((pl.cls a (κ 0)).filter (fun ℓ => t 1 ℓ = 0)).card := by
    have := N.bal 0 1 (by decide) 0
    unfold cnt5 at this
    omega
  obtain ⟨ℓ, hℓ, m, hm, hne⟩ := Finset.one_lt_card.1 hc
  obtain ⟨α, β, hab, h0⟩ : ∃ α β : ZMod 5, ¬ (α = 0 ∧ β = 0) ∧
      α * (wd t Λ.d ℓ - wd t Λ.d m) + β * (wd t Λ.e ℓ - wd t Λ.e m) = 0 := by
    by_cases h : wd t Λ.d ℓ - wd t Λ.d m = 0
    · exact ⟨1, 0, by simp, by rw [h]; ring⟩
    · exact ⟨wd t Λ.e ℓ - wd t Λ.e m, -(wd t Λ.d ℓ - wd t Λ.d m),
        fun h' => h (neg_eq_zero.1 h'.2), by ring⟩
  set δ : V := fun x => α * Λ.d x + β * Λ.e x with hδdef
  have wδ : ∀ ℓ, wd t δ ℓ = α * wd t Λ.d ℓ + β * wd t Λ.e ℓ := by
    intro ℓ
    simp only [wd, hδdef, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hδ : ∀ i, dot (Λ.n i) δ = 0 := by
    intro i
    have h1 := hΛ.nd i
    have h2 := hΛ.ne i
    simp only [dot, hδdef] at h1 h2 ⊢
    linear_combination α * h1 + β * h2
  rcases dich N hΛ hp hδ with h | ⟨u, -, hu⟩
  · exact hno α β hab h
  · have e := star_t N hΛ hp hδ (i := 0) (j := 1) (by decide) 0 (wd t δ ℓ)
    rw [hu 0] at e
    have two : 1 < pl.cnt2 a (κ 0) (t 1) (wd t δ) 0 (wd t δ ℓ) := by
      refine Finset.one_lt_card.2 ⟨ℓ, ?_, m, ?_, hne⟩
      · rw [Finset.mem_filter] at hℓ ⊢
        exact ⟨hℓ.1, hℓ.2, rfl⟩
      · rw [Finset.mem_filter] at hm ⊢
        exact ⟨hm.1, hm.2, by rw [wδ, wδ]; linear_combination -h0⟩
    split_ifs at e <;> omega

/-! ### A constant and a non-constant word in `Λ ∖ 0` -/

omit N in
lemma cnt2_affine {i : P} {h ψ : L → ZMod 5} {u : ZMod 5}
    (hc : ∀ r c, 5 * pl.cnt2 a i h ψ r c = if c = u then 0 else 5) {α lam K : ZMod 5}
    (hα : α ≠ 0) (hl : lam ≠ 0) (s v : ZMod 5) :
    pl.cnt2 a i (fun ℓ => α * h ℓ + K) (fun ℓ => lam * (ψ ℓ - u)) s v = if v = 0 then 0 else 1 := by
  have e : pl.cnt2 a i (fun ℓ => α * h ℓ + K) (fun ℓ => lam * (ψ ℓ - u)) s v =
      pl.cnt2 a i h ψ (α⁻¹ * (s - K)) (lam⁻¹ * v + u) := by
    unfold cnt2
    congr 1
    apply Finset.filter_congr
    intro ℓ _
    constructor
    · rintro ⟨h1, h2⟩
      constructor
      · rw [← h1]; field_simp; ring
      · rw [← h2]; field_simp; ring
    · rintro ⟨h1, h2⟩
      constructor
      · show α * h ℓ + K = s
        rw [h1]; field_simp; ring
      · show lam * (ψ ℓ - u) = v
        rw [h2]; field_simp; ring
  have := hc (α⁻¹ * (s - K)) (lam⁻¹ * v + u)
  rw [e]
  by_cases hv : v = 0
  · subst hv
    rw [if_pos (by ring)] at this
    rw [if_pos rfl]; omega
  · rw [if_neg (fun h' => hv (by
      have h2 : lam⁻¹ * v = 0 := by linear_combination h'
      exact (mul_eq_zero.1 h2).resolve_left (inv_ne_zero hl)))] at this
    rw [if_neg hv]; omega

lemma mixed_core {Λ : Pat5.Lam} (hΛ : Λ.Good)
    (hp : ∀ i δ, ¬ pl.Bal5 a (κ i) (wd t δ) ↔ dot (Λ.n i) δ = 0) {p q : V}
    (hq : ∀ i, dot (Λ.n i) q = 0) (hM : ∀ i j, i ≠ j → p i * q j - p j * q i ≠ 0)
    (cp : AllConst pl a κ (wd t p)) (cq : ¬ AllConst pl a κ (wd t q)) {i j k l : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (pi : p i ≠ 0) (pj : p j ≠ 0) : False := by
  obtain ⟨u, hu, hcnt⟩ := (dich N hΛ hp hq).resolve_left cq
  have hst : ∀ x y, x ≠ y → ∀ r c, 5 * pl.cnt2 a (κ x) (t y) (wd t q) r c =
      if c = u x then 0 else 5 := by
    intro x y hxy r c
    rw [← star_t N hΛ hp hq hxy r c, hcnt]
  obtain ⟨Ci, hCi⟩ := cp i
  obtain ⟨Cj, hCj⟩ := cp j
  have S := fun (g : Fin 4 → ZMod 5) => sum4 i j k l hij hik hil hjk hjl hkl g
  -- the two linear relations between `t k`, `t l`, `wd t q`
  have Ei : ∀ ℓ, pl.IsCls a (κ i) ℓ → (p j * q k - p k * q j) * t k ℓ =
      -(p j * q l - p l * q j) * t l ℓ + p j * wd t q ℓ - q j * Ci := by
    intro ℓ hℓ
    have h1 := hCi ℓ hℓ
    have h2 : wd t q ℓ = _ := S (fun x => q x * t x ℓ)
    have h1' : wd t p ℓ = _ := S (fun x => p x * t x ℓ)
    simp only [N.zero i ℓ hℓ] at h2 h1'
    rw [h1] at h1'
    linear_combination -(p j) * h2 + (q j) * h1'
  have Ej : ∀ ℓ, pl.IsCls a (κ j) ℓ → (p i * q k - p k * q i) * t k ℓ =
      -(p i * q l - p l * q i) * t l ℓ + p i * wd t q ℓ - q i * Cj := by
    intro ℓ hℓ
    have h1 := hCj ℓ hℓ
    have h2 : wd t q ℓ = _ := S (fun x => q x * t x ℓ)
    have h1' : wd t p ℓ = _ := S (fun x => p x * t x ℓ)
    simp only [N.zero j ℓ hℓ] at h2 h1'
    rw [h1] at h1'
    linear_combination -(p i) * h2 + (q i) * h1'
  have Mjk := hM j k hjk
  have Mjl := hM j l hjl
  have Mik := hM i k hik
  have Mil := hM i l hil
  generalize p j * q k - p k * q j = mjk at *
  generalize p j * q l - p l * q j = mjl at *
  generalize p i * q k - p k * q i = mik at *
  generalize p i * q l - p l * q i = mil at *
  -- parameters
  obtain ⟨α, hα⟩ : ∃ α, α = -(mjl / mjk) := ⟨_, rfl⟩
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = p j / mjk := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (mil / mik) * (mjk / mjl) := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = (p i / mik) * (mjk / p j) := ⟨_, rfl⟩
  have α0 : α ≠ 0 := by rw [hα]; exact neg_ne_zero.2 (div_ne_zero Mjl Mjk)
  have l0 : lam ≠ 0 := by rw [hlam]; exact div_ne_zero pj Mjk
  have ρ0 : ρ ≠ 0 := by rw [hρ]; exact mul_ne_zero (div_ne_zero Mil Mik) (div_ne_zero Mjk Mjl)
  have σ0 : σ ≠ 0 := by rw [hσ]; exact mul_ne_zero (div_ne_zero pi Mik) (div_ne_zero Mjk pj)
  obtain ⟨K1, hK1⟩ : ∃ K1, K1 = lam * u i - q j * Ci / mjk := ⟨_, rfl⟩
  obtain ⟨K2, hK2⟩ : ∃ K2, K2 = σ * (lam * u j) - q i * Cj / mik := ⟨_, rfl⟩
  have Fi : ∀ ℓ, pl.IsCls a (κ i) ℓ →
      t k ℓ = α * t l ℓ + lam * (wd t q ℓ - u i) + K1 := by
    intro ℓ hℓ
    have h := Ei ℓ hℓ
    rw [hK1, hα, hlam]
    field_simp
    linear_combination h
  have Fj : ∀ ℓ, pl.IsCls a (κ j) ℓ →
      t k ℓ = ρ * (α * t l ℓ) + σ * (lam * (wd t q ℓ - u j)) + K2 := by
    intro ℓ hℓ
    have h := Ej ℓ hℓ
    rw [hK2, hα, hlam, hρ, hσ]
    field_simp
    linear_combination h
  obtain ⟨e, he⟩ : ∃ e : Fin 4 → Fin 4, e = ![i, j, k, l] := ⟨_, rfl⟩
  have e0 : e 0 = i := by rw [he]; rfl
  have e1 : e 1 = j := by rw [he]; rfl
  have e2 : e 2 = k := by rw [he]; rfl
  have e3 : e 3 = l := by rw [he]; rfl
  have einj : Function.Injective e := by
    intro x y h
    fin_cases x <;> fin_cases y <;> first
      | rfl
      | (exfalso
         simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, e0, e1, e2, e3] at h
         first
           | exact hij h | exact hik h | exact hil h | exact hjk h | exact hjl h | exact hkl h
           | exact hij h.symm | exact hik h.symm | exact hil h.symm | exact hjk h.symm
           | exact hjl h.symm | exact hkl h.symm)
  obtain ⟨A, hA⟩ : ∃ A : Fin 4 → L → ZMod 5,
      A = ![fun ℓ => α * t l ℓ + 0, fun ℓ => α * t l ℓ + 0, fun ℓ => α * t l ℓ + 0,
        fun ℓ => 1 * t k ℓ + (K1 + K2)] := ⟨_, rfl⟩
  have A0 : A 0 = fun ℓ => α * t l ℓ + 0 := by rw [hA]; rfl
  have A1 : A 1 = fun ℓ => α * t l ℓ + 0 := by rw [hA]; rfl
  have A2 : A 2 = fun ℓ => α * t l ℓ + 0 := by rw [hA]; rfl
  have A3 : A 3 = fun ℓ => 1 * t k ℓ + (K1 + K2) := by rw [hA]; rfl
  refine struct5_false (pl := pl) (a := a) ρ0 σ0 (κ := fun x => κ (e x))
    (fun x y h => einj (N.inj h)) (fun x => N.ha _) A
    (fun x ℓ => lam * (wd t q ℓ - u (e x))) ?_ ?_ ?_ ?_
  · intro x s v
    fin_cases x
    · simp only [Fin.zero_eta, e0, A0]
      exact cnt2_affine (hst i l hil) α0 l0 s v
    · simp only [Fin.mk_one, e1, A1]
      exact cnt2_affine (hst j l hjl) α0 l0 s v
    · simp only [Fin.reduceFinMk, e2, A2]
      exact cnt2_affine (hst k l hkl) α0 l0 s v
    · simp only [Fin.reduceFinMk, e3, A3]
      exact cnt2_affine (hst l k hkl.symm) one_ne_zero l0 s v
  · intro x hx
    have h := N.sum l x hx
    rw [S, N.zero l _ (isCls_jn hx (N.ha l))] at h
    simp only [A0, A1, A2, e0, e1, e2]
    linear_combination α * h
  · intro x hx
    have h := N.sum k x hx
    rw [S, N.zero k _ (isCls_jn hx (N.ha k)), Fi _ (isCls_jn hx (N.ha i)),
      Fj _ (isCls_jn hx (N.ha j))] at h
    simp only [A0, A1, A3, e0, e1, e3]
    linear_combination h
  · intro x hx
    have h := wd_sum N q x hx
    rw [S] at h
    rw [S] at hu
    simp only [e0, e1, e2, e3]
    linear_combination lam * h - lam * hu

lemma mixed_false {Λ : Pat5.Lam} (hΛ : Λ.Good)
    (hp : ∀ i δ, ¬ pl.Bal5 a (κ i) (wd t δ) ↔ dot (Λ.n i) δ = 0) {p q : V}
    (hq : ∀ i, dot (Λ.n i) q = 0) (hM : ∀ i j, i ≠ j → p i * q j - p j * q i ≠ 0)
    (cp : AllConst pl a κ (wd t p)) (cq : ¬ AllConst pl a κ (wd t q)) : False := by
  have nz : ∀ i j, i ≠ j → p i = 0 → p j ≠ 0 := by
    intro i j hij h1 h2
    exact hM i j hij (by rw [h1, h2]; ring)
  by_cases h0 : p 0 = 0
  · exact mixed_core N hΛ hp hq hM cp cq (i := 1) (j := 2) (k := 0) (l := 3) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (nz 0 1 (by decide) h0)
      (nz 0 2 (by decide) h0)
  · by_cases h1 : p 1 = 0
    · exact mixed_core N hΛ hp hq hM cp cq (i := 0) (j := 2) (k := 1) (l := 3) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) h0 (nz 1 2 (by decide) h1)
    · exact mixed_core N hΛ hp hq hM cp cq (i := 0) (j := 1) (k := 2) (l := 3) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) h0 h1

theorem coherent_20 : pl.CoherentType a (ZMod 5) t := by
  obtain ⟨Λ, hΛ, hp⟩ := exists_line N
  have wδ : ∀ (α β : ZMod 5) ℓ, wd t (fun x => α * Λ.d x + β * Λ.e x) ℓ =
      α * wd t Λ.d ℓ + β * wd t Λ.e ℓ := by
    intro α β ℓ
    simp only [wd, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  by_cases hd : AllConst pl a κ (wd t Λ.d)
  · by_cases he : AllConst pl a κ (wd t Λ.e)
    · exact coh_of_two N (hΛ.minor 0 1 (by decide)) hd he
    · exact (mixed_false N hΛ hp hΛ.ne hΛ.minor hd he).elim
  · exfalso
    by_cases h : ∃ α β : ZMod 5, ¬ (α = 0 ∧ β = 0) ∧
        AllConst pl a κ (wd t (fun x => α * Λ.d x + β * Λ.e x))
    · obtain ⟨α, β, hab, hc⟩ := h
      by_cases hβ : β = 0
      · subst hβ
        have hα : α ≠ 0 := fun h => hab ⟨h, rfl⟩
        apply hd
        intro i
        obtain ⟨C, hC⟩ := hc i
        refine ⟨α⁻¹ * C, fun ℓ hℓ => ?_⟩
        rw [← hC ℓ hℓ, wδ, zero_mul, add_zero, ← mul_assoc, inv_mul_cancel₀ hα, one_mul]
      · refine mixed_false N hΛ hp hΛ.nd (fun i j hij => ?_) hc hd
        have e : (α * Λ.d i + β * Λ.e i) * Λ.d j - (α * Λ.d j + β * Λ.e j) * Λ.d i =
            -β * (Λ.d i * Λ.e j - Λ.d j * Λ.e i) := by ring
        show (α * Λ.d i + β * Λ.e i) * Λ.d j - (α * Λ.d j + β * Λ.e j) * Λ.d i ≠ 0
        rw [e]
        exact mul_ne_zero (neg_ne_zero.2 hβ) (hΛ.minor i j hij)
    · push_neg at h
      exact none_false N hΛ hp (fun α β hab => h α β (fun h1 h2 => hab ⟨h1, h2⟩))

end net

/-- **Theorem U for order 20** (`p = 5`): in `Π ∖ a`, a 4-net whose four 3-subnets are special
over `F_5` is of coherent type. -/
theorem theoremU_20 : pl.TheoremUHyp a (ZMod 5) := fun _ hκ ha _ ht =>
  coherent_20 (net4_of hκ ha ht)

/-- **Lemma X for order 20** (`p = 5`); a special case of Theorem U. -/
theorem lemmaX_20 : pl.LemmaXHyp a (ZMod 5) := fun _ hκ ha _ _ ht =>
  coherent_20 (net4_of hκ ha ht)

/-- **Theorem A for order 20**: a projective plane of order 20 does not satisfy Moorhouse's
Hypothesis M(20, 5) for the nets of `Π ∖ a`. No further hypothesis. -/
theorem theoremA_20_final (hM : pl.HypM a (ZMod 5)) : False :=
  theoremA (p := 5) (m := 4) (by norm_num) (by norm_num) (by norm_num) hM lemmaX_20

/-- **Theorem C for order 20**: a projective plane of order 20 does not satisfy the case
`|K| = 19` of Moorhouse's Hypothesis M(20, 5) for the nets of `Π ∖ a`. No further hypothesis. -/
theorem theoremC_20_final (hM : pl.HypMn1 a (ZMod 5)) : False :=
  theoremC (p := 5) (m := 4) (by norm_num) (by norm_num) (by norm_num) hM theoremU_20

end ProjectivePlane

end MC
