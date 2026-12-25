import MC.HomG

/-!
# Excluding the structure (*) for `m = 4` by a range argument

A word of a 4-net of order `4p` whose components are `p G_i` with `∑ G_i = 4` (structure (*) of
Prop. 3.2) has constant components, for every prime `p ≥ 17`. This replaces Lemma B, Theorem G'
and the scan of Theorem 5.4 (`notes/order_4p.md`); no characters are used.

Choose `r` and integer lifts `δ_i` of `x ↦ r x + c_i` with small differences on the support of
`G_i`. At every point `S = ∑ δ_i(ψ_i)` is constant mod `p` and moves by less than `2p`, so it takes
at most two values `v, v + p`. Summing `(S − v)(S − v − p) = 0` over the points (pairwise
independence) gives `p² − Q = y²`, where `Q = ∑_{j<k} |r (e_j − e_k)|²` depends only on the
autocorrelation. `FP e` says that some `r` contradicts this.
-/

open Finset

namespace MC.Range

variable {p : ℕ} [hpf : Fact p.Prime]

/-! ## Integer arithmetic -/

lemma ar1 {p A B C m : ℤ} (hp : 0 < p) (b1 : 2 * |A| < p) (b2 : 2 * |B| < p) (b3 : 2 * |C| < p)
    (hm : A - B - C = p * m) (T : |A| + |B| + |C| ≠ p) : A - B = C := by
  have a1 := abs_lt.1 (by linarith : |A| < p)
  have hA := le_abs_self A; have hA' := neg_abs_le A
  have hB := le_abs_self B; have hB' := neg_abs_le B
  have hC := le_abs_self C; have hC' := neg_abs_le C
  have hm1 : m < 2 := by
    by_contra hc
    have : p * 2 ≤ p * m := mul_le_mul_of_nonneg_left (by omega) hp.le
    linarith
  have hm2 : -2 < m := by
    by_contra hc
    have : p * m ≤ p * (-2) := mul_le_mul_of_nonneg_left (by omega) hp.le
    linarith
  obtain rfl | rfl | rfl : m = -1 ∨ m = 0 ∨ m = 1 := by omega
  · exact absurd (by rw [abs_of_nonpos (by linarith : A ≤ 0), abs_of_nonneg (by linarith : 0 ≤ B),
      abs_of_nonneg (by linarith : 0 ≤ C)]; linarith) T
  · linarith
  · exact absurd (by rw [abs_of_nonneg (by linarith : 0 ≤ A), abs_of_nonpos (by linarith : B ≤ 0),
      abs_of_nonpos (by linarith : C ≤ 0)]; linarith) T

lemma ar2 {p T m a b c d : ℤ} (hp : 0 < p) (h0 : 0 ≤ T) (hm : T = p * m) (hT : T = a + b + c + d)
    (ha : 2 * |a| < p) (hb : 2 * |b| < p) (hc : 2 * |c| < p) (hd : 2 * |d| < p) :
    T * (T - p) = 0 := by
  have := le_abs_self a; have := le_abs_self b; have := le_abs_self c; have := le_abs_self d
  have hm1 : m < 2 := by
    by_contra hc
    have : p * 2 ≤ p * m := mul_le_mul_of_nonneg_left (by omega) hp.le
    linarith
  have hm2 : -1 < m := by
    by_contra hc
    have : p * m ≤ p * (-1) := mul_le_mul_of_nonneg_left (by omega) hp.le
    linarith
  obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
  · rw [hm]; ring
  · rw [hm]; ring

lemma ar3 {p T m a b c d : ℤ} (hp : 0 < p) (h0 : 0 ≤ T) (hm : T = p * m) (hT : T = a + b + c + d)
    (ha : 4 * |a| < p) (hb : 4 * |b| < p) (hc : 4 * |c| < p) (hd : 4 * |d| < p) :
    T * (T - 0) = 0 := by
  have := le_abs_self a; have := le_abs_self b; have := le_abs_self c; have := le_abs_self d
  have hm1 : m < 1 := by
    by_contra hc
    have : p * 1 ≤ p * m := mul_le_mul_of_nonneg_left (by omega) hp.le
    linarith
  have hm2 : -1 < m := by
    by_contra hc
    have : p * m ≤ p * (-1) := mul_le_mul_of_nonneg_left (by omega) hp.le
    linarith
  obtain rfl : m = 0 := by omega
  rw [hm]; ring

/-- The autocorrelation of the multiset `e`. -/
def cnt (e : Fin 4 → ZMod p) (d : ZMod p) : ℤ := ∑ j, ∑ k, if e k - e j = d then 1 else 0

/-- Twice the sum of the squared circular distances of `r e`. -/
def Q2 (r : ZMod p) (e : Fin 4 → ZMod p) : ℤ := ∑ j, ∑ k, (r * (e k - e j)).valMinAbs ^ 2

/-- An integer lift of `x ↦ r x + c` with the smallest differences on `e`. -/
def Lift (r : ZMod p) (e : Fin 4 → ZMod p) : Prop :=
  ∃ (δ : ZMod p → ℤ) (c : ZMod p), (∀ x, (δ x : ZMod p) = r * x + c) ∧
    ∀ j k, δ (e k) - δ (e j) = (r * (e k - e j)).valMinAbs

/-- The condition on a multiset `e` that excludes it as a component of (*). -/
def FP (e : Fin 4 → ZMod p) : Prop :=
  ∃ (r : ZMod p) (q : ℤ),
    (q = p ∨ (q = 0 ∧ ∀ j k, 4 * |(r * (e k - e j)).valMinAbs| < p)) ∧
    (∀ y : ℤ, 2 * q ^ 2 - Q2 r e ≠ 2 * y ^ 2) ∧ ∀ e', cnt e' = cnt e → Lift r e'

lemma cnt_sum (e : Fin 4 → ZMod p) (φ : ZMod p → ℤ) :
    ∑ d, cnt e d * φ d = ∑ j, ∑ k, φ (e k - e j) := by
  unfold cnt
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro k _
  simp

lemma cnt_mem {e e' : Fin 4 → ZMod p} (h : cnt e' = cnt e) (j k : Fin 4) :
    ∃ j' k', e' k - e' j = e k' - e j' := by
  by_contra hc
  push Not at hc
  have h0 : cnt e (e' k - e' j) = 0 := by
    unfold cnt
    exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => if_neg fun x => hc a b x.symm
  rw [← h] at h0
  unfold cnt at h0
  have nn : ∀ a b, (0 : ℤ) ≤ if e' b - e' a = e' k - e' j then 1 else 0 := by
    intro a b; split_ifs <;> norm_num
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => Finset.sum_nonneg fun b _ => nn a b)).1
    h0 j (mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => nn j b)).1 h1 k (mem_univ _)
  simp at h2

lemma Q2_congr {e e' : Fin 4 → ZMod p} (h : cnt e' = cnt e) (r : ZMod p) : Q2 r e' = Q2 r e := by
  unfold Q2
  rw [← cnt_sum e' (fun d => (r * d).valMinAbs ^ 2), ← cnt_sum e (fun d => (r * d).valMinAbs ^ 2), h]

lemma FP_scale {e : Fin 4 → ZMod p} (ρ c : ZMod p) (h : FP (fun j => ρ * (e j - c))) : FP e := by
  obtain ⟨r, q, h1, h2, h3⟩ := h
  have key : ∀ (e : Fin 4 → ZMod p) j k,
      r * (ρ * (e k - c) - ρ * (e j - c)) = r * ρ * (e k - e j) := fun e j k => by ring
  have hc : ∀ e : Fin 4 → ZMod p, ∀ d, cnt (fun j => ρ * (e j - c)) d =
      ∑ d', cnt e d' * (if ρ * d' = d then 1 else 0) := by
    intro e d
    rw [cnt_sum e (fun d' => if ρ * d' = d then 1 else 0)]
    unfold cnt
    simp only [show ∀ j k, ρ * (e k - c) - ρ * (e j - c) = ρ * (e k - e j) from
      fun j k => by ring]
  refine ⟨r * ρ, q, ?_, ?_, ?_⟩
  · simpa only [key] using h1
  · simpa only [Q2, key] using h2
  · intro e' he'
    obtain ⟨δ, c', hδ, hl⟩ := h3 (fun j => ρ * (e' j - c)) (by funext d; rw [hc, hc, he'])
    refine ⟨fun x => δ (ρ * (x - c)), r * ρ * (-c) + c', fun x => ?_, fun j k => ?_⟩
    · rw [hδ]; ring
    · have := hl j k; rwa [key] at this

lemma two_vma (hp2 : p ≠ 2) (z : ZMod p) : 2 * |z.valMinAbs| < p := by
  have h := z.valMinAbs_mem_Ioc
  have hodd : p % 2 = 1 := (hpf.out.eq_two_or_odd).resolve_left hp2
  have h1 := h.1; have h2 := h.2
  rw [abs_eq_max_neg]
  omega

/-- If no three circular distances of `r e` add up to `p`, everything homometric to `e` lifts. -/
lemma lift_of (hp2 : p ≠ 2) {r : ZMod p} {e : Fin 4 → ZMod p}
    (h : ∀ j1 k1 j2 k2 j3 k3, |(r * (e k1 - e j1)).valMinAbs| + |(r * (e k2 - e j2)).valMinAbs| +
      |(r * (e k3 - e j3)).valMinAbs| ≠ p) {e' : Fin 4 → ZMod p} (he : cnt e' = cnt e) :
    Lift r e' := by
  refine ⟨fun x => (r * (x - e' 0)).valMinAbs, -(r * e' 0), fun x => ?_, fun j k => ?_⟩
  · rw [ZMod.coe_valMinAbs]; ring
  · obtain ⟨j1, k1, h1⟩ := cnt_mem he 0 k
    obtain ⟨j2, k2, h2⟩ := cnt_mem he 0 j
    obtain ⟨j3, k3, h3⟩ := cnt_mem he j k
    have T := h j1 k1 j2 k2 j3 k3
    rw [← h1, ← h2, ← h3] at T
    have b1 := two_vma hp2 (r * (e' k - e' 0))
    have b2 := two_vma hp2 (r * (e' j - e' 0))
    have b3 := two_vma hp2 (r * (e' k - e' j))
    have hd : (p : ℤ) ∣ (r * (e' k - e' 0)).valMinAbs - (r * (e' j - e' 0)).valMinAbs -
        (r * (e' k - e' j)).valMinAbs := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1
      push_cast
      ring
    obtain ⟨m, hm⟩ := hd
    exact ar1 (by exact_mod_cast hpf.out.pos) b1 b2 b3 hm T

lemma rep {α : Type*} [Fintype α] [DecidableEq α] : ∀ (n : ℕ) (G : α → ℕ), ∑ u, G u = n →
    ∃ e : Fin n → α, ∀ u, G u = ∑ j, if e j = u then 1 else 0
  | 0, G, h => ⟨Fin.elim0, fun u => by
      simpa using (Finset.sum_eq_zero_iff.1 h) u (mem_univ u)⟩
  | n + 1, G, h => by
    obtain ⟨u0, -, hu⟩ : ∃ u ∈ univ, G u ≠ 0 := by
      by_contra hc
      push Not at hc
      rw [Finset.sum_eq_zero hc] at h; omega
    have e1 : ∀ u, G u = (G u - if u0 = u then 1 else 0) + if u0 = u then 1 else 0 := by
      intro u; split_ifs with h'
      · subst h'; omega
      · simp
    have : ∑ u, (G u - if u0 = u then 1 else 0) = n := by
      rw [Finset.sum_congr rfl (fun u _ => e1 u), Finset.sum_add_distrib] at h
      simp at h
      simpa using h
    obtain ⟨e, he⟩ := rep n _ this
    refine ⟨Fin.cons u0 e, fun u => ?_⟩
    rw [Fin.sum_univ_succ, e1 u, he u]
    simp only [Fin.cons_zero, Fin.cons_succ]; ring

lemma rep_sum {G : ZMod p → ℕ} {e : Fin 4 → ZMod p} (he : ∀ u, G u = ∑ j, if e j = u then 1 else 0)
    (φ : ZMod p → ℤ) : ∑ u, (G u : ℤ) * φ u = ∑ j, φ (e j) := by
  have h : ∀ u, (G u : ℤ) * φ u = ∑ j, if e j = u then φ u else 0 := by
    intro u
    rw [he, Nat.cast_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro j _
    split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun u _ => h u), Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  simp

lemma corr_cnt {G : ZMod p → ℕ} {e : Fin 4 → ZMod p}
    (he : ∀ u, G u = ∑ j, if e j = u then 1 else 0) :
    CycP.corr (fun u => (G u : ℤ)) = cnt e := by
  funext d
  unfold CycP.corr
  rw [rep_sum he (fun c => (G (c + d) : ℤ))]
  unfold cnt
  apply Finset.sum_congr rfl; intro j _
  rw [he]; push_cast
  apply Finset.sum_congr rfl; intro k _
  simp only [sub_eq_iff_eq_add, add_comm]

end MC.Range

namespace MC.ProjectivePlane

open scoped Classical
open MC.Range

variable {P L : Type*} [Fintype P] [Fintype L] {p : ℕ} [hpf : Fact p.Prime] {n : ℕ}
variable {pl : ProjectivePlane P L n} {a : L} {κ : Fin 4 → P}

/-- The sum of `(S − v)(S − v − q)` over the points, `S = ∑ Λ_i(ℓ_i)`, by pairwise independence. -/
lemma quad_sum (hκ : Function.Injective κ) (ha : ∀ i, pl.inc (κ i) a) (Λ : Fin 4 → L → ℤ)
    (v q : ℤ) :
    ∑ x ∈ pl.aff a, ((∑ i, Λ i (pl.jn a x (κ i)) - v) * (∑ i, Λ i (pl.jn a x (κ i)) - v - q)) =
      mov n q (∑ ℓ ∈ pl.cls a (κ 0), Λ 0 ℓ) (∑ ℓ ∈ pl.cls a (κ 1), Λ 1 ℓ)
        (∑ ℓ ∈ pl.cls a (κ 2), Λ 2 ℓ) (∑ ℓ ∈ pl.cls a (κ 3), Λ 3 ℓ)
        (∑ ℓ ∈ pl.cls a (κ 0), Λ 0 ℓ ^ 2) (∑ ℓ ∈ pl.cls a (κ 1), Λ 1 ℓ ^ 2)
        (∑ ℓ ∈ pl.cls a (κ 2), Λ 2 ℓ ^ 2) (∑ ℓ ∈ pl.cls a (κ 3), Λ 3 ℓ ^ 2) v := by
  have ex : ∀ i : Fin 4, ∃ j, i ≠ j := by decide
  have p1 : ∀ i, ∑ x ∈ pl.aff a, Λ i (pl.jn a x (κ i)) = n * ∑ ℓ ∈ pl.cls a (κ i), Λ i ℓ := by
    intro i
    obtain ⟨j, hj⟩ := ex i
    rw [sum_cls_onep (ha i) (ha j) (hκ.ne hj) (Λ i)]
  have p2 : ∀ i, ∑ x ∈ pl.aff a, Λ i (pl.jn a x (κ i)) ^ 2 =
      n * ∑ ℓ ∈ pl.cls a (κ i), Λ i ℓ ^ 2 := by
    intro i
    obtain ⟨j, hj⟩ := ex i
    rw [sum_cls_onep (ha i) (ha j) (hκ.ne hj) (fun ℓ => Λ i ℓ ^ 2)]
  have p3 : ∀ i j, i ≠ j → ∑ x ∈ pl.aff a, Λ i (pl.jn a x (κ i)) * Λ j (pl.jn a x (κ j)) =
      (∑ ℓ ∈ pl.cls a (κ i), Λ i ℓ) * ∑ ℓ ∈ pl.cls a (κ j), Λ j ℓ := by
    intro i j hij
    rw [sum_aff_pair (ha i) (ha j) (hκ.ne hij) (fun ℓ m => Λ i ℓ * Λ j m), ← Finset.sum_mul_sum]
  have hc : ((pl.aff a).card : ℤ) = n * n := by
    rw [card_aff (ha 0) (ha 1) (hκ.ne (by decide))]; push_cast; ring
  have exp : ∀ q0 q1 q2 q3 : ℤ, (q0 + q1 + q2 + q3 - v) * (q0 + q1 + q2 + q3 - v - q) =
      q0 ^ 2 + q1 ^ 2 + q2 ^ 2 + q3 ^ 2 + 2 * (q0 * q1) + 2 * (q0 * q2) + 2 * (q0 * q3) +
      2 * (q1 * q2) + 2 * (q1 * q3) + 2 * (q2 * q3) - (2 * v + q) * q0 - (2 * v + q) * q1 -
      (2 * v + q) * q2 - (2 * v + q) * q3 + v * (v + q) := by intros; ring
  simp only [Fin.sum_univ_four, exp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, p1, p2, p3 0 1 (by decide), p3 0 2 (by decide), p3 0 3 (by decide),
    p3 1 2 (by decide), p3 1 3 (by decide), p3 2 3 (by decide), Finset.sum_const, nsmul_eq_mul, hc]
  unfold mov
  ring

end MC.ProjectivePlane

namespace MC.ProjectivePlane

open scoped Classical
open MC.Range

variable {P L : Type*} [Fintype P] [Fintype L] {p : ℕ} [hpf : Fact p.Prime]
variable {pl : ProjectivePlane P L (4 * p)} {a : L} {κ : Fin 4 → P}

/-- **Structure (*) is impossible for `m = 4`** when the multiset of one component satisfies `FP`. -/
theorem star_false (hp2 : p ≠ 2) (hκ : Function.Injective κ) (ha : ∀ i, pl.inc (κ i) a)
    {w : L → ZMod p} (hrel : ∀ x, ¬ pl.inc x a → ∑ i, w (pl.jn a x (κ i)) = 0)
    {G : Fin 4 → ZMod p → ℕ} (hG : ∀ i u, pl.cz a (κ i) w u = p * G i u)
    {e : Fin 4 → Fin 4 → ZMod p} (he : ∀ i u, G i u = ∑ j, if e i j = u then 1 else 0)
    (hc : ∀ i, Range.cnt (e i) = Range.cnt (e 0)) (hF : FP (e 0)) : False := by
  obtain ⟨r, q, hq, hQ, hL⟩ := hF
  choose δ c hδ hl using fun i => hL (e i) (hc i)
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hpf.out.pos
  -- sums over a class
  have cs : ∀ i (φ : ZMod p → ℤ), ∑ ℓ ∈ pl.cls a (κ i), φ (w ℓ) = p * ∑ j, φ (e i j) := by
    intro i φ
    rw [sum_clsp (κ i) w φ, ← rep_sum (he i) φ, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro u _
    have := hG i u; unfold cz at this; rw [this]; ring
  -- values lie on the support
  have mem : ∀ i ℓ, pl.IsCls a (κ i) ℓ → ∃ j, e i j = w ℓ := by
    intro i ℓ hℓ
    by_contra hn
    push Not at hn
    have h0 : G i (w ℓ) = 0 := by
      rw [he]; exact Finset.sum_eq_zero fun j _ => if_neg (hn j)
    have h1 : 0 < pl.cntp a (κ i) w (w ℓ) :=
      Finset.card_pos.2 ⟨ℓ, Finset.mem_filter.2 ⟨mem_cls.2 hℓ, rfl⟩⟩
    have := hG i (w ℓ); unfold cz at this; rw [h0] at this
    simp at this; omega
  have hcl : ∀ i x, ¬ pl.inc x a → pl.IsCls a (κ i) (pl.jn a x (κ i)) := fun i x hx =>
    isCls_jn hx (ha i)
  set T : P → ℤ := fun x => ∑ i, δ i (w (pl.jn a x (κ i))) with hT
  have ne : (pl.aff a).Nonempty := by
    rw [← Finset.card_pos, card_aff (ha 0) (ha 1) (hκ.ne (by decide))]
    have := hpf.out.pos; positivity
  obtain ⟨x0, hx0, hmin⟩ := Finset.exists_min_image (pl.aff a) T ne
  have cong : ∀ x ∈ pl.aff a, (T x : ZMod p) = ∑ i, c i := by
    intro x hx
    simp only [hT]; push_cast
    simp only [hδ, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hrel x (mem_aff.1 hx)]; ring
  -- differences
  have diff : ∀ i, ∀ x ∈ pl.aff a, ∃ j k, δ i (w (pl.jn a x (κ i))) - δ i (w (pl.jn a x0 (κ i))) =
      (r * (e i k - e i j)).valMinAbs := by
    intro i x hx
    obtain ⟨k, hk⟩ := mem i _ (hcl i x (mem_aff.1 hx))
    obtain ⟨j, hj⟩ := mem i _ (hcl i x0 (mem_aff.1 hx0))
    exact ⟨j, k, by rw [← hk, ← hj, hl]⟩
  have two : ∀ x ∈ pl.aff a, (T x - T x0) * (T x - T x0 - q) = 0 := by
    intro x hx
    have h0 : T x0 ≤ T x := hmin x hx
    obtain ⟨m, hm⟩ : (p : ℤ) ∣ T x - T x0 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1
      push_cast; rw [cong x hx, cong x0 hx0, sub_self]
    have dT : T x - T x0 = ∑ i, (δ i (w (pl.jn a x (κ i))) - δ i (w (pl.jn a x0 (κ i)))) := by
      simp only [hT, Finset.sum_sub_distrib]
    rw [Fin.sum_univ_four] at dT
    obtain ⟨j0, k0, d0⟩ := diff 0 x hx
    obtain ⟨j1, k1, d1⟩ := diff 1 x hx
    obtain ⟨j2, k2, d2⟩ := diff 2 x hx
    obtain ⟨j3, k3, d3⟩ := diff 3 x hx
    rw [d0, d1, d2, d3] at dT
    rcases hq with rfl | ⟨rfl, hs⟩
    · exact ar2 hp0 (by linarith) hm dT (two_vma hp2 _) (two_vma hp2 _) (two_vma hp2 _)
        (two_vma hp2 _)
    · have B : ∀ i j k, 4 * |(r * (e i k - e i j)).valMinAbs| < p := fun i j k => by
        obtain ⟨j', k', h'⟩ := cnt_mem (hc i) j k
        rw [h']; exact hs j' k'
      exact ar3 hp0 (by linarith) hm dT (B _ _ _) (B _ _ _) (B _ _ _) (B _ _ _)
  have key := quad_sum hκ ha (fun i ℓ => δ i (w ℓ)) (T x0) q
  rw [Finset.sum_eq_zero (fun x hx => two x hx)] at key
  rw [cs 0 (δ 0), cs 1 (δ 1), cs 2 (δ 2), cs 3 (δ 3), cs 0 (fun z => δ 0 z ^ 2),
    cs 1 (fun z => δ 1 z ^ 2), cs 2 (fun z => δ 2 z ^ 2), cs 3 (fun z => δ 3 z ^ 2)] at key
  have qq : ∀ i, 8 * ∑ j, δ i (e i j) ^ 2 - 2 * (∑ j, δ i (e i j)) ^ 2 = Q2 r (e 0) := by
    intro i
    rw [← Q2_congr (hc i)]
    unfold Q2
    simp only [← hl i, Fin.sum_univ_four]; ring
  have q0 := qq 0; have q1 := qq 1; have q2 := qq 2; have q3 := qq 3
  generalize hM0 : ∑ j, δ 0 (e 0 j) = M0 at *
  generalize hM1 : ∑ j, δ 1 (e 1 j) = M1 at *
  generalize hM2 : ∑ j, δ 2 (e 2 j) = M2 at *
  generalize hM3 : ∑ j, δ 3 (e 3 j) = M3 at *
  generalize ∑ j, δ 0 (e 0 j) ^ 2 = N0 at *
  generalize ∑ j, δ 1 (e 1 j) ^ 2 = N1 at *
  generalize ∑ j, δ 2 (e 2 j) ^ 2 = N2 at *
  generalize ∑ j, δ 3 (e 3 j) ^ 2 = N3 at *
  generalize T x0 = v at *
  unfold mov at key
  push_cast at key
  have k2 : 2 * Q2 r (e 0) + (M0 + M1 + M2 + M3 - 4 * v) * (M0 + M1 + M2 + M3 - 4 * v - 4 * q) = 0 := by
    have : (2 * (p : ℤ) ^ 2) * (2 * Q2 r (e 0) + (M0 + M1 + M2 + M3 - 4 * v) *
        (M0 + M1 + M2 + M3 - 4 * v - 4 * q)) = 0 := by
      linear_combination -2 * key - (p : ℤ) ^ 2 * (q0 + q1 + q2 + q3)
    exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero two_ne_zero (pow_ne_zero 2 hp0.ne'))
  generalize M0 + M1 + M2 + M3 - 4 * v = X at k2
  have hX : Even X := by
    have hev : Even (X * (X - 4 * q)) := ⟨-Q2 r (e 0), by linarith⟩
    rcases Int.even_mul.1 hev with h | h
    · exact h
    · have : X = (X - 4 * q) + 2 * (2 * q) := by ring
      rw [this]; exact h.add (even_two_mul _)
  obtain ⟨Y, rfl⟩ := hX
  exact hQ (Y - q) (by linarith)

end MC.ProjectivePlane
