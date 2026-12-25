import MC.Count

/-!
# Relations of 3-nets and 4-nets in `Π ∖ a` (order 12, `F_3`)

* `bal_of_rel3` (Lemma 2.1).
* `conv_pairing`, `bal_pairing` (Lemma 3.1 in the form used).
* `lp_plane`: the hypotheses of `LP.lp_main` for the components of a relation of a 4-net.
-/

open Finset
open scoped Classical

namespace MC

namespace ProjectivePlane

variable {P L : Type*} [Fintype P] [Fintype L] {pl : ProjectivePlane P L 12} {a : L}

lemma rel3_pt {u v w : P} (hu : pl.inc u a) (hv : pl.inc v a) (hw : pl.inc w a) (huv : u ≠ v)
    (huw : u ≠ w) (hvw : v ≠ w) {g : L → ZMod 3} (hg : g ∈ pl.rel a (ZMod 3) {u, v, w}) {x : P}
    (hx : ¬ pl.inc x a) : g (pl.jn a x u) + g (pl.jn a x v) + g (pl.jn a x w) = 0 := by
  have hK : ∀ k ∈ ({u, v, w} : Finset P), pl.inc k a := by
    intro k hk; simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl | rfl <;> assumption
  have := rel_sum hK hg hx
  rw [Finset.sum_insert (by simp [huv, huw]), Finset.sum_insert (by simp [hvw]),
    Finset.sum_singleton] at this
  linear_combination this

lemma rel4_pt {c0 c1 c2 c3 : P} (h0 : pl.inc c0 a) (h1 : pl.inc c1 a) (h2 : pl.inc c2 a)
    (h3 : pl.inc c3 a) (d01 : c0 ≠ c1) (d02 : c0 ≠ c2) (d03 : c0 ≠ c3) (d12 : c1 ≠ c2)
    (d13 : c1 ≠ c3) (d23 : c2 ≠ c3) {g : L → ZMod 3}
    (hg : g ∈ pl.rel a (ZMod 3) {c0, c1, c2, c3}) {x : P} (hx : ¬ pl.inc x a) :
    g (pl.jn a x c0) + g (pl.jn a x c1) + g (pl.jn a x c2) + g (pl.jn a x c3) = 0 := by
  have hK : ∀ k ∈ ({c0, c1, c2, c3} : Finset P), pl.inc k a := by
    intro k hk; simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> assumption
  have := rel_sum hK hg hx
  rw [Finset.sum_insert (by simp [d01, d02, d03]), Finset.sum_insert (by simp [d12, d13]),
    Finset.sum_insert (by simp [d23]), Finset.sum_singleton] at this
  linear_combination this

lemma cnt_mul_eq {u v w : P} (hu : pl.inc u a) (hv : pl.inc v a) (hw : pl.inc w a) (huv : u ≠ v)
    (huw : u ≠ w) {g : L → ZMod 3}
    (hrel : ∀ x, ¬ pl.inc x a → g (pl.jn a x u) + g (pl.jn a x v) + g (pl.jn a x w) = 0)
    (s r : ZMod 3) :
    pl.cnt a u g s * pl.cnt a v g r = pl.cnt a u g s * pl.cnt a w g (-s - r) := by
  have e1 := card_aff_pair hu hv huv (fun ℓ => g ℓ = s) (fun ℓ => g ℓ = r)
  have e2 := card_aff_pair hu hw huw (fun ℓ => g ℓ = s) (fun ℓ => g ℓ = -s - r)
  refine e1.symm.trans (Eq.trans ?_ e2)
  congr 1
  apply Finset.filter_congr
  intro x hx
  have := hrel x (mem_aff.1 hx)
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by linear_combination this - h1 - h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by linear_combination this - h1 - h2⟩

/-- If the component on the class `u` of a relation of the 3-net `{u, v, w}` is not constant, the
component on `w` is balanced. -/
lemma bal_aux {u v w : P} (hu : pl.inc u a) (hv : pl.inc v a) (hw : pl.inc w a) (huv : u ≠ v)
    (huw : u ≠ w) {g : L → ZMod 3}
    (hrel : ∀ x, ¬ pl.inc x a → g (pl.jn a x u) + g (pl.jn a x v) + g (pl.jn a x w) = 0)
    (hnc : ¬ pl.ConstOn a (ZMod 3) g u) : pl.Bal a w g := by
  obtain ⟨ℓ0, h0⟩ := exists_cls (pl := pl) (a := a) (by norm_num) u
  have : ∃ ℓ1, pl.IsCls a u ℓ1 ∧ g ℓ1 ≠ g ℓ0 := by
    by_contra hc
    push_neg at hc
    exact hnc ⟨g ℓ0, hc⟩
  obtain ⟨ℓ1, h1, hne⟩ := this
  have p0 : 0 < pl.cnt a u g (g ℓ0) :=
    Finset.card_pos.2 ⟨ℓ0, Finset.mem_filter.2 ⟨mem_cls.2 h0, rfl⟩⟩
  have p1 : 0 < pl.cnt a u g (g ℓ1) :=
    Finset.card_pos.2 ⟨ℓ1, Finset.mem_filter.2 ⟨mem_cls.2 h1, rfl⟩⟩
  have E0 : ∀ r, pl.cnt a v g r = pl.cnt a w g (-(g ℓ0) - r) := fun r =>
    Nat.eq_of_mul_eq_mul_left p0 (cnt_mul_eq hu hv hw huv huw hrel _ r)
  have E1 : ∀ r, pl.cnt a v g r = pl.cnt a w g (-(g ℓ1) - r) := fun r =>
    Nat.eq_of_mul_eq_mul_left p1 (cnt_mul_eq hu hv hw huv huw hrel _ r)
  obtain ⟨d, hd⟩ : ∃ d, d = g ℓ0 - g ℓ1 := ⟨_, rfl⟩
  have hd0 : d ≠ 0 := by rw [hd]; exact sub_ne_zero.2 (Ne.symm hne)
  have H : ∀ y, pl.cnt a w g y = pl.cnt a w g (y + d) := by
    intro y
    have := (E0 (-(g ℓ0) - y)).symm.trans (E1 (-(g ℓ0) - y))
    have e1 : -(g ℓ0) - (-(g ℓ0) - y) = y := by ring
    have e2 : -(g ℓ1) - (-(g ℓ0) - y) = y + d := by rw [hd]; ring
    rwa [e1, e2] at this
  have H0 := H 0
  have H1 := H 1
  rcases z3_cases d with rfl | rfl | rfl
  · exact absurd rfl hd0
  · simp only [z3] at H0 H1
    exact bal_of_three hw H0 H1
  · simp only [z3] at H0 H1
    exact bal_of_three hw (H1.symm) (H1.trans H0)

/-- **Lemma 2.1.** A non-constant relation of a 3-net is balanced on its three classes. -/
lemma bal_of_rel3 {u v w : P} (hu : pl.inc u a) (hv : pl.inc v a) (hw : pl.inc w a) (huv : u ≠ v)
    (huw : u ≠ w) (hvw : v ≠ w) {g : L → ZMod 3} (hg : g ∈ pl.rel a (ZMod 3) {u, v, w})
    (hnc : g ∉ pl.CC a (ZMod 3)) : pl.Bal a u g ∧ pl.Bal a v g ∧ pl.Bal a w g := by
  have ncu : ¬ pl.ConstOn a (ZMod 3) g u := fun h =>
    hnc (three_mem_CC (by norm_num) hu hv hw huv huw hvw hg (Or.inl rfl) h)
  have ncv : ¬ pl.ConstOn a (ZMod 3) g v := fun h =>
    hnc (three_mem_CC (by norm_num) hu hv hw huv huw hvw hg (Or.inr (Or.inl rfl)) h)
  have pt : ∀ x, ¬ pl.inc x a → g (pl.jn a x u) + g (pl.jn a x v) + g (pl.jn a x w) = 0 :=
    fun x hx => rel3_pt hu hv hw huv huw hvw hg hx
  refine ⟨?_, ?_, ?_⟩
  · exact bal_aux hv hw hu hvw huv.symm (fun x hx => by linear_combination pt x hx) ncv
  · exact bal_aux hu hw hv huw huv (fun x hx => by linear_combination pt x hx) ncu
  · exact bal_aux hu hv hw huv huw pt ncu

lemma conv_pairing {c0 c1 c2 c3 : P} (h0 : pl.inc c0 a) (h1 : pl.inc c1 a) (h2 : pl.inc c2 a)
    (h3 : pl.inc c3 a) (d01 : c0 ≠ c1) (d23 : c2 ≠ c3) {w : L → ZMod 3}
    (hrel : ∀ x, ¬ pl.inc x a →
      w (pl.jn a x c0) + w (pl.jn a x c1) + w (pl.jn a x c2) + w (pl.jn a x c3) = 0)
    (s : ZMod 3) :
    LP.conv (pl.cnt a c0 w) (pl.cnt a c1 w) s = LP.conv (pl.cnt a c2 w) (pl.cnt a c3 w) (-s) := by
  rw [← card_aff_sum h0 h1 d01 w w s, ← card_aff_sum h2 h3 d23 w w (-s)]
  congr 1
  apply Finset.filter_congr
  intro x hx
  have := hrel x (mem_aff.1 hx)
  constructor <;> intro e <;> linear_combination this - e

lemma norm_arith (x0 x1 x2 y0 y1 y2 : ℕ) (k0 : x0 * y0 + x1 * y2 + x2 * y1 = 48)
    (k1 : x0 * y1 + x1 * y0 + x2 * y2 = 48) (k2 : x0 * y2 + x1 * y1 + x2 * y0 = 48) :
    (x0 = x1 ∧ x1 = x2) ∨ (y0 = y1 ∧ y1 = y2) := by
  zify at k0 k1 k2 ⊢
  have id : ((x0 : ℤ) ^ 2 + x1 ^ 2 + x2 ^ 2 - x0 * x1 - x1 * x2 - x0 * x2) *
      ((y0 : ℤ) ^ 2 + y1 ^ 2 + y2 ^ 2 - y0 * y1 - y1 * y2 - y0 * y2) =
      ((x0 : ℤ) * y0 + x1 * y2 + x2 * y1) ^ 2 + ((x0 : ℤ) * y1 + x1 * y0 + x2 * y2) ^ 2 +
        ((x0 : ℤ) * y2 + x1 * y1 + x2 * y0) ^ 2 -
        ((x0 : ℤ) * y0 + x1 * y2 + x2 * y1) * ((x0 : ℤ) * y1 + x1 * y0 + x2 * y2) -
        ((x0 : ℤ) * y1 + x1 * y0 + x2 * y2) * ((x0 : ℤ) * y2 + x1 * y1 + x2 * y0) -
        ((x0 : ℤ) * y0 + x1 * y2 + x2 * y1) * ((x0 : ℤ) * y2 + x1 * y1 + x2 * y0) := by ring
  rw [k0, k1, k2] at id
  norm_num at id
  have sq : ∀ p q r : ℤ, p ^ 2 + q ^ 2 + r ^ 2 - p * q - q * r - p * r = 0 → p = q ∧ q = r := by
    intro p q r h
    have h1 : (p - q) ^ 2 = 0 := by nlinarith [sq_nonneg (p - q), sq_nonneg (q - r), sq_nonneg (p - r)]
    have h2 : (q - r) ^ 2 = 0 := by nlinarith [sq_nonneg (p - q), sq_nonneg (q - r), sq_nonneg (p - r)]
    have h1' := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h1
    have h2' := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
    exact ⟨by linarith, by linarith⟩
  rcases id with h | h
  · exact Or.inl (sq _ _ _ h)
  · exact Or.inr (sq _ _ _ h)

/-- **Lemma 3.1** in the form used: for a relation of a 4-net and a splitting `{c0, c1} | {c2, c3}`
of the classes, if the component on `c2` is balanced, so is the one on `c0` or the one on `c1`. -/
lemma bal_pairing {c0 c1 c2 c3 : P} (h0 : pl.inc c0 a) (h1 : pl.inc c1 a) (h2 : pl.inc c2 a)
    (h3 : pl.inc c3 a) (d01 : c0 ≠ c1) (d23 : c2 ≠ c3) {w : L → ZMod 3}
    (hrel : ∀ x, ¬ pl.inc x a →
      w (pl.jn a x c0) + w (pl.jn a x c1) + w (pl.jn a x c2) + w (pl.jn a x c3) = 0)
    (hb : pl.Bal a c2 w) : pl.Bal a c0 w ∨ pl.Bal a c1 w := by
  have k0 := conv_pairing h0 h1 h2 h3 d01 d23 hrel 0
  have k1 := conv_pairing h0 h1 h2 h3 d01 d23 hrel 1
  have k2 := conv_pairing h0 h1 h2 h3 d01 d23 hrel 2
  simp only [LP.conv, LP.S3, z3, hb 0, hb 1, hb 2] at k0 k1 k2
  have s3 := cnt_sum h3 w
  rcases norm_arith (pl.cnt a c0 w 0) (pl.cnt a c0 w 1) (pl.cnt a c0 w 2) (pl.cnt a c1 w 0)
      (pl.cnt a c1 w 1) (pl.cnt a c1 w 2) (by omega) (by omega) (by omega) with h | h
  · exact Or.inl (bal_of_three h0 h.1 h.2)
  · exact Or.inr (bal_of_three h1 h.1 h.2)

/-- The hypotheses of `LP.lp_main` (with the counts, i.e. three times the multiplicities) for the
components of a relation of a 4-net. -/
lemma lp_plane {c0 c1 c2 c3 : P} (h0 : pl.inc c0 a) (h1 : pl.inc c1 a) (h2 : pl.inc c2 a)
    (h3 : pl.inc c3 a) (d01 : c0 ≠ c1) (d02 : c0 ≠ c2) (d03 : c0 ≠ c3) (d12 : c1 ≠ c2)
    (d13 : c1 ≠ c3) (d23 : c2 ≠ c3) {w : L → ZMod 3}
    (hrel : ∀ x, ¬ pl.inc x a →
      w (pl.jn a x c0) + w (pl.jn a x c1) + w (pl.jn a x c2) + w (pl.jn a x c3) = 0)
    (e0 e1 e2 : ZMod 3) :
    576 ≤ LP.lpvk 12 (pl.cnt a c0 w) (pl.cnt a c1 w) (pl.cnt a c2 w) (pl.cnt a c3 w) e0 e1 e2 := by
  have hpt : ∀ x ∈ pl.aff a, 4 ≤ _ := fun x hx =>
    LP.pt_ineq (w (pl.jn a x c0)) (w (pl.jn a x c1)) (w (pl.jn a x c2)) (w (pl.jn a x c3))
      e0 e1 e2 (hrel x (mem_aff.1 hx))
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_const, smul_eq_mul, card_aff h0 h1 d01] at hsum
  simp only [Finset.sum_add_distrib, ← Finset.card_filter] at hsum
  have q0 : ((pl.aff a).filter (fun x => w (pl.jn a x c0) = e0)).card = pl.cnt a c0 w e0 * 12 :=
    card_aff_one h0 h1 d01 (fun ℓ => w ℓ = e0)
  have q1 : ((pl.aff a).filter (fun x => w (pl.jn a x c1) = e1)).card = pl.cnt a c1 w e1 * 12 :=
    card_aff_one h1 h0 d01.symm (fun ℓ => w ℓ = e1)
  have q2 : ((pl.aff a).filter (fun x => w (pl.jn a x c2) = e2)).card = pl.cnt a c2 w e2 * 12 :=
    card_aff_one h2 h0 d02.symm (fun ℓ => w ℓ = e2)
  have q3 : ((pl.aff a).filter (fun x => w (pl.jn a x c3) = -e0 - e1 - e2)).card =
      pl.cnt a c3 w (-e0 - e1 - e2) * 12 :=
    card_aff_one h3 h0 d03.symm (fun ℓ => w ℓ = -e0 - e1 - e2)
  rw [q0, q1, q2, q3, card_aff_diff h0 h1 d01, card_aff_diff h0 h2 d02, card_aff_diff h0 h3 d03,
    card_aff_diff h1 h2 d12, card_aff_diff h1 h3 d13, card_aff_diff h2 h3 d23,
    card_aff_sum h0 h1 d01, card_aff_sum h0 h2 d02, card_aff_sum h0 h3 d03] at hsum
  unfold LP.lpvk
  omega

end ProjectivePlane

end MC
