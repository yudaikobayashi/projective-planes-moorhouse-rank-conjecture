import MC.Count
import MC.LP5

/-!
# Counting in the nets of `Π ∖ a` (order 20, `F = F_5`)

* `cnt5 i f u`: the number of lines `ℓ` of the class `i` with `f ℓ = u`; `Bal5 i f`: all are 4.
* `sum_aff_pair`: a sum over the affine points is a double sum over the lines of two classes.
* `star_count`: if `h + s ψ` is balanced on a class for all `s`, then
  `#{h = r, ψ = c} = #{ψ = c} / 5` for all `r, c` ((∗) of §3.2).
* `bal5_of_rel` (Lemma 2.1), `pairing`, `rule_R` (Lemma 3.1).
* `lp_word`: Prop. 3.3 for a word whose components have multiplicities divisible by 5.
-/

open Finset
open scoped Classical

namespace MC

namespace ProjectivePlane

variable {P L : Type*} [Fintype P] [Fintype L]

lemma sum_aff_pair {n : ℕ} {pl : ProjectivePlane P L n} {a : L} {i j : P} (hi : pl.inc i a)
    (hj : pl.inc j a) (hij : i ≠ j) (F : L → L → ℤ) :
    ∑ x ∈ pl.aff a, F (pl.jn a x i) (pl.jn a x j) =
      ∑ ℓ ∈ pl.cls a i, ∑ m ∈ pl.cls a j, F ℓ m := by
  rw [← Finset.sum_product']
  apply Finset.sum_bij (fun x _ => (pl.jn a x i, pl.jn a x j))
  · intro x hx
    rw [mem_aff] at hx
    simp only [mem_product, mem_cls]
    exact ⟨isCls_jn hx hi, isCls_jn hx hj⟩
  · intro x hx y hy e
    rw [mem_aff] at hx hy
    simp only [Prod.mk.injEq] at e
    exact aff_ext hi hj hij hx hy e.1 e.2
  · rintro ⟨ℓ, m⟩ h
    simp only [mem_product, mem_cls] at h
    obtain ⟨x, hx, hxℓ, hxm⟩ := meet_aff hi hj hij h.1 h.2
    exact ⟨x, mem_aff.2 hx, by rw [jn_eq_of_cls hx hi h.1 hxℓ, jn_eq_of_cls hx hj h.2 hxm]⟩
  · intro x _; rfl

variable (pl : ProjectivePlane P L 20) (a : L)

/-- The number of lines `ℓ` of the class `i` with `f ℓ = u`. -/
noncomputable def cnt5 (i : P) (f : L → ZMod 5) (u : ZMod 5) : ℕ :=
  ((pl.cls a i).filter (fun ℓ => f ℓ = u)).card

/-- `f` is balanced on the class `i`. -/
def Bal5 (i : P) (f : L → ZMod 5) : Prop := ∀ u, pl.cnt5 a i f u = 4

variable {pl a}

/-- Sums over a class through the multiplicities. -/
lemma sum_cls (i : P) (f : L → ZMod 5) (φ : ZMod 5 → ℤ) :
    ∑ ℓ ∈ pl.cls a i, φ (f ℓ) = ∑ u, (pl.cnt5 a i f u : ℤ) * φ u := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := pl.cls a i) (t := univ) (g := f)
    (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_congr rfl (g := fun _ => φ u) (fun ℓ hℓ => by rw [(Finset.mem_filter.1 hℓ).2]),
    Finset.sum_const, nsmul_eq_mul]
  rfl

lemma cnt5_sum {i : P} (hi : pl.inc i a) (f : L → ZMod 5) :
    pl.cnt5 a i f 0 + pl.cnt5 a i f 1 + pl.cnt5 a i f 2 + pl.cnt5 a i f 3 + pl.cnt5 a i f 4 = 20 := by
  have := sum_cls (pl := pl) (a := a) i f (fun _ => 1)
  rw [Finset.sum_const, card_cls hi, sum_z5] at this
  simp only [nsmul_eq_mul, mul_one] at this
  exact_mod_cast this.symm

lemma bal5_of_const {i : P} (hi : pl.inc i a) {f : L → ZMod 5}
    (h : ∀ s, pl.cnt5 a i f s = pl.cnt5 a i f 0) : pl.Bal5 a i f := by
  have := cnt5_sum hi f
  have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
  intro u
  rw [h u]; omega

lemma cnt5_congr {i : P} {f g : L → ZMod 5} (h : ∀ ℓ, pl.IsCls a i ℓ → g ℓ = f ℓ) (u : ZMod 5) :
    pl.cnt5 a i g u = pl.cnt5 a i f u := by
  unfold cnt5
  congr 1
  apply Finset.filter_congr
  intro ℓ hℓ
  rw [h ℓ (mem_cls.1 hℓ)]

lemma bal5_smul {i : P} {f g : L → ZMod 5} {c : ZMod 5} (hc : c ≠ 0)
    (h : ∀ ℓ, pl.IsCls a i ℓ → g ℓ = c * f ℓ) (hb : pl.Bal5 a i f) : pl.Bal5 a i g := by
  intro u
  rw [← hb (c⁻¹ * u)]
  unfold cnt5
  congr 1
  apply Finset.filter_congr
  intro ℓ hℓ
  rw [h ℓ (mem_cls.1 hℓ)]
  constructor
  · rintro rfl; rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  · intro e; rw [e, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]

lemma bal5_smul_iff {i : P} {f g : L → ZMod 5} {c : ZMod 5} (hc : c ≠ 0)
    (h : ∀ ℓ, pl.IsCls a i ℓ → g ℓ = c * f ℓ) : pl.Bal5 a i g ↔ pl.Bal5 a i f :=
  ⟨bal5_smul (inv_ne_zero hc) (fun ℓ hℓ => by
    rw [h ℓ hℓ, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]), bal5_smul hc h⟩

lemma pt5 : ∀ x y r c : ZMod 5, (∑ s : ZMod 5, if x + s * y = r + s * c then 1 else 0) +
    (if y = c then 1 else 0) = 1 + 5 * (if x = r ∧ y = c then 1 else 0) := by
  decide +kernel

/-- The number of lines of the class `i` with `h = r` and `ψ = c`. -/
noncomputable def cnt2 (pl : ProjectivePlane P L 20) (a : L) (i : P) (h ψ : L → ZMod 5)
    (r c : ZMod 5) : ℕ :=
  ((pl.cls a i).filter (fun ℓ => h ℓ = r ∧ ψ ℓ = c)).card

/-- (∗) of §3.2, by adding the five lines through `(r, c)`. -/
lemma star_count {i : P} (hi : pl.inc i a) {h ψ : L → ZMod 5}
    (hb : ∀ s : ZMod 5, pl.Bal5 a i (fun ℓ => h ℓ + s * ψ ℓ)) (r c : ZMod 5) :
    pl.cnt5 a i ψ c = 5 * pl.cnt2 a i h ψ r c := by
  have e := Finset.sum_congr (rfl : pl.cls a i = pl.cls a i) (fun ℓ _ => pt5 (h ℓ) (ψ ℓ) r c)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_const,
    ← Finset.mul_sum, card_cls hi] at e
  simp only [← Finset.card_filter] at e
  have k : ∀ s : ZMod 5, ((pl.cls a i).filter (fun ℓ => h ℓ + s * ψ ℓ = r + s * c)).card = 4 :=
    fun s => hb s (r + s * c)
  simp only [k, Finset.sum_const, Finset.card_univ, ZMod.card] at e
  unfold cnt5 cnt2
  simp only [smul_eq_mul] at e
  omega

/-- (F2): on a class, `h` or one of the `f + s h` is not balanced. -/
lemma rule_F2 {i : P} (hi : pl.inc i a) (f h : L → ZMod 5) :
    ¬ pl.Bal5 a i h ∨ ∃ s : ZMod 5, ¬ pl.Bal5 a i (fun ℓ => f ℓ + s * h ℓ) := by
  by_contra hc
  push_neg at hc
  have := star_count hi hc.2 0 0
  rw [hc.1 0] at this
  omega

/-! ## Lemma 2.1 -/

lemma cnt5_mul_eq {u v w : P} (hu : pl.inc u a) (hv : pl.inc v a) (hw : pl.inc w a) (huv : u ≠ v)
    (huw : u ≠ w) {g : L → ZMod 5}
    (hrel : ∀ x, ¬ pl.inc x a → g (pl.jn a x u) + g (pl.jn a x v) + g (pl.jn a x w) = 0)
    (s r : ZMod 5) :
    pl.cnt5 a u g s * pl.cnt5 a v g r = pl.cnt5 a u g s * pl.cnt5 a w g (-s - r) := by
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

/-- **Lemma 2.1.** If the component on the class `u` of a relation of the 3-net `{u, v, w}` is not
constant, the component on `w` is balanced. -/
lemma bal5_of_rel {u v w : P} (hu : pl.inc u a) (hv : pl.inc v a) (hw : pl.inc w a) (huv : u ≠ v)
    (huw : u ≠ w) {g : L → ZMod 5}
    (hrel : ∀ x, ¬ pl.inc x a → g (pl.jn a x u) + g (pl.jn a x v) + g (pl.jn a x w) = 0)
    (hnc : ¬ pl.ConstOn a (ZMod 5) g u) : pl.Bal5 a w g := by
  obtain ⟨ℓ0, h0⟩ := exists_cls (pl := pl) (a := a) (by norm_num) u
  have : ∃ ℓ1, pl.IsCls a u ℓ1 ∧ g ℓ1 ≠ g ℓ0 := by
    by_contra hc
    push_neg at hc
    exact hnc ⟨g ℓ0, hc⟩
  obtain ⟨ℓ1, h1, hne⟩ := this
  have p0 : 0 < pl.cnt5 a u g (g ℓ0) :=
    Finset.card_pos.2 ⟨ℓ0, Finset.mem_filter.2 ⟨mem_cls.2 h0, rfl⟩⟩
  have p1 : 0 < pl.cnt5 a u g (g ℓ1) :=
    Finset.card_pos.2 ⟨ℓ1, Finset.mem_filter.2 ⟨mem_cls.2 h1, rfl⟩⟩
  have E0 : ∀ r, pl.cnt5 a v g r = pl.cnt5 a w g (-(g ℓ0) - r) := fun r =>
    Nat.eq_of_mul_eq_mul_left p0 (cnt5_mul_eq hu hv hw huv huw hrel _ r)
  have E1 : ∀ r, pl.cnt5 a v g r = pl.cnt5 a w g (-(g ℓ1) - r) := fun r =>
    Nat.eq_of_mul_eq_mul_left p1 (cnt5_mul_eq hu hv hw huv huw hrel _ r)
  obtain ⟨d, hd⟩ : ∃ d, d = g ℓ0 - g ℓ1 := ⟨_, rfl⟩
  have hd0 : d ≠ 0 := by rw [hd]; exact sub_ne_zero.2 (Ne.symm hne)
  have H : ∀ y, pl.cnt5 a w g y = pl.cnt5 a w g (y + d) := by
    intro y
    have := (E0 (-(g ℓ0) - y)).symm.trans (E1 (-(g ℓ0) - y))
    have e1 : -(g ℓ0) - (-(g ℓ0) - y) = y := by ring
    have e2 : -(g ℓ1) - (-(g ℓ0) - y) = y + d := by rw [hd]; ring
    rwa [e1, e2] at this
  have H0 := H 0
  have H1 := H 1
  have H2 := H 2
  have H3 := H 3
  have H4 := H 4
  apply bal5_of_const hw
  rw [forall_z5]
  rcases z5_cases d with rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hd0
  all_goals
    simp only [z5] at H0 H1 H2 H3 H4
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> omega

/-! ## Lemma 3.1 -/

lemma ci_cnt (N : ZMod 5 → ℕ) (u : ZMod 5) : LP5.ci N u = (N u : ℤ) := rfl

lemma aff_conv {i j : P} (hi : pl.inc i a) (hj : pl.inc j a) (hij : i ≠ j) (f g : L → ZMod 5)
    (s : ZMod 5) :
    ((((pl.aff a).filter (fun x => f (pl.jn a x i) + g (pl.jn a x j) = s)).card : ℕ) : ℤ) =
      R5.conv (LP5.ci (pl.cnt5 a i f)) (LP5.ci (pl.cnt5 a j g)) s := by
  rw [Finset.card_filter]
  push_cast
  rw [sum_aff_pair hi hj hij (fun ℓ m => if f ℓ + g m = s then (1 : ℤ) else 0)]
  have h1 : ∀ ℓ, ∑ m ∈ pl.cls a j, (if f ℓ + g m = s then (1 : ℤ) else 0) =
      (pl.cnt5 a j g (s - f ℓ) : ℤ) := by
    intro ℓ
    rw [sum_cls j g (fun v => if f ℓ + v = s then (1 : ℤ) else 0), Finset.sum_eq_single (s - f ℓ)]
    · rw [if_pos (by ring), mul_one]
    · intro b _ hb
      rw [if_neg (fun e => hb (by linear_combination e)), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl (fun ℓ _ => h1 ℓ),
    sum_cls i f (fun u => (pl.cnt5 a j g (s - u) : ℤ)), sum_z5]
  rfl

variable {κ : Fin 4 → P}

lemma sum4 : ∀ (i j k l : Fin 4), i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    ∀ g : Fin 4 → ZMod 5, ∑ q, g q = g i + g j + g k + g l := by
  intro i j k l h1 h2 h3 h4 h5 h6 g
  have : (Finset.univ : Finset (Fin 4)) = {i, j, k, l} := by
    revert i j k l; decide
  rw [this, Finset.sum_insert (by simp [h1, h2, h3]), Finset.sum_insert (by simp [h4, h5]),
    Finset.sum_insert (by simp [h6]), Finset.sum_singleton]
  ring

lemma fourth : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k → ∃ l, i ≠ l ∧ j ≠ l ∧ k ≠ l := by decide

lemma pairing (hκ : Function.Injective κ) (ha : ∀ i, pl.inc (κ i) a) {w : L → ZMod 5}
    (hrel : ∀ x, ¬ pl.inc x a → ∑ i, w (pl.jn a x (κ i)) = 0) {i j k l : Fin 4}
    (h1 : i ≠ j) (h2 : i ≠ k) (h3 : i ≠ l) (h4 : j ≠ k) (h5 : j ≠ l) (h6 : k ≠ l) (s : ZMod 5) :
    R5.conv (LP5.ci (pl.cnt5 a (κ i) w)) (LP5.ci (pl.cnt5 a (κ j) w)) s =
      R5.conv (LP5.ci (pl.cnt5 a (κ k) w)) (LP5.ci (pl.cnt5 a (κ l) w)) (-s) := by
  rw [← aff_conv (ha i) (ha j) (hκ.ne h1) w w s, ← aff_conv (ha k) (ha l) (hκ.ne h6) w w (-s)]
  congr 2
  apply Finset.filter_congr
  intro x hx
  have := hrel x (mem_aff.1 hx)
  rw [sum4 i j k l h1 h2 h3 h4 h5 h6] at this
  constructor <;> intro e <;> linear_combination this - e

/-- **Lemma 3.1** (R): if two components of a relation of a 4-net are not balanced, none is. -/
lemma rule_R (hκ : Function.Injective κ) (ha : ∀ i, pl.inc (κ i) a) {w : L → ZMod 5}
    (hrel : ∀ x, ¬ pl.inc x a → ∑ i, w (pl.jn a x (κ i)) = 0) {i j : Fin 4} (hij : i ≠ j)
    (hi : ¬ pl.Bal5 a (κ i) w) (hj : ¬ pl.Bal5 a (κ j) w) (k : Fin 4) : ¬ pl.Bal5 a (κ k) w := by
  intro hk
  have hik : i ≠ k := fun e => hi (e ▸ hk)
  have hjk : j ≠ k := fun e => hj (e ▸ hk)
  obtain ⟨l, h1, h2, h3⟩ := fourth i j k hij hik hjk
  have c : ∀ s, R5.conv (LP5.ci (pl.cnt5 a (κ k) w)) (LP5.ci (pl.cnt5 a (κ l) w)) s = 80 := by
    intro s
    have e := cnt5_sum (ha l) w
    simp only [R5.conv, R5.S5, LP5.ci, hk 0, hk 1, hk 2, hk 3, hk 4]
    rcases z5_cases s with rfl | rfl | rfl | rfl | rfl <;> simp only [z5] <;> omega
  rcases R5.conv_const _ _ (fun s => by
      rw [pairing hκ ha hrel hij hik h1 hjk h2 h3 s, pairing hκ ha hrel hij hik h1 hjk h2 h3 0,
        c, c]) with h | h
  · exact hi (bal5_of_const (ha i) (fun s => by simpa [LP5.ci] using h s))
  · exact hj (bal5_of_const (ha j) (fun s => by simpa [LP5.ci] using h s))

/-! ## Prop. 3.3 in the net -/

lemma lam_sum (r a0 a1 a2 a3 c0 c1 c2 c3 : ZMod 5) (h : c0 + c1 + c2 + c3 = 0) (v : ℤ)
    (hv : (v : ZMod 5) = -(r * (a0 + a1 + a2 + a3))) :
    0 ≤ (LP5.lam r a0 c0 + LP5.lam r a1 c1 + LP5.lam r a2 c2 + LP5.lam r a3 c3 - v) *
      (LP5.lam r a0 c0 + LP5.lam r a1 c1 + LP5.lam r a2 c2 + LP5.lam r a3 c3 - v - 5) := by
  have hd : (5 : ℤ) ∣ LP5.lam r a0 c0 + LP5.lam r a1 c1 + LP5.lam r a2 c2 + LP5.lam r a3 c3 - v := by
    have : ((LP5.lam r a0 c0 + LP5.lam r a1 c1 + LP5.lam r a2 c2 + LP5.lam r a3 c3 - v : ℤ) :
        ZMod 5) = 0 := by
      push_cast
      simp only [LP5.lam, Int.cast_natCast, ZMod.natCast_zmod_val]
      rw [hv]
      linear_combination r * h
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).1 this
  obtain ⟨k, hk⟩ := hd
  rw [hk]
  rcases le_or_gt k 0 with h | h
  · nlinarith
  · nlinarith

lemma sum_cls_one {i j : P} (hi : pl.inc i a) (hj : pl.inc j a) (hij : i ≠ j) (φ : L → ℤ) :
    ∑ x ∈ pl.aff a, φ (pl.jn a x i) = 20 * ∑ ℓ ∈ pl.cls a i, φ ℓ := by
  rw [sum_aff_pair hi hj hij (fun ℓ _ => φ ℓ)]
  simp only [Finset.sum_const, card_cls hj, Finset.mul_sum, nsmul_eq_mul]
  norm_num

/-- **Prop. 3.3** for a relation of a 4-net whose components have multiplicities `5 g_i`. -/
theorem lp_word (hκ : Function.Injective κ) (ha : ∀ i, pl.inc (κ i) a) {w : L → ZMod 5}
    (hrel : ∀ x, ¬ pl.inc x a → ∑ i, w (pl.jn a x (κ i)) = 0) (g : Fin 4 → ZMod 5 → ℕ)
    (hg : ∀ i c, pl.cnt5 a (κ i) w c = 5 * g i c) :
    (∀ i, ∃ z, pl.cnt5 a (κ i) w z = 20) ∨
    ∃ u : Fin 4 → ZMod 5, ∑ i, u i = 0 ∧
      ∀ i c, pl.cnt5 a (κ i) w c = if c = u i then 0 else 5 := by
  have hS : ∀ i, R5.S5 (g i) = 4 := by
    intro i
    have := cnt5_sum (ha i) w
    simp only [hg] at this
    simp only [R5.S5]; omega
  have hpair : ∀ i j k l : Fin 4, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l → ∀ s,
      R5.conv (LP5.ci (g i)) (LP5.ci (g j)) s = R5.conv (LP5.ci (g k)) (LP5.ci (g l)) (-s) := by
    intro i j k l h1 h2 h3 h4 h5 h6 s
    have := pairing hκ ha hrel h1 h2 h3 h4 h5 h6 s
    simp only [R5.conv, R5.S5, LP5.ci, hg] at this ⊢
    push_cast at this
    linarith
  have hmom : ∀ (r a0 a1 a2 a3 : ZMod 5) (v : ℤ), (v : ZMod 5) = -(r * (a0 + a1 + a2 + a3)) →
      0 ≤ LP5.momv (LP5.st r (g 0) a0) (LP5.st r (g 1) a1) (LP5.st r (g 2) a2)
        (LP5.st r (g 3) a3) v := by
    intro r a0 a1 a2 a3 v hv
    obtain ⟨A, hA⟩ : ∃ A : Fin 4 → ZMod 5, A = ![a0, a1, a2, a3] := ⟨_, rfl⟩
    obtain ⟨Λ, hΛ⟩ : ∃ Λ : Fin 4 → L → ℤ, ∀ i ℓ, Λ i ℓ = LP5.lam r (A i) (w ℓ) := ⟨_, fun _ _ => rfl⟩
    have m1 : ∀ i, ∑ ℓ ∈ pl.cls a (κ i), Λ i ℓ = 5 * (LP5.st r (g i) (A i)).1 := by
      intro i
      simp only [hΛ]
      rw [sum_cls (κ i) w (fun c => LP5.lam r (A i) c), sum_z5]
      simp only [LP5.st, R5.S5, hg]; push_cast; ring
    have m2 : ∀ i, ∑ ℓ ∈ pl.cls a (κ i), Λ i ℓ ^ 2 = 5 * (LP5.st r (g i) (A i)).2 := by
      intro i
      simp only [hΛ]
      rw [sum_cls (κ i) w (fun c => LP5.lam r (A i) c ^ 2), sum_z5]
      simp only [LP5.st, R5.S5, hg]; push_cast; ring
    have ex : ∀ i : Fin 4, ∃ j, i ≠ j := by decide
    have p1 : ∀ i, ∑ x ∈ pl.aff a, Λ i (pl.jn a x (κ i)) = 100 * (LP5.st r (g i) (A i)).1 := by
      intro i
      obtain ⟨j, hj⟩ := ex i
      rw [sum_cls_one (ha i) (ha j) (hκ.ne hj) (Λ i), m1]; ring
    have p2 : ∀ i, ∑ x ∈ pl.aff a, Λ i (pl.jn a x (κ i)) ^ 2 =
        100 * (LP5.st r (g i) (A i)).2 := by
      intro i
      obtain ⟨j, hj⟩ := ex i
      rw [sum_cls_one (ha i) (ha j) (hκ.ne hj) (fun ℓ => Λ i ℓ ^ 2), m2]; ring
    have p3 : ∀ i j, i ≠ j → ∑ x ∈ pl.aff a, Λ i (pl.jn a x (κ i)) * Λ j (pl.jn a x (κ j)) =
        25 * ((LP5.st r (g i) (A i)).1 * (LP5.st r (g j) (A j)).1) := by
      intro i j hij
      rw [sum_aff_pair (ha i) (ha j) (hκ.ne hij) (fun ℓ m => Λ i ℓ * Λ j m),
        ← Finset.sum_mul_sum, m1, m1]; ring
    have hc : ((pl.aff a).card : ℤ) = 400 := by
      rw [card_aff (ha 0) (ha 1) (hκ.ne (by decide))]; norm_num
    have key : 0 ≤ ∑ x ∈ pl.aff a, ((Λ 0 (pl.jn a x (κ 0)) + Λ 1 (pl.jn a x (κ 1)) +
        Λ 2 (pl.jn a x (κ 2)) + Λ 3 (pl.jn a x (κ 3)) - v) * (Λ 0 (pl.jn a x (κ 0)) +
        Λ 1 (pl.jn a x (κ 1)) + Λ 2 (pl.jn a x (κ 2)) + Λ 3 (pl.jn a x (κ 3)) - v - 5)) := by
      apply Finset.sum_nonneg
      intro x hx
      have h0 := hrel x (mem_aff.1 hx)
      rw [Fin.sum_univ_four] at h0
      simp only [hΛ]
      exact lam_sum r _ _ _ _ _ _ _ _ h0 v (by rw [hv, hA]; rfl)
    have exp : ∀ q0 q1 q2 q3 : ℤ, (q0 + q1 + q2 + q3 - v) * (q0 + q1 + q2 + q3 - v - 5) =
        q0 ^ 2 + q1 ^ 2 + q2 ^ 2 + q3 ^ 2 + 2 * (q0 * q1) + 2 * (q0 * q2) + 2 * (q0 * q3) +
        2 * (q1 * q2) + 2 * (q1 * q3) + 2 * (q2 * q3) - (2 * v + 5) * q0 - (2 * v + 5) * q1 -
        (2 * v + 5) * q2 - (2 * v + 5) * q3 + v * (v + 5) := by intros; ring
    simp only [exp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, p1, p2,
      p3 0 1 (by decide), p3 0 2 (by decide), p3 0 3 (by decide), p3 1 2 (by decide),
      p3 1 3 (by decide), p3 2 3 (by decide), Finset.sum_const, nsmul_eq_mul, hc] at key
    have e0 : A 0 = a0 := by rw [hA]; rfl
    have e1 : A 1 = a1 := by rw [hA]; rfl
    have e2 : A 2 = a2 := by rw [hA]; rfl
    have e3 : A 3 = a3 := by rw [hA]; rfl
    rw [e0, e1, e2, e3] at key
    unfold LP5.momv
    linarith
  rcases LP5.lp_main (g 0) (g 1) (g 2) (g 3) (hS 0) (hS 1) (hS 2) (hS 3)
    (hpair 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (hpair 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (hpair 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    hmom with ⟨h0, h1, h2, h3⟩ | ⟨u0, u1, u2, u3, hu, h0, h1, h2, h3⟩
  · left
    have : ∀ i, LP5.Conc (g i) := by
      intro i; fin_cases i <;> assumption
    intro i
    obtain ⟨z, hz⟩ := this i
    exact ⟨z, by rw [hg, hz]⟩
  · right
    refine ⟨![u0, u1, u2, u3], by rw [Fin.sum_univ_four]; exact hu, ?_⟩
    intro i c
    rw [hg]
    have : g i c = if c = (![u0, u1, u2, u3] : Fin 4 → ZMod 5) i then 0 else 1 := by
      fin_cases i
      · exact h0 c
      · exact h1 c
      · exact h2 c
      · exact h3 c
    rw [this]; split_ifs <;> rfl

end ProjectivePlane

end MC
