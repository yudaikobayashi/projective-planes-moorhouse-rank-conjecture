import MC.LemmaX

/-!
# Theorem U for order 12 (`p = 3`) and Theorem C for order 12

`theoremU_12 : pl.TheoremUHyp a (ZMod 3)`: in `Π ∖ a` (order 12), a 4-net whose four 3-subnets are
special over `F_3` is of coherent type; no assumption on the dimension of the relation space.
Hence `theoremC_12_final : pl.HypMn1 a (ZMod 3) → False`.

By `coh_of_dep` it is enough to show that the four relations `t i` are dependent modulo constants
(`exists_dep`), i.e. to exclude the independent type. For `p = 3` this is done without exponential
sums:

* `w2`: for two of the relations, on each of the two other classes exactly one of `t_j ± t_k` is
  balanced, with opposite signs on the two classes ((F2) and (R) on the words of weight 2).
* After changing signs (`dep_neg0/2/3`), `indep_core`: the non-balanced forms on each class form a
  line (Prop. 6.2 for `p = 3`, by hand), `T` is the line spanned by `t1 + t2 + t3`, `t0 + t2 − t3`
  (Prop. 6.3 (a)); on the class `c0` the pair `(t1 − t2, t1 − t3)` has all fibres divisible by 3
  (`div3`, Prop. 6.3 (b)); each of the four words of `T` is constant or has multiplicities
  `(2, 1, 1)` (`word211`, Prop. 3.3); and four points of `F_3²` cannot project as `(2, 1, 1)` in
  all four directions (`four_proj_false`, §6.5).
-/

open Finset Module
open scoped Classical

namespace MC

/-- The table of a triple of functions. -/
lemma cell_sum3 {α : Type*} (S : Finset α) (f h g : α → ZMod 3)
    (Φ : ZMod 3 → ZMod 3 → ZMod 3 → Prop) [∀ s r e, Decidable (Φ s r e)] :
    (S.filter (fun x => Φ (f x) (h x) (g x))).card =
      ∑ s : ZMod 3, ∑ r : ZMod 3, ∑ e : ZMod 3,
        if Φ s r e then (S.filter (fun x => f x = s ∧ h x = r ∧ g x = e)).card else 0 := by
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := univ) (fun x _ => by simp)]
  apply Finset.sum_congr rfl
  intro s _
  have e1 : (S.filter (fun x => Φ (f x) (h x) (g x))).filter (fun x => f x = s) =
      (S.filter (fun x => f x = s)).filter (fun x => Φ s (h x) (g x)) := by
    ext x
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨hx, hp⟩, h1⟩
      exact ⟨⟨hx, h1⟩, by rw [← h1]; exact hp⟩
    · rintro ⟨⟨hx, h1⟩, hp⟩
      exact ⟨⟨hx, by rw [h1]; exact hp⟩, h1⟩
  rw [e1, cell_sum (S.filter (fun x => f x = s)) h g (Φ s)]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.filter_filter]

set_option maxHeartbeats 3200000 in
/-- If the nine functions `g + x f + y h` take every value 4 times on `S`, every fibre of
`(f, h)` has a number of elements divisible by 3. -/
lemma div3 {α : Type*} (S : Finset α) (f h g : α → ZMod 3)
    (b0 : ∀ u, (S.filter (fun x => g x = u)).card = 4)
    (b1 : ∀ u, (S.filter (fun x => g x + f x = u)).card = 4)
    (b2 : ∀ u, (S.filter (fun x => g x - f x = u)).card = 4)
    (b3 : ∀ u, (S.filter (fun x => g x + h x = u)).card = 4)
    (b4 : ∀ u, (S.filter (fun x => g x - h x = u)).card = 4)
    (b5 : ∀ u, (S.filter (fun x => g x + f x + h x = u)).card = 4)
    (b6 : ∀ u, (S.filter (fun x => g x + f x - h x = u)).card = 4)
    (b7 : ∀ u, (S.filter (fun x => g x - f x + h x = u)).card = 4)
    (b8 : ∀ u, (S.filter (fun x => g x - f x - h x = u)).card = 4) :
    ∀ s r, (S.filter (fun x => f x = s ∧ h x = r)).card =
      3 * (S.filter (fun x => f x = s ∧ h x = r ∧ g x = 0)).card := by
  obtain ⟨M, hM⟩ : ∃ M : ZMod 3 → ZMod 3 → ZMod 3 → ℕ,
      ∀ s r e, M s r e = (S.filter (fun x => f x = s ∧ h x = r ∧ g x = e)).card :=
    ⟨_, fun _ _ _ => rfl⟩
  have E : ∀ Φ : ZMod 3 → ZMod 3 → ZMod 3 → ZMod 3,
      (∀ u, (S.filter (fun x => Φ (f x) (h x) (g x) = u)).card = 4) →
      ∀ u, (∑ s : ZMod 3, ∑ r : ZMod 3, ∑ e : ZMod 3, if Φ s r e = u then M s r e else 0) = 4 := by
    intro Φ hb u
    have := cell_sum3 S f h g (fun s r e => Φ s r e = u)
    simp only [← hM] at this
    rw [← this]; exact hb u
  have key : ∀ s r, (S.filter (fun x => f x = s ∧ h x = r)).card =
      M s r 0 + M s r 1 + M s r 2 := by
    intro s r
    rw [card_fiber_z3 (S.filter (fun x => f x = s ∧ h x = r)) g, hM, hM, hM]
    simp only [Finset.filter_filter, and_assoc]
  have E0 := E (fun _ _ e => e) b0
  have E1 := E (fun s _ e => e + s) b1
  have E2 := E (fun s _ e => e - s) b2
  have E3 := E (fun _ r e => e + r) b3
  have E4 := E (fun _ r e => e - r) b4
  have E5 := E (fun s r e => e + s + r) b5
  have E6 := E (fun s r e => e + s - r) b6
  have E7 := E (fun s r e => e - s + r) b7
  have E8 := E (fun s r e => e - s - r) b8
  have a00 := E0 0; have a01 := E0 1; have a02 := E0 2
  have a10 := E1 0; have a11 := E1 1; have a12 := E1 2
  have a20 := E2 0; have a21 := E2 1; have a22 := E2 2
  have a30 := E3 0; have a31 := E3 1; have a32 := E3 2
  have a40 := E4 0; have a41 := E4 1; have a42 := E4 2
  have a50 := E5 0; have a51 := E5 1; have a52 := E5 2
  have a60 := E6 0; have a61 := E6 1; have a62 := E6 2
  have a70 := E7 0; have a71 := E7 1; have a72 := E7 2
  have a80 := E8 0; have a81 := E8 1; have a82 := E8 2
  clear E0 E1 E2 E3 E4 E5 E6 E7 E8 E
  simp only [sum_z3, z3] at a00 a01 a02 a10 a11 a12 a20 a21 a22 a30 a31 a32 a40 a41 a42
  simp only [sum_z3, z3] at a50 a51 a52 a60 a61 a62 a70 a71 a72 a80 a81 a82
  intro s r
  rw [key, ← hM]
  rcases z3_cases s with rfl | rfl | rfl <;> rcases z3_cases r with rfl | rfl | rfl <;> omega

/-- Four points of `F_3²` (with multiplicities `G`) cannot have multiplicities `(2, 1, 1)` in all
four directions (§6.5, `n = 12`). -/
lemma four_proj_false {α : Type*} (S : Finset α) (F H : α → ZMod 3) (G : ZMod 3 → ZMod 3 → ℕ)
    (hN : ∀ s r, (S.filter (fun x => F x = s ∧ H x = r)).card = 3 * G s r)
    (hF : ∃ u, ∀ c, (S.filter (fun x => F x = c)).card = if c = u then 6 else 3)
    (hH : ∃ u, ∀ c, (S.filter (fun x => H x = c)).card = if c = u then 6 else 3)
    (hP : ∃ u, ∀ c, (S.filter (fun x => F x + H x = c)).card = if c = u then 6 else 3)
    (hM : ∃ u, ∀ c, (S.filter (fun x => F x - H x = c)).card = if c = u then 6 else 3) :
    False := by
  have E : ∀ Φ : ZMod 3 → ZMod 3 → ZMod 3,
      (∃ u, ∀ c, (S.filter (fun x => Φ (F x) (H x) = c)).card = if c = u then 6 else 3) →
      ((∑ s : ZMod 3, ∑ r : ZMod 3, if Φ s r = 0 then G s r else 0) = 2 ∧
        (∑ s : ZMod 3, ∑ r : ZMod 3, if Φ s r = 1 then G s r else 0) = 1 ∧
        (∑ s : ZMod 3, ∑ r : ZMod 3, if Φ s r = 2 then G s r else 0) = 1) ∨
      ((∑ s : ZMod 3, ∑ r : ZMod 3, if Φ s r = 0 then G s r else 0) = 1 ∧
        (∑ s : ZMod 3, ∑ r : ZMod 3, if Φ s r = 1 then G s r else 0) = 2 ∧
        (∑ s : ZMod 3, ∑ r : ZMod 3, if Φ s r = 2 then G s r else 0) = 1) ∨
      ((∑ s : ZMod 3, ∑ r : ZMod 3, if Φ s r = 0 then G s r else 0) = 1 ∧
        (∑ s : ZMod 3, ∑ r : ZMod 3, if Φ s r = 1 then G s r else 0) = 1 ∧
        (∑ s : ZMod 3, ∑ r : ZMod 3, if Φ s r = 2 then G s r else 0) = 2) := by
    rintro Φ ⟨u, hu⟩
    have e : ∀ c, 3 * (∑ s : ZMod 3, ∑ r : ZMod 3, if Φ s r = c then G s r else 0) =
        if c = u then 6 else 3 := by
      intro c
      rw [← hu c, cell_sum S F H (fun s r => Φ s r = c), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      rw [hN]
      split_ifs <;> simp
    have e0 := e 0
    have e1 := e 1
    have e2 := e 2
    rcases z3_cases u with rfl | rfl | rfl <;> simp only [z3] at e0 e1 e2 <;> omega
  have A := E (fun s _ => s) hF
  have B := E (fun _ r => r) hH
  have C := E (fun s r => s + r) hP
  have D := E (fun s r => s - r) hM
  simp only [sum_z3, z3] at A B C D
  rcases A with A | A | A <;> rcases B with B | B | B <;> rcases C with C | C | C <;>
    rcases D with D | D | D <;> omega

namespace ProjectivePlane

variable {P L : Type*} [Fintype P] [Fintype L] {pl : ProjectivePlane P L 12} {a : L}

lemma shape_congr {i : P} {w g : L → ZMod 3} (h : ∀ ℓ, pl.IsCls a i ℓ → g ℓ = w ℓ)
    (hs : ∃ u, ∀ c, pl.cnt a i w c = if c = u then 6 else 3) :
    ∃ u, ∀ c, pl.cnt a i g c = if c = u then 6 else 3 := by
  obtain ⟨u, hu⟩ := hs
  exact ⟨u, fun c => by rw [cnt_congr h c]; exact hu c⟩

lemma shape_neg {i : P} {w g : L → ZMod 3} (h : ∀ ℓ, pl.IsCls a i ℓ → g ℓ = -w ℓ)
    (hs : ∃ u, ∀ c, pl.cnt a i w c = if c = u then 6 else 3) :
    ∃ u, ∀ c, pl.cnt a i g c = if c = u then 6 else 3 := by
  obtain ⟨u, hu⟩ := hs
  refine ⟨-u, fun c => ?_⟩
  have : pl.cnt a i g c = pl.cnt a i w (-c) := by
    unfold cnt
    congr 1
    apply Finset.filter_congr
    intro ℓ hℓ
    rw [h ℓ (mem_cls.1 hℓ)]
    exact neg_eq_iff_eq_neg
  rw [this, hu]
  by_cases hc : c = -u
  · rw [if_pos hc, if_pos (by rw [hc, neg_neg])]
  · rw [if_neg hc, if_neg (fun e => hc (by rw [← e, neg_neg]))]

/-- The words of weight 2: on the two other classes, exactly one of `f ± g` is balanced, with
opposite signs. -/
lemma w2 {i i' j k : P} (hi : pl.inc i a) (hi' : pl.inc i' a) (hj : pl.inc j a) (hk : pl.inc k a)
    (dii' : i ≠ i') (djk : j ≠ k) {f g : L → ZMod 3}
    (ptp : ∀ x, ¬ pl.inc x a → (f + g) (pl.jn a x i) + (f + g) (pl.jn a x i') +
      (f + g) (pl.jn a x j) + (f + g) (pl.jn a x k) = 0)
    (ptm : ∀ x, ¬ pl.inc x a → (f - g) (pl.jn a x i) + (f - g) (pl.jn a x i') +
      (f - g) (pl.jn a x j) + (f - g) (pl.jn a x k) = 0)
    (zf : ∀ ℓ, pl.IsCls a j ℓ → f ℓ = 0) (bgj : pl.Bal a j g)
    (bfi : pl.Bal a i f) (bgi : pl.Bal a i g) (bfi' : pl.Bal a i' f) (bgi' : pl.Bal a i' g) :
    (pl.Bal a i (f + g) ∧ pl.Bal a i' (f - g) ∧ ¬ pl.Bal a i (f - g) ∧ ¬ pl.Bal a i' (f + g)) ∨
    (pl.Bal a i (f - g) ∧ pl.Bal a i' (f + g) ∧ ¬ pl.Bal a i (f + g) ∧ ¬ pl.Bal a i' (f - g)) := by
  have F1 : ¬ (pl.Bal a i (f + g) ∧ pl.Bal a i (f - g)) := fun ⟨hp, hm⟩ =>
    not_four_bal (pl.cls a i) f g bfi bgi hp hm
  have F2 : ¬ (pl.Bal a i' (f + g) ∧ pl.Bal a i' (f - g)) := fun ⟨hp, hm⟩ =>
    not_four_bal (pl.cls a i') f g bfi' bgi' hp hm
  have R1 : pl.Bal a i (f + g) ∨ pl.Bal a i' (f + g) :=
    bal_pairing hi hi' hj hk dii' djk ptp
      (bal_congr (fun ℓ hℓ => by simp only [Pi.add_apply, zf ℓ hℓ, zero_add]) bgj)
  have R2 : pl.Bal a i (f - g) ∨ pl.Bal a i' (f - g) :=
    bal_pairing hi hi' hj hk dii' djk ptm
      (bal_neg_add 0 (fun ℓ hℓ => by simp only [Pi.sub_apply, zf ℓ hℓ]; ring) bgj)
  tauto

variable (pl a) in
/-- The four functions are dependent modulo the constant functions. -/
def Dep (t0 t1 t2 t3 : L → ZMod 3) : Prop :=
  ∃ g0 g1 g2 g3 : ZMod 3, ¬ (g0 = 0 ∧ g1 = 0 ∧ g2 = 0 ∧ g3 = 0) ∧
    g0 • t0 + g1 • t1 + g2 • t2 + g3 • t3 ∈ pl.CC a (ZMod 3)

lemma dep_neg0 {t0 t1 t2 t3 : L → ZMod 3} (h : pl.Dep a (-t0) t1 t2 t3) : pl.Dep a t0 t1 t2 t3 := by
  obtain ⟨g0, g1, g2, g3, hne, h⟩ := h
  exact ⟨-g0, g1, g2, g3, by simpa using hne, by convert h using 1; module⟩

lemma dep_neg2 {t0 t1 t2 t3 : L → ZMod 3} (h : pl.Dep a t0 t1 (-t2) t3) : pl.Dep a t0 t1 t2 t3 := by
  obtain ⟨g0, g1, g2, g3, hne, h⟩ := h
  exact ⟨g0, g1, -g2, g3, by simpa using hne, by convert h using 1; module⟩

lemma dep_neg3 {t0 t1 t2 t3 : L → ZMod 3} (h : pl.Dep a t0 t1 t2 (-t3)) : pl.Dep a t0 t1 t2 t3 := by
  obtain ⟨g0, g1, g2, g3, hne, h⟩ := h
  exact ⟨g0, g1, g2, -g3, by simpa using hne, by convert h using 1; module⟩

lemma cs3 {i : P} {f h W : L → ZMod 3} {ε k : ZMod 3} (hε : ε * ε = 1)
    (hf : pl.Bal a i f) (hh : pl.Bal a i h) (hfh : pl.Bal a i (f + h))
    (hW : ∀ ℓ, pl.IsCls a i ℓ → W ℓ = ε * (f ℓ - h ℓ) + k) :
    ∃ G : ZMod 3 → ℕ, LP.S3 G = 4 ∧ ∀ c, pl.cnt a i W c = 3 * G c := by
  obtain ⟨G, h1, h2, -⟩ := cell_struct hε hf hh hfh hW
  exact ⟨G, h1, h2⟩

section four

variable {c0 c1 c2 c3 : P} (h0 : pl.inc c0 a) (h1 : pl.inc c1 a) (h2 : pl.inc c2 a)
  (h3 : pl.inc c3 a) (d01 : c0 ≠ c1) (d02 : c0 ≠ c2) (d03 : c0 ≠ c3) (d12 : c1 ≠ c2)
  (d13 : c1 ≠ c3) (d23 : c2 ≠ c3)

include h0 h1 h2 h3 d01 d02 d03 d12 d13 d23

/-- Prop. 3.3 for a relation of a 4-net all of whose components have multiplicities divisible
by 3: it is a constant relation, or its component on `c0` has multiplicities `(2, 1, 1)`. -/
theorem word211 {w : L → ZMod 3} (hw : w ∈ pl.rel a (ZMod 3) {c0, c1, c2, c3})
    (H0 : ∃ G : ZMod 3 → ℕ, LP.S3 G = 4 ∧ ∀ c, pl.cnt a c0 w c = 3 * G c)
    (H1 : ∃ G : ZMod 3 → ℕ, LP.S3 G = 4 ∧ ∀ c, pl.cnt a c1 w c = 3 * G c)
    (H2 : ∃ G : ZMod 3 → ℕ, LP.S3 G = 4 ∧ ∀ c, pl.cnt a c2 w c = 3 * G c)
    (H3 : ∃ G : ZMod 3 → ℕ, LP.S3 G = 4 ∧ ∀ c, pl.cnt a c3 w c = 3 * G c) :
    w ∈ pl.CC a (ZMod 3) ∨ ∃ u, ∀ c, pl.cnt a c0 w c = if c = u then 6 else 3 := by
  have hK := hK4 h0 h1 h2 h3 d01 d02 d03 d12 d13 d23
  obtain ⟨G0, sG0, cG0⟩ := H0
  obtain ⟨G1, sG1, cG1⟩ := H1
  obtain ⟨G2, sG2, cG2⟩ := H2
  obtain ⟨G3, sG3, cG3⟩ := H3
  have ptW : ∀ x, ¬ pl.inc x a → w (pl.jn a x c0) + w (pl.jn a x c1) +
      w (pl.jn a x c2) + w (pl.jn a x c3) = 0 :=
    fun x hx => rel4_pt h0 h1 h2 h3 d01 d02 d03 d12 d13 d23 hw hx
  have eN0 : pl.cnt a c0 w = fun c => 3 * G0 c := funext cG0
  have eN1 : pl.cnt a c1 w = fun c => 3 * G1 c := funext cG1
  have eN2 : pl.cnt a c2 w = fun c => 3 * G2 c := funext cG2
  have eN3 : pl.cnt a c3 w = fun c => 3 * G3 c := funext cG3
  have hc1 : ∀ s, LP.conv G0 G1 s = LP.conv G2 G3 (-s) := by
    intro s
    have := conv_pairing h0 h1 h2 h3 d01 d23 ptW s
    rw [eN0, eN1, eN2, eN3, LP.conv_three, LP.conv_three] at this
    omega
  have hc2 : ∀ s, LP.conv G0 G2 s = LP.conv G1 G3 (-s) := by
    intro s
    have := conv_pairing h0 h2 h1 h3 d02 d13 (fun x hx => by linear_combination ptW x hx) s
    rw [eN0, eN1, eN2, eN3, LP.conv_three, LP.conv_three] at this
    omega
  have hc3 : ∀ s, LP.conv G0 G3 s = LP.conv G1 G2 (-s) := by
    intro s
    have := conv_pairing h0 h3 h1 h2 d03 d12 (fun x hx => by linear_combination ptW x hx) s
    rw [eN0, eN1, eN2, eN3, LP.conv_three, LP.conv_three] at this
    omega
  have hn' : ∀ e0 e1 e2, 64 ≤ LP.lpv G0 G1 G2 G3 e0 e1 e2 := by
    intro e0 e1 e2
    have := lp_plane h0 h1 h2 h3 d01 d02 d03 d12 d13 d23 ptW e0 e1 e2
    rw [eN0, eN1, eN2, eN3, LP.lpvk_three] at this
    omega
  rcases LP.lp_main G0 G1 G2 G3 sG0 sG1 sG2 sG3 hc1 hc2 hc3 hn' with
    ⟨C0, C1, C2, C3⟩ | ⟨π0, π1, π2, π3, -, I0, -, -, -⟩
  · left
    have cst : ∀ {i : P} {G : ZMod 3 → ℕ}, LP.Conc G →
        (∀ c, pl.cnt a i w c = 3 * G c) → pl.ConstOn a (ZMod 3) w i := by
      rintro i G ⟨z, hz⟩ hc
      refine ⟨z, fun ℓ hℓ => ?_⟩
      by_contra hne
      have h0' := hc (w ℓ)
      rw [hz _ hne, mul_zero] at h0'
      have : 0 < pl.cnt a i w (w ℓ) :=
        Finset.card_pos.2 ⟨ℓ, Finset.mem_filter.2 ⟨mem_cls.2 hℓ, rfl⟩⟩
      omega
    apply mem_CC_of_constOn hK hw
    intro k hk
    simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · exact cst C0 cG0
    · exact cst C1 cG1
    · exact cst C2 cG2
    · exact cst C3 cG3
  · right
    refine ⟨π0, fun c => ?_⟩
    rw [cG0 c, I0 c]
    split_ifs <;> rfl

local macro "cv(" z:term ")" : term =>
  `(fun ℓ hℓ => by simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, ($z ℓ hℓ)] <;> ring)

set_option maxHeartbeats 3200000 in
/-- The independent type does not occur (after a normalisation of the signs): one of the four
words of the line `T` is a constant relation. -/
theorem indep_core {t0 t1 t2 t3 : L → ZMod 3}
    (ht0 : t0 ∈ pl.rel a (ZMod 3) {c1, c2, c3}) (n0 : t0 ∉ pl.CC a (ZMod 3))
    (ht1 : t1 ∈ pl.rel a (ZMod 3) {c0, c2, c3}) (n1 : t1 ∉ pl.CC a (ZMod 3))
    (ht2 : t2 ∈ pl.rel a (ZMod 3) {c0, c1, c3}) (n2 : t2 ∉ pl.CC a (ZMod 3))
    (ht3 : t3 ∈ pl.rel a (ZMod 3) {c0, c1, c2}) (n3 : t3 ∉ pl.CC a (ZMod 3))
    (N1 : ¬ pl.Bal a c0 (t1 - t2)) (N2 : ¬ pl.Bal a c0 (t1 - t3))
    (N3 : ¬ pl.Bal a c2 (t0 + t1)) :
    t1 + t2 + t3 ∈ pl.CC a (ZMod 3) ∨ t0 + t2 - t3 ∈ pl.CC a (ZMod 3) ∨
      t0 - t1 + t3 ∈ pl.CC a (ZMod 3) ∨ t0 + t1 - t2 ∈ pl.CC a (ZMod 3) := by
  have three : (3 : ZMod 3) = 0 := by decide
  have hK := hK4 h0 h1 h2 h3 d01 d02 d03 d12 d13 d23
  have hKs : ∀ K : Finset P, K ⊆ {c0, c1, c2, c3} → ∀ k ∈ K, pl.inc k a :=
    fun K hKK k hk => hK k (hKK hk)
  have z0 : ∀ ℓ, pl.IsCls a c0 ℓ → t0 ℓ = 0 := fun ℓ hℓ =>
    constOn_zero_of_not_mem (hKs _ (by intro x; simp only [mem_insert, mem_singleton]; tauto)) ht0 h0
      (by simp [d01, d02, d03]) hℓ
  have z1 : ∀ ℓ, pl.IsCls a c1 ℓ → t1 ℓ = 0 := fun ℓ hℓ =>
    constOn_zero_of_not_mem (hKs _ (by intro x; simp only [mem_insert, mem_singleton]; tauto)) ht1 h1
      (by simp [d01.symm, d12, d13]) hℓ
  have z2 : ∀ ℓ, pl.IsCls a c2 ℓ → t2 ℓ = 0 := fun ℓ hℓ =>
    constOn_zero_of_not_mem (hKs _ (by intro x; simp only [mem_insert, mem_singleton]; tauto)) ht2 h2
      (by simp [d02.symm, d12.symm, d23]) hℓ
  have z3 : ∀ ℓ, pl.IsCls a c3 ℓ → t3 ℓ = 0 := fun ℓ hℓ =>
    constOn_zero_of_not_mem (hKs _ (by intro x; simp only [mem_insert, mem_singleton]; tauto)) ht3 h3
      (by simp [d03.symm, d13.symm, d23.symm]) hℓ
  obtain ⟨b01, b02, b03⟩ := bal_of_rel3 h1 h2 h3 d12 d13 d23 ht0 n0
  obtain ⟨b10, b12, b13⟩ := bal_of_rel3 h0 h2 h3 d02 d03 d23 ht1 n1
  obtain ⟨b20, b21, b23⟩ := bal_of_rel3 h0 h1 h3 d01 d03 d13 ht2 n2
  obtain ⟨b30, b31, b32⟩ := bal_of_rel3 h0 h1 h2 d01 d02 d12 ht3 n3
  have m0 : t0 ∈ pl.rel a (ZMod 3) {c0, c1, c2, c3} :=
    rel_mono (by intro x; simp only [mem_insert, mem_singleton]; tauto) ht0
  have m1 : t1 ∈ pl.rel a (ZMod 3) {c0, c1, c2, c3} :=
    rel_mono (by intro x; simp only [mem_insert, mem_singleton]; tauto) ht1
  have m2 : t2 ∈ pl.rel a (ZMod 3) {c0, c1, c2, c3} :=
    rel_mono (by intro x; simp only [mem_insert, mem_singleton]; tauto) ht2
  have m3 : t3 ∈ pl.rel a (ZMod 3) {c0, c1, c2, c3} :=
    rel_mono (by intro x; simp only [mem_insert, mem_singleton]; tauto) ht3
  have ptw : ∀ {w : L → ZMod 3}, w ∈ pl.rel a (ZMod 3) {c0, c1, c2, c3} → ∀ x, ¬ pl.inc x a →
      w (pl.jn a x c0) + w (pl.jn a x c1) + w (pl.jn a x c2) + w (pl.jn a x c3) = 0 :=
    fun hw x hx => rel4_pt h0 h1 h2 h3 d01 d02 d03 d12 d13 d23 hw hx
  clear hK hKs ht0 ht1 ht2 ht3 n0 n1 n2 n3
  -- the words of weight 2 in `t1, t2, t3`
  obtain ⟨A1, A2, A3⟩ : pl.Bal a c0 (t1 + t2) ∧ pl.Bal a c3 (t1 - t2) ∧ ¬ pl.Bal a c3 (t1 + t2) := by
    rcases w2 h0 h3 h1 h2 d03 d12 (f := t1) (g := t2)
      (fun x hx => by linear_combination ptw (Submodule.add_mem _ m1 m2) x hx)
      (fun x hx => by linear_combination ptw (Submodule.sub_mem _ m1 m2) x hx)
      z1 b21 b10 b20 b13 b23 with ⟨x1, x2, -, x3⟩ | ⟨x, -⟩
    · exact ⟨x1, x2, x3⟩
    · exact absurd x N1
  obtain ⟨B1, B2, B3⟩ : pl.Bal a c0 (t1 + t3) ∧ pl.Bal a c2 (t1 - t3) ∧ ¬ pl.Bal a c2 (t1 + t3) := by
    rcases w2 h0 h2 h1 h3 d02 d13 (f := t1) (g := t3)
      (fun x hx => by linear_combination ptw (Submodule.add_mem _ m1 m3) x hx)
      (fun x hx => by linear_combination ptw (Submodule.sub_mem _ m1 m3) x hx)
      z1 b31 b10 b30 b12 b32 with ⟨x1, x2, -, x3⟩ | ⟨x, -⟩
    · exact ⟨x1, x2, x3⟩
    · exact absurd x N2
  have C3 : ¬ pl.Bal a c1 (t2 + t3) := by
    intro hb
    have W := Submodule.add_mem _ (Submodule.add_mem _ m1 m2) m3
    have hb' : pl.Bal a c1 (t1 + t2 + t3) := bal_congr cv(z1) hb
    rcases bal_pairing h2 h3 h1 h0 d23 d01.symm
      (fun x hx => by linear_combination ptw W x hx) hb' with h | h
    · exact B3 (bal_congr cv(z2) h)
    · exact A3 (bal_congr cv(z3) h)
  obtain ⟨C1, C2⟩ : pl.Bal a c0 (t2 + t3) ∧ pl.Bal a c1 (t2 - t3) := by
    rcases w2 h0 h1 h2 h3 d01 d23 (f := t2) (g := t3)
      (fun x hx => by linear_combination ptw (Submodule.add_mem _ m2 m3) x hx)
      (fun x hx => by linear_combination ptw (Submodule.sub_mem _ m2 m3) x hx)
      z2 b32 b20 b30 b21 b31 with ⟨x1, x2, -, -⟩ | ⟨-, x, -⟩
    · exact ⟨x1, x2⟩
    · exact absurd x C3
  -- the words of weight 3 on `c0`
  have E1 : pl.Bal a c0 (t1 + t2 - t3) := by
    have W := Submodule.sub_mem _ (Submodule.add_mem _ m1 m2) m3
    have hb : pl.Bal a c2 (t1 + t2 - t3) := bal_congr cv(z2) B2
    rcases bal_pairing h0 h3 h2 h1 d03 d12.symm
      (fun x hx => by linear_combination ptw W x hx) hb with h | h
    · exact h
    · exact absurd (bal_congr cv(z3) h) A3
  have E2 : pl.Bal a c0 (t1 - t2 + t3) := by
    have W := Submodule.add_mem _ (Submodule.sub_mem _ m1 m2) m3
    have hb : pl.Bal a c3 (t1 - t2 + t3) := bal_congr cv(z3) A2
    rcases bal_pairing h0 h2 h3 h1 d02 d13.symm
      (fun x hx => by linear_combination ptw W x hx) hb with h | h
    · exact h
    · exact absurd (bal_congr cv(z2) h) B3
  have E3 : pl.Bal a c0 (-t1 + t2 + t3) := by
    have W := Submodule.add_mem _ (Submodule.add_mem _ (Submodule.neg_mem _ m1) m2) m3
    have hb : pl.Bal a c2 (-t1 + t2 + t3) := bal_neg_add 0 cv(z2) B2
    rcases bal_pairing h0 h1 h2 h3 d01 d23
      (fun x hx => by linear_combination ptw W x hx) hb with h | h
    · exact h
    · exact absurd (bal_congr cv(z1) h) C3
  -- the words of weight 2 containing `t0`
  obtain ⟨F1, F2, F3⟩ : pl.Bal a c2 (t0 - t1) ∧ pl.Bal a c3 (t0 + t1) ∧ ¬ pl.Bal a c3 (t0 - t1) := by
    rcases w2 h2 h3 h0 h1 d23 d01 (f := t0) (g := t1)
      (fun x hx => by linear_combination ptw (Submodule.add_mem _ m0 m1) x hx)
      (fun x hx => by linear_combination ptw (Submodule.sub_mem _ m0 m1) x hx)
      z0 b10 b02 b12 b03 b13 with ⟨x, -⟩ | ⟨x1, x2, -, x3⟩
    · exact absurd x N3
    · exact ⟨x1, x2, x3⟩
  have G3 : ¬ pl.Bal a c1 (t0 - t2) := by
    intro hb
    have W := Submodule.sub_mem _ (Submodule.add_mem _ m0 m1) m2
    have hb' : pl.Bal a c1 (t0 + t1 - t2) := bal_congr cv(z1) hb
    rcases bal_pairing h2 h0 h1 h3 d02.symm d13
      (fun x hx => by linear_combination ptw W x hx) hb' with h | h
    · exact N3 (bal_congr cv(z2) h)
    · exact N1 (bal_congr cv(z0) h)
  obtain ⟨G1, G2, G4⟩ : pl.Bal a c1 (t0 + t2) ∧ pl.Bal a c3 (t0 - t2) ∧ ¬ pl.Bal a c3 (t0 + t2) := by
    rcases w2 h1 h3 h0 h2 d13 d02 (f := t0) (g := t2)
      (fun x hx => by linear_combination ptw (Submodule.add_mem _ m0 m2) x hx)
      (fun x hx => by linear_combination ptw (Submodule.sub_mem _ m0 m2) x hx)
      z0 b20 b01 b21 b03 b23 with ⟨x1, x2, -, x3⟩ | ⟨x, -⟩
    · exact ⟨x1, x2, x3⟩
    · exact absurd x G3
  have H3 : ¬ pl.Bal a c1 (t0 + t3) := by
    intro hb
    have W := Submodule.add_mem _ (Submodule.sub_mem _ m0 m1) m3
    have hb' : pl.Bal a c1 (t0 - t1 + t3) := bal_congr cv(z1) hb
    rcases bal_pairing h3 h0 h1 h2 d03.symm d12
      (fun x hx => by linear_combination ptw W x hx) hb' with h | h
    · exact F3 (bal_congr cv(z3) h)
    · exact N2 (bal_neg_add 0 cv(z0) h)
  obtain ⟨H1, H2⟩ : pl.Bal a c1 (t0 - t3) ∧ pl.Bal a c2 (t0 + t3) := by
    rcases w2 h1 h2 h0 h3 d12 d03 (f := t0) (g := t3)
      (fun x hx => by linear_combination ptw (Submodule.add_mem _ m0 m3) x hx)
      (fun x hx => by linear_combination ptw (Submodule.sub_mem _ m0 m3) x hx)
      z0 b30 b01 b31 b02 b32 with ⟨x, -⟩ | ⟨x1, x2, -, -⟩
    · exact absurd x H3
    · exact ⟨x1, x2⟩
  -- one word of weight 3 on each of `c1, c2, c3`
  have K3 : pl.Bal a c3 (t0 + t1 + t2) := by
    have W := Submodule.add_mem _ (Submodule.add_mem _ m0 m1) m2
    have hb : pl.Bal a c1 (t0 + t1 + t2) := bal_congr cv(z1) G1
    rcases bal_pairing h3 h2 h1 h0 d23.symm d01.symm
      (fun x hx => by linear_combination ptw W x hx) hb with h | h
    · exact h
    · exact absurd (bal_congr cv(z2) h) N3
  have K2 : pl.Bal a c2 (t0 + t1 + t3) := by
    have W := Submodule.add_mem _ (Submodule.add_mem _ m0 m1) m3
    have hb : pl.Bal a c0 (t0 + t1 + t3) := bal_congr cv(z0) B1
    rcases bal_pairing h2 h1 h0 h3 d12.symm d03
      (fun x hx => by linear_combination ptw W x hx) hb with h | h
    · exact h
    · exact absurd (bal_congr cv(z1) h) H3
  have K1 : pl.Bal a c1 (t0 + t2 + t3) := by
    have W := Submodule.add_mem _ (Submodule.add_mem _ m0 m2) m3
    have hb : pl.Bal a c2 (t0 + t2 + t3) := bal_congr cv(z2) H2
    rcases bal_pairing h1 h3 h2 h0 d13 d02.symm
      (fun x hx => by linear_combination ptw W x hx) hb with h | h
    · exact h
    · exact absurd (bal_congr cv(z3) h) G4
  have one : (1 : ZMod 3) * 1 = 1 := by ring
  have mone : (-1 : ZMod 3) * (-1) = 1 := by ring
  have n30 : pl.Bal a c0 (-t3) := bal_neg_add 0 cv(z0) b30
  have n31 : pl.Bal a c1 (-t3) := bal_neg_add 0 cv(z1) b31
  have n32 : pl.Bal a c2 (-t3) := bal_neg_add 0 cv(z2) b32
  have n23 : pl.Bal a c3 (-t2) := bal_neg_add 0 cv(z3) b23
  have n12 : pl.Bal a c2 (-t1) := bal_neg_add 0 cv(z2) b12
  -- the four words of `T`
  rcases word211 h0 h1 h2 h3 d01 d02 d03 d12 d13 d23 (w := t1 + t2 + t3)
    (Submodule.add_mem _ (Submodule.add_mem _ m1 m2) m3)
    (cs3 (ε := 1) (k := 0) one A1 n30 (bal_congr cv(z0) E1) cv(z0))
    (cs3 (ε := 1) (k := 0) one b21 n31 (bal_congr cv(z1) C2) cv(z1))
    (cs3 (ε := 1) (k := 0) one b12 n32 (bal_congr cv(z2) B2) cv(z2))
    (cs3 (ε := 1) (k := 0) one b13 n23 (bal_congr cv(z3) A2) cv(z3)) with hc | S0
  · exact Or.inl hc
  rcases word211 h0 h1 h2 h3 d01 d02 d03 d12 d13 d23 (w := t0 + t2 - t3)
    (Submodule.sub_mem _ (Submodule.add_mem _ m0 m2) m3)
    (cs3 (ε := 1) (k := 0) one b20 b30 C1 cv(z0))
    (cs3 (ε := 1) (k := 0) one G1 b31 K1 cv(z1))
    (cs3 (ε := 1) (k := 0) one b02 b32 H2 cv(z2))
    (cs3 (ε := 1) (k := 0) one b03 n23 (bal_congr cv(z3) G2) cv(z3)) with hc | S1
  · exact Or.inr (Or.inl hc)
  rcases word211 h0 h1 h2 h3 d01 d02 d03 d12 d13 d23 (w := t0 - t1 + t3)
    (Submodule.add_mem _ (Submodule.sub_mem _ m0 m1) m3)
    (cs3 (ε := -1) (k := 0) mone b10 b30 B1 cv(z0))
    (cs3 (ε := 1) (k := 0) one b01 n31 (bal_congr cv(z1) H1) cv(z1))
    (cs3 (ε := 1) (k := 0) one H2 b12 (bal_congr cv(z2) K2) cv(z2))
    (cs3 (ε := 1) (k := 0) one b03 b13 F2 cv(z3)) with hc | S2
  · exact Or.inr (Or.inr (Or.inl hc))
  rcases word211 h0 h1 h2 h3 d01 d02 d03 d12 d13 d23 (w := t0 + t1 - t2)
    (Submodule.sub_mem _ (Submodule.add_mem _ m0 m1) m2)
    (cs3 (ε := 1) (k := 0) one b10 b20 A1 cv(z0))
    (cs3 (ε := 1) (k := 0) one b01 b21 G1 cv(z1))
    (cs3 (ε := 1) (k := 0) one b02 n12 (bal_congr cv(z2) F1) cv(z2))
    (cs3 (ε := 1) (k := 0) one F2 b23 K3 cv(z3)) with hc | S3
  · exact Or.inr (Or.inr (Or.inr hc))
  -- the fibres of `(t1 − t2, t1 − t3)` on `c0`
  exfalso
  have D := div3 (pl.cls a c0) (fun ℓ => t1 ℓ - t2 ℓ) (fun ℓ => t1 ℓ - t3 ℓ) t1 b10
    (bal_neg_add 0 (fun ℓ _ => by
      simp only [Pi.add_apply]; linear_combination (t1 ℓ) * three) A1 :
      pl.Bal a c0 (fun ℓ => t1 ℓ + (t1 ℓ - t2 ℓ)))
    (bal_congr (fun ℓ _ => by ring) b20 : pl.Bal a c0 (fun ℓ => t1 ℓ - (t1 ℓ - t2 ℓ)))
    (bal_neg_add 0 (fun ℓ _ => by
      simp only [Pi.add_apply]; linear_combination (t1 ℓ) * three) B1 :
      pl.Bal a c0 (fun ℓ => t1 ℓ + (t1 ℓ - t3 ℓ)))
    (bal_congr (fun ℓ _ => by ring) b30 : pl.Bal a c0 (fun ℓ => t1 ℓ - (t1 ℓ - t3 ℓ)))
    (bal_neg_add 0 (fun ℓ _ => by
      simp only [Pi.add_apply]; linear_combination (t1 ℓ) * three) C1 :
      pl.Bal a c0 (fun ℓ => t1 ℓ + (t1 ℓ - t2 ℓ) + (t1 ℓ - t3 ℓ)))
    (bal_congr (fun ℓ _ => by
      simp only [Pi.add_apply, Pi.sub_apply]; ring) E2 :
      pl.Bal a c0 (fun ℓ => t1 ℓ + (t1 ℓ - t2 ℓ) - (t1 ℓ - t3 ℓ)))
    (bal_congr (fun ℓ _ => by
      simp only [Pi.add_apply, Pi.sub_apply]; ring) E1 :
      pl.Bal a c0 (fun ℓ => t1 ℓ - (t1 ℓ - t2 ℓ) + (t1 ℓ - t3 ℓ)))
    (bal_congr (fun ℓ _ => by
      simp only [Pi.add_apply, Pi.neg_apply]; ring) E3 :
      pl.Bal a c0 (fun ℓ => t1 ℓ - (t1 ℓ - t2 ℓ) - (t1 ℓ - t3 ℓ)))
  refine four_proj_false (pl.cls a c0) (fun ℓ => t1 ℓ - t2 ℓ) (fun ℓ => t1 ℓ - t3 ℓ) _ D ?_ ?_ ?_ ?_
  · exact shape_congr (g := fun ℓ => t1 ℓ - t2 ℓ) (fun ℓ hℓ => by
      simp only [Pi.add_apply, Pi.sub_apply, z0 ℓ hℓ]; ring) S3
  · exact shape_neg (g := fun ℓ => t1 ℓ - t3 ℓ) (fun ℓ hℓ => by
      simp only [Pi.add_apply, Pi.sub_apply, z0 ℓ hℓ]; ring) S2
  · exact shape_neg (g := fun ℓ => (t1 ℓ - t2 ℓ) + (t1 ℓ - t3 ℓ)) (fun ℓ _ => by
      simp only [Pi.add_apply]; linear_combination (t1 ℓ) * three) S0
  · exact shape_neg (g := fun ℓ => (t1 ℓ - t2 ℓ) - (t1 ℓ - t3 ℓ)) (fun ℓ hℓ => by
      simp only [Pi.add_apply, Pi.sub_apply, z0 ℓ hℓ]; ring) S1

lemma dep_core {t0 t1 t2 t3 : L → ZMod 3}
    (ht0 : t0 ∈ pl.rel a (ZMod 3) {c1, c2, c3}) (n0 : t0 ∉ pl.CC a (ZMod 3))
    (ht1 : t1 ∈ pl.rel a (ZMod 3) {c0, c2, c3}) (n1 : t1 ∉ pl.CC a (ZMod 3))
    (ht2 : t2 ∈ pl.rel a (ZMod 3) {c0, c1, c3}) (n2 : t2 ∉ pl.CC a (ZMod 3))
    (ht3 : t3 ∈ pl.rel a (ZMod 3) {c0, c1, c2}) (n3 : t3 ∉ pl.CC a (ZMod 3))
    (N1 : ¬ pl.Bal a c0 (t1 - t2)) (N2 : ¬ pl.Bal a c0 (t1 - t3))
    (N3 : ¬ pl.Bal a c2 (t0 + t1)) : pl.Dep a t0 t1 t2 t3 := by
  rcases indep_core h0 h1 h2 h3 d01 d02 d03 d12 d13 d23 ht0 n0 ht1 n1 ht2 n2 ht3 n3 N1 N2 N3
    with h | h | h | h
  · exact ⟨0, 1, 1, 1, by decide, by convert h using 1; module⟩
  · exact ⟨1, 0, 1, -1, by decide, by convert h using 1; module⟩
  · exact ⟨1, -1, 0, 1, by decide, by convert h using 1; module⟩
  · exact ⟨1, 1, -1, 0, by decide, by convert h using 1; module⟩

lemma dep_A {t0 t1 t2 t3 : L → ZMod 3}
    (ht0 : t0 ∈ pl.rel a (ZMod 3) {c1, c2, c3}) (n0 : t0 ∉ pl.CC a (ZMod 3))
    (ht1 : t1 ∈ pl.rel a (ZMod 3) {c0, c2, c3}) (n1 : t1 ∉ pl.CC a (ZMod 3))
    (ht2 : t2 ∈ pl.rel a (ZMod 3) {c0, c1, c3}) (n2 : t2 ∉ pl.CC a (ZMod 3))
    (ht3 : t3 ∈ pl.rel a (ZMod 3) {c0, c1, c2}) (n3 : t3 ∉ pl.CC a (ZMod 3))
    (N1 : ¬ pl.Bal a c0 (t1 - t2)) (N2 : ¬ pl.Bal a c0 (t1 - t3)) : pl.Dep a t0 t1 t2 t3 := by
  by_cases N3 : pl.Bal a c2 (t0 + t1)
  · obtain ⟨-, b02, -⟩ := bal_of_rel3 h1 h2 h3 d12 d13 d23 ht0 n0
    obtain ⟨-, b12, -⟩ := bal_of_rel3 h0 h2 h3 d02 d03 d23 ht1 n1
    have N3' : ¬ pl.Bal a c2 (-t0 + t1) := fun hb =>
      not_four_bal (pl.cls a c2) t0 t1 b02 b12 N3 (bal_neg_add 0 (fun ℓ _ => by
        simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]; ring) hb)
    exact dep_neg0 (dep_core h0 h1 h2 h3 d01 d02 d03 d12 d13 d23 (Submodule.neg_mem _ ht0)
      (fun h => n0 ((Submodule.neg_mem_iff _).1 h)) ht1 n1 ht2 n2 ht3 n3 N1 N2 N3')
  · exact dep_core h0 h1 h2 h3 d01 d02 d03 d12 d13 d23 ht0 n0 ht1 n1 ht2 n2 ht3 n3 N1 N2 N3

lemma dep_B {t0 t1 t2 t3 : L → ZMod 3}
    (ht0 : t0 ∈ pl.rel a (ZMod 3) {c1, c2, c3}) (n0 : t0 ∉ pl.CC a (ZMod 3))
    (ht1 : t1 ∈ pl.rel a (ZMod 3) {c0, c2, c3}) (n1 : t1 ∉ pl.CC a (ZMod 3))
    (ht2 : t2 ∈ pl.rel a (ZMod 3) {c0, c1, c3}) (n2 : t2 ∉ pl.CC a (ZMod 3))
    (ht3 : t3 ∈ pl.rel a (ZMod 3) {c0, c1, c2}) (n3 : t3 ∉ pl.CC a (ZMod 3))
    (N1 : ¬ pl.Bal a c0 (t1 - t2)) : pl.Dep a t0 t1 t2 t3 := by
  by_cases N2 : pl.Bal a c0 (t1 - t3)
  · obtain ⟨b10, -, -⟩ := bal_of_rel3 h0 h2 h3 d02 d03 d23 ht1 n1
    obtain ⟨b30, -, -⟩ := bal_of_rel3 h0 h1 h2 d01 d02 d12 ht3 n3
    have N2' : ¬ pl.Bal a c0 (t1 - -t3) := fun hb =>
      not_four_bal (pl.cls a c0) t1 t3 b10 b30 (bal_congr (fun ℓ _ => by
        simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]; ring) hb) N2
    exact dep_neg3 (dep_A h0 h1 h2 h3 d01 d02 d03 d12 d13 d23 ht0 n0 ht1 n1 ht2 n2
      (Submodule.neg_mem _ ht3) (fun h => n3 ((Submodule.neg_mem_iff _).1 h)) N1 N2')
  · exact dep_A h0 h1 h2 h3 d01 d02 d03 d12 d13 d23 ht0 n0 ht1 n1 ht2 n2 ht3 n3 N1 N2

/-- **The independent type does not occur** (`n = 12`, `p = 3`): the non-constant relations of the
four 3-subnets of a 4-net are dependent modulo constants. -/
theorem exists_dep {t0 t1 t2 t3 : L → ZMod 3}
    (ht0 : t0 ∈ pl.rel a (ZMod 3) {c1, c2, c3}) (n0 : t0 ∉ pl.CC a (ZMod 3))
    (ht1 : t1 ∈ pl.rel a (ZMod 3) {c0, c2, c3}) (n1 : t1 ∉ pl.CC a (ZMod 3))
    (ht2 : t2 ∈ pl.rel a (ZMod 3) {c0, c1, c3}) (n2 : t2 ∉ pl.CC a (ZMod 3))
    (ht3 : t3 ∈ pl.rel a (ZMod 3) {c0, c1, c2}) (n3 : t3 ∉ pl.CC a (ZMod 3)) :
    pl.Dep a t0 t1 t2 t3 := by
  by_cases N1 : pl.Bal a c0 (t1 - t2)
  · obtain ⟨b10, -, -⟩ := bal_of_rel3 h0 h2 h3 d02 d03 d23 ht1 n1
    obtain ⟨b20, -, -⟩ := bal_of_rel3 h0 h1 h3 d01 d03 d13 ht2 n2
    have N1' : ¬ pl.Bal a c0 (t1 - -t2) := fun hb =>
      not_four_bal (pl.cls a c0) t1 t2 b10 b20 (bal_congr (fun ℓ _ => by
        simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]; ring) hb) N1
    exact dep_neg2 (dep_B h0 h1 h2 h3 d01 d02 d03 d12 d13 d23 ht0 n0 ht1 n1
      (Submodule.neg_mem _ ht2) (fun h => n2 ((Submodule.neg_mem_iff _).1 h)) ht3 n3 N1')
  · exact dep_B h0 h1 h2 h3 d01 d02 d03 d12 d13 d23 ht0 n0 ht1 n1 ht2 n2 ht3 n3 N1

end four

/-- **Theorem U for order 12**, given Proposition 3.6. -/
theorem theoremU_12_of (h36 : Prop36) : pl.TheoremUHyp a (ZMod 3) := by
  intro κ hκ ha t ht
  have d01 : κ 0 ≠ κ 1 := hκ.ne (by decide)
  have d02 : κ 0 ≠ κ 2 := hκ.ne (by decide)
  have d03 : κ 0 ≠ κ 3 := hκ.ne (by decide)
  have d12 : κ 1 ≠ κ 2 := hκ.ne (by decide)
  have d13 : κ 1 ≠ κ 3 := hκ.ne (by decide)
  have d23 : κ 2 ≠ κ 3 := hκ.ne (by decide)
  have r0 : t 0 ∈ pl.rel a (ZMod 3) {κ 1, κ 2, κ 3} := (ht 0).1
  have r1 : t 1 ∈ pl.rel a (ZMod 3) {κ 0, κ 2, κ 3} := (ht 1).1
  have r2 : t 2 ∈ pl.rel a (ZMod 3) {κ 0, κ 1, κ 3} := (ht 2).1
  have r3 : t 3 ∈ pl.rel a (ZMod 3) {κ 0, κ 1, κ 2} := (ht 3).1
  obtain ⟨g0, g1, g2, g3, hne, h⟩ := exists_dep (ha 0) (ha 1) (ha 2) (ha 3) d01 d02 d03 d12 d13 d23
    r0 (ht 0).2 r1 (ht 1).2 r2 (ht 2).2 r3 (ht 3).2
  have hex : ∃ i, (![g0, g1, g2, g3] : Fin 4 → ZMod 3) i ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hne ⟨hc 0, hc 1, hc 2, hc 3⟩
  obtain ⟨i0, hi0⟩ := hex
  exact coh_of_dep h36 hκ ha ht ![g0, g1, g2, g3] i0 hi0 (by rw [Fin.sum_univ_four]; exact h)

/-- **Theorem U for order 12** (`p = 3`): in `Π ∖ a`, a 4-net whose four 3-subnets are special
over `F_3` is of coherent type. -/
theorem theoremU_12 : pl.TheoremUHyp a (ZMod 3) := theoremU_12_of prop36

/-- **Theorem C for order 12**: a projective plane of order 12 does not satisfy the case
`|K| = 11` of Moorhouse's Hypothesis M(12, 3) for the nets of `Π ∖ a`. No further hypothesis. -/
theorem theoremC_12_final (hM : pl.HypMn1 a (ZMod 3)) : False :=
  theoremC_12 hM theoremU_12

end ProjectivePlane

end MC
