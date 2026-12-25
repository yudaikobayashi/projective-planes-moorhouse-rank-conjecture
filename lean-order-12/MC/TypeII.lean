import MC.Struct

/-!
# Types I and II for order 12, `p = 3` (Prop. 3.2, Prop. 3.3, §3.4)

Four classes `c0, …, c3` of `Π ∖ a`; `s0, s1, s2, u` are non-constant relations of the 3-subnets
without `c0, c1, c2, c3`.

* `typeI_false`: `s0 + s1 + s2 + u` is never a constant relation (type I does not occur for
  `p = 3`).
* `typeII`: if `s0 + s1 + s2` is a constant relation (type II with special class `c3`), then, given
  `Prop36`, `u + s1 − s2` or `−u + s1 − s2` is a constant relation (so the type is coherent).
-/

open Finset
open scoped Classical

namespace MC

lemma six_rules {p0 p1 p2 m0 m1 m2 : Prop} (F0 : ¬ (p0 ∧ m0)) (F1 : ¬ (p1 ∧ m1))
    (F2 : ¬ (p2 ∧ m2)) (R1 : p0 ∨ m1) (R2 : m0 ∨ p1) (R3 : p1 ∨ m2) (R4 : m1 ∨ p2) (R5 : p2 ∨ m0)
    (R6 : m2 ∨ p0) : (p0 ∧ p1 ∧ p2) ∨ (m0 ∧ m1 ∧ m2) := by
  tauto

namespace ProjectivePlane

variable {P L : Type*} [Fintype P] [Fintype L] {pl : ProjectivePlane P L 12} {a : L}

/-- If `f`, `h`, `f + h` are balanced on the class `i` and `W = ε (f − h) + k` there (`ε = ±1`),
the number of lines with `f = s`, `W = c` does not depend on `s`. -/
lemma cell_indep {i : P} {f h W : L → ZMod 3} {ε k : ZMod 3} (hε : ε * ε = 1)
    (hf : pl.Bal a i f) (hh : pl.Bal a i h) (hfh : pl.Bal a i (f + h))
    (hW : ∀ ℓ, pl.IsCls a i ℓ → W ℓ = ε * (f ℓ - h ℓ) + k) (s c : ZMod 3) :
    ((pl.cls a i).filter (fun ℓ => f ℓ = s ∧ W ℓ = c)).card =
      ((pl.cls a i).filter (fun ℓ => f ℓ = 0 ∧ W ℓ = c)).card := by
  have key : ∀ s, (pl.cls a i).filter (fun ℓ => f ℓ = s ∧ W ℓ = c) =
      (pl.cls a i).filter (fun ℓ => f ℓ = s ∧ h ℓ = s - ε * (c - k)) := by
    intro s
    apply Finset.filter_congr
    intro ℓ hℓ
    rw [hW ℓ (mem_cls.1 hℓ)]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by linear_combination (-ε) * h2 + h1 + (f ℓ - h ℓ) * hε⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by linear_combination ε * h1 - ε * h2 + (c - k) * hε⟩
  rw [key s, key 0]
  exact nine_cell (pl.cls a i) f h hf hh hfh s (ε * (c - k))

/-- The structure (*) on one class: the multiplicities `G` of `W`. -/
lemma cell_struct {i : P} {f h W : L → ZMod 3} {ε k : ZMod 3} (hε : ε * ε = 1)
    (hf : pl.Bal a i f) (hh : pl.Bal a i h) (hfh : pl.Bal a i (f + h))
    (hW : ∀ ℓ, pl.IsCls a i ℓ → W ℓ = ε * (f ℓ - h ℓ) + k) :
    ∃ G : ZMod 3 → ℕ, LP.S3 G = 4 ∧ (∀ c, pl.cnt a i W c = 3 * G c) ∧
      ∀ s c, ((pl.cls a i).filter (fun ℓ => f ℓ = s ∧ W ℓ = c)).card = G c := by
  refine ⟨fun c => ((pl.cls a i).filter (fun ℓ => f ℓ = 0 ∧ W ℓ = c)).card, ?_, ?_,
    fun s c => cell_indep hε hf hh hfh hW s c⟩
  · have := card_fiber_z3 ((pl.cls a i).filter (fun ℓ => f ℓ = 0)) W
    simp only [Finset.filter_filter] at this
    have h0 : ((pl.cls a i).filter (fun ℓ => f ℓ = 0)).card = 4 := hf 0
    rw [h0] at this
    exact this.symm
  · intro c
    have := card_fiber_z3 ((pl.cls a i).filter (fun ℓ => W ℓ = c)) f
    simp only [Finset.filter_filter] at this
    have e : ∀ s, ((pl.cls a i).filter (fun ℓ => W ℓ = c ∧ f ℓ = s)).card =
        ((pl.cls a i).filter (fun ℓ => f ℓ = 0 ∧ W ℓ = c)).card := by
      intro s
      rw [← cell_indep hε hf hh hfh hW s c]
      congr 1
      apply Finset.filter_congr
      intro ℓ _
      exact and_comm
    rw [e 0, e 1, e 2] at this
    show ((pl.cls a i).filter (fun ℓ => W ℓ = c)).card =
      3 * ((pl.cls a i).filter (fun ℓ => f ℓ = 0 ∧ W ℓ = c)).card
    omega

section four

variable {c0 c1 c2 c3 : P} (h0 : pl.inc c0 a) (h1 : pl.inc c1 a) (h2 : pl.inc c2 a)
  (h3 : pl.inc c3 a) (d01 : c0 ≠ c1) (d02 : c0 ≠ c2) (d03 : c0 ≠ c3) (d12 : c1 ≠ c2)
  (d13 : c1 ≠ c3) (d23 : c2 ≠ c3)

include h0 h1 h2 h3 d01 d02 d03 d12 d13 d23

lemma hK4 : ∀ k ∈ ({c0, c1, c2, c3} : Finset P), pl.inc k a := by
  intro k hk; simp only [mem_insert, mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl <;> assumption

/-- Type II with special class `c3`, in the case where `u + s1`, `u + s2`, `u + s0` are balanced
on `c0, c1, c2`. -/
theorem typeII_core (h36 : Prop36) {s0 s1 s2 u : L → ZMod 3}
    (hs0 : s0 ∈ pl.rel a (ZMod 3) {c1, c2, c3}) (n0 : s0 ∉ pl.CC a (ZMod 3))
    (hs1 : s1 ∈ pl.rel a (ZMod 3) {c0, c2, c3}) (n1 : s1 ∉ pl.CC a (ZMod 3))
    (hs2 : s2 ∈ pl.rel a (ZMod 3) {c0, c1, c3}) (n2 : s2 ∉ pl.CC a (ZMod 3))
    (hu : u ∈ pl.rel a (ZMod 3) {c0, c1, c2}) (nu : u ∉ pl.CC a (ZMod 3))
    (hS : s0 + s1 + s2 ∈ pl.CC a (ZMod 3))
    (p0 : pl.Bal a c0 (u + s1)) (p1 : pl.Bal a c1 (u + s2)) (p2 : pl.Bal a c2 (u + s0)) :
    u + s1 - s2 ∈ pl.CC a (ZMod 3) := by
  have hn : 1 ≤ 12 := by norm_num
  have three : (3 : ZMod 3) = 0 := by decide
  have hK := hK4 h0 h1 h2 h3 d01 d02 d03 d12 d13 d23
  have hKs : ∀ K : Finset P, K ⊆ {c0, c1, c2, c3} → ∀ k ∈ K, pl.inc k a :=
    fun K hKK k hk => hK k (hKK hk)
  have z0 : ∀ ℓ, pl.IsCls a c0 ℓ → s0 ℓ = 0 := fun ℓ hℓ =>
    constOn_zero_of_not_mem (hKs _ (by intro x; simp only [mem_insert, mem_singleton]; tauto)) hs0 h0
      (by simp [d01, d02, d03]) hℓ
  have z1 : ∀ ℓ, pl.IsCls a c1 ℓ → s1 ℓ = 0 := fun ℓ hℓ =>
    constOn_zero_of_not_mem (hKs _ (by intro x; simp only [mem_insert, mem_singleton]; tauto)) hs1 h1
      (by simp [d01.symm, d12, d13]) hℓ
  have z2 : ∀ ℓ, pl.IsCls a c2 ℓ → s2 ℓ = 0 := fun ℓ hℓ =>
    constOn_zero_of_not_mem (hKs _ (by intro x; simp only [mem_insert, mem_singleton]; tauto)) hs2 h2
      (by simp [d02.symm, d12.symm, d23]) hℓ
  have z3 : ∀ ℓ, pl.IsCls a c3 ℓ → u ℓ = 0 := fun ℓ hℓ =>
    constOn_zero_of_not_mem (hKs _ (by intro x; simp only [mem_insert, mem_singleton]; tauto)) hu h3
      (by simp [d03.symm, d13.symm, d23.symm]) hℓ
  obtain ⟨k0, hk0⟩ := constOn_of_CC hS hn h0
  obtain ⟨k2, hk2⟩ := constOn_of_CC hS hn h2
  obtain ⟨k3, hk3⟩ := constOn_of_CC hS hn h3
  simp only [Pi.add_apply] at hk0 hk2 hk3
  obtain ⟨bu0, bu1, bu2⟩ := bal_of_rel3 h0 h1 h2 d01 d02 d12 hu nu
  obtain ⟨b01, b02, b03⟩ := bal_of_rel3 h1 h2 h3 d12 d13 d23 hs0 n0
  obtain ⟨b10, b12, b13⟩ := bal_of_rel3 h0 h2 h3 d02 d03 d23 hs1 n1
  obtain ⟨b20, b21, b23⟩ := bal_of_rel3 h0 h1 h3 d01 d03 d13 hs2 n2
  have W0 : ∀ ℓ, pl.IsCls a c0 ℓ → (u + s1 - s2) ℓ = 1 * (u ℓ - s1 ℓ) + (-k0) := by
    intro ℓ hℓ
    have e := hk0 ℓ hℓ
    rw [z0 ℓ hℓ] at e
    simp only [Pi.add_apply, Pi.sub_apply]
    linear_combination (s1 ℓ) * three - e
  have W1 : ∀ ℓ, pl.IsCls a c1 ℓ → (u + s1 - s2) ℓ = 1 * (u ℓ - s2 ℓ) + 0 := by
    intro ℓ hℓ
    simp only [Pi.add_apply, Pi.sub_apply, z1 ℓ hℓ]
    ring
  have W2 : ∀ ℓ, pl.IsCls a c2 ℓ → (u + s1 - s2) ℓ = 1 * (u ℓ - s0 ℓ) + k2 := by
    intro ℓ hℓ
    have e := hk2 ℓ hℓ
    rw [z2 ℓ hℓ] at e
    simp only [Pi.add_apply, Pi.sub_apply, z2 ℓ hℓ]
    linear_combination e
  have W3 : ∀ ℓ, pl.IsCls a c3 ℓ → (u + s1 - s2) ℓ = (-1) * (s2 ℓ - s1 ℓ) + 0 := by
    intro ℓ hℓ
    simp only [Pi.add_apply, Pi.sub_apply, z3 ℓ hℓ]
    ring
  have b3 : pl.Bal a c3 (s2 + s1) := bal_neg_add k3 (fun ℓ hℓ => by
    have e := hk3 ℓ hℓ
    simp only [Pi.add_apply]
    linear_combination e) b03
  have one : (1 : ZMod 3) * 1 = 1 := by ring
  have mone : (-1 : ZMod 3) * (-1) = 1 := by ring
  obtain ⟨G0, sG0, cG0, lG0⟩ := cell_struct one bu0 b10 p0 W0
  obtain ⟨G1, sG1, cG1, lG1⟩ := cell_struct one bu1 b21 p1 W1
  obtain ⟨G2, sG2, cG2, lG2⟩ := cell_struct one bu2 b02 p2 W2
  obtain ⟨G3, sG3, cG3, lG3⟩ := cell_struct mone b23 b13 b3 W3
  have hWrel : u + s1 - s2 ∈ pl.rel a (ZMod 3) {c0, c1, c2, c3} :=
    Submodule.sub_mem _ (Submodule.add_mem _
      (rel_mono (by intro x; simp only [mem_insert, mem_singleton]; tauto) hu)
      (rel_mono (by intro x; simp only [mem_insert, mem_singleton]; tauto) hs1))
      (rel_mono (by intro x; simp only [mem_insert, mem_singleton]; tauto) hs2)
  have ptW : ∀ x, ¬ pl.inc x a → (u + s1 - s2) (pl.jn a x c0) + (u + s1 - s2) (pl.jn a x c1) +
      (u + s1 - s2) (pl.jn a x c2) + (u + s1 - s2) (pl.jn a x c3) = 0 :=
    fun x hx => rel4_pt h0 h1 h2 h3 d01 d02 d03 d12 d13 d23 hWrel hx
  have eN0 : pl.cnt a c0 (u + s1 - s2) = fun c => 3 * G0 c := funext cG0
  have eN1 : pl.cnt a c1 (u + s1 - s2) = fun c => 3 * G1 c := funext cG1
  have eN2 : pl.cnt a c2 (u + s1 - s2) = fun c => 3 * G2 c := funext cG2
  have eN3 : pl.cnt a c3 (u + s1 - s2) = fun c => 3 * G3 c := funext cG3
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
    ⟨C0, C1, C2, C3⟩ | ⟨π0, π1, π2, π3, hπ, I0, I1, I2, I3⟩
  · have cst : ∀ {i : P} {G : ZMod 3 → ℕ}, LP.Conc G →
        (∀ c, pl.cnt a i (u + s1 - s2) c = 3 * G c) →
        pl.ConstOn a (ZMod 3) (u + s1 - s2) i := by
      rintro i G ⟨z, hz⟩ hc
      refine ⟨z, fun ℓ hℓ => ?_⟩
      by_contra hne
      have h0' := hc ((u + s1 - s2) ℓ)
      rw [hz _ hne, mul_zero] at h0'
      have : 0 < pl.cnt a i (u + s1 - s2) ((u + s1 - s2) ℓ) :=
        Finset.card_pos.2 ⟨ℓ, Finset.mem_filter.2 ⟨mem_cls.2 hℓ, rfl⟩⟩
      omega
    apply mem_CC_of_constOn hK hWrel
    intro k hk
    simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · exact cst C0 cG0
    · exact cst C1 cG1
    · exact cst C2 cG2
    · exact cst C3 cG3
  · exfalso
    apply struct_false h36 h0 h1 h2 h3 d01 d02 d03 d12 d13 d23 u u u
      (fun ℓ => s2 ℓ - (-π0 + π1 + k0))
      (fun ℓ => (u + s1 - s2) ℓ - π0) (fun ℓ => (u + s1 - s2) ℓ - π1)
      (fun ℓ => (u + s1 - s2) ℓ - π2) (fun ℓ => (u + s1 - s2) ℓ - π3)
    · intro s c
      have : (pl.cls a c0).filter (fun ℓ => u ℓ = s ∧ (u + s1 - s2) ℓ - π0 = c) =
          (pl.cls a c0).filter (fun ℓ => u ℓ = s ∧ (u + s1 - s2) ℓ = c + π0) := by
        apply Finset.filter_congr; intro ℓ _; rw [sub_eq_iff_eq_add]
      rw [this, lG0 s (c + π0), I0 (c + π0)]
      simp
    · intro s c
      have : (pl.cls a c1).filter (fun ℓ => u ℓ = s ∧ (u + s1 - s2) ℓ - π1 = c) =
          (pl.cls a c1).filter (fun ℓ => u ℓ = s ∧ (u + s1 - s2) ℓ = c + π1) := by
        apply Finset.filter_congr; intro ℓ _; rw [sub_eq_iff_eq_add]
      rw [this, lG1 s (c + π1), I1 (c + π1)]
      simp
    · intro s c
      have : (pl.cls a c2).filter (fun ℓ => u ℓ = s ∧ (u + s1 - s2) ℓ - π2 = c) =
          (pl.cls a c2).filter (fun ℓ => u ℓ = s ∧ (u + s1 - s2) ℓ = c + π2) := by
        apply Finset.filter_congr; intro ℓ _; rw [sub_eq_iff_eq_add]
      rw [this, lG2 s (c + π2), I2 (c + π2)]
      simp
    · intro s c
      have : (pl.cls a c3).filter
            (fun ℓ => s2 ℓ - (-π0 + π1 + k0) = s ∧ (u + s1 - s2) ℓ - π3 = c) =
          (pl.cls a c3).filter
            (fun ℓ => s2 ℓ = s + (-π0 + π1 + k0) ∧ (u + s1 - s2) ℓ = c + π3) := by
        apply Finset.filter_congr; intro ℓ _; rw [sub_eq_iff_eq_add, sub_eq_iff_eq_add]
      rw [this, lG3 _ (c + π3), I3 (c + π3)]
      simp
    · intro x hx
      exact rel3_pt h0 h1 h2 d01 d02 d12 hu hx
    · intro x hx
      have R := rel3_pt h0 h1 h3 d01 d03 d13 hs2 hx
      have A := hk0 _ (isCls_jn hx h0)
      rw [z0 _ (isCls_jn hx h0)] at A
      have B := W0 _ (isCls_jn hx h0)
      have C := W1 _ (isCls_jn hx h1)
      show s2 (pl.jn a x c3) - (-π0 + π1 + k0) = u (pl.jn a x c0) - u (pl.jn a x c1) -
        ((u + s1 - s2) (pl.jn a x c0) - π0) + ((u + s1 - s2) (pl.jn a x c1) - π1)
      linear_combination R - A + B - C - k0 * three
    · intro x hx
      show (u + s1 - s2) (pl.jn a x c0) - π0 + ((u + s1 - s2) (pl.jn a x c1) - π1) +
        ((u + s1 - s2) (pl.jn a x c2) - π2) + ((u + s1 - s2) (pl.jn a x c3) - π3) = 0
      linear_combination ptW x hx - hπ

/-- **Type II** with special class `c3` (Prop. 3.2 for `p = 3`, then Prop. 3.3, §3.4 and
Prop. 3.6): the 4-net is of coherent type. -/
theorem typeII (h36 : Prop36) {s0 s1 s2 u : L → ZMod 3}
    (hs0 : s0 ∈ pl.rel a (ZMod 3) {c1, c2, c3}) (n0 : s0 ∉ pl.CC a (ZMod 3))
    (hs1 : s1 ∈ pl.rel a (ZMod 3) {c0, c2, c3}) (n1 : s1 ∉ pl.CC a (ZMod 3))
    (hs2 : s2 ∈ pl.rel a (ZMod 3) {c0, c1, c3}) (n2 : s2 ∉ pl.CC a (ZMod 3))
    (hu : u ∈ pl.rel a (ZMod 3) {c0, c1, c2}) (nu : u ∉ pl.CC a (ZMod 3))
    (hS : s0 + s1 + s2 ∈ pl.CC a (ZMod 3)) :
    u + s1 - s2 ∈ pl.CC a (ZMod 3) ∨ -u + s1 - s2 ∈ pl.CC a (ZMod 3) := by
  have hn : 1 ≤ 12 := by norm_num
  have hK := hK4 h0 h1 h2 h3 d01 d02 d03 d12 d13 d23
  have hKs : ∀ K : Finset P, K ⊆ {c0, c1, c2, c3} → ∀ k ∈ K, pl.inc k a :=
    fun K hKK k hk => hK k (hKK hk)
  have z0 : ∀ ℓ, pl.IsCls a c0 ℓ → s0 ℓ = 0 := fun ℓ hℓ =>
    constOn_zero_of_not_mem (hKs _ (by intro x; simp only [mem_insert, mem_singleton]; tauto)) hs0 h0
      (by simp [d01, d02, d03]) hℓ
  have z1 : ∀ ℓ, pl.IsCls a c1 ℓ → s1 ℓ = 0 := fun ℓ hℓ =>
    constOn_zero_of_not_mem (hKs _ (by intro x; simp only [mem_insert, mem_singleton]; tauto)) hs1 h1
      (by simp [d01.symm, d12, d13]) hℓ
  have z2 : ∀ ℓ, pl.IsCls a c2 ℓ → s2 ℓ = 0 := fun ℓ hℓ =>
    constOn_zero_of_not_mem (hKs _ (by intro x; simp only [mem_insert, mem_singleton]; tauto)) hs2 h2
      (by simp [d02.symm, d12.symm, d23]) hℓ
  obtain ⟨k0, hk0⟩ := constOn_of_CC hS hn h0
  obtain ⟨k1, hk1⟩ := constOn_of_CC hS hn h1
  obtain ⟨k2, hk2⟩ := constOn_of_CC hS hn h2
  simp only [Pi.add_apply] at hk0 hk1 hk2
  obtain ⟨bu0, bu1, bu2⟩ := bal_of_rel3 h0 h1 h2 d01 d02 d12 hu nu
  obtain ⟨b01, b02, b03⟩ := bal_of_rel3 h1 h2 h3 d12 d13 d23 hs0 n0
  obtain ⟨b10, b12, b13⟩ := bal_of_rel3 h0 h2 h3 d02 d03 d23 hs1 n1
  obtain ⟨b20, b21, b23⟩ := bal_of_rel3 h0 h1 h3 d01 d03 d13 hs2 n2
  have hu4 : u ∈ pl.rel a (ZMod 3) {c0, c1, c2, c3} :=
    rel_mono (by intro x; simp only [mem_insert, mem_singleton]; tauto) hu
  have hs04 : s0 ∈ pl.rel a (ZMod 3) {c0, c1, c2, c3} :=
    rel_mono (by intro x; simp only [mem_insert, mem_singleton]; tauto) hs0
  have hs14 : s1 ∈ pl.rel a (ZMod 3) {c0, c1, c2, c3} :=
    rel_mono (by intro x; simp only [mem_insert, mem_singleton]; tauto) hs1
  have hs24 : s2 ∈ pl.rel a (ZMod 3) {c0, c1, c2, c3} :=
    rel_mono (by intro x; simp only [mem_insert, mem_singleton]; tauto) hs2
  have pt4 : ∀ w ∈ pl.rel a (ZMod 3) {c0, c1, c2, c3}, ∀ x, ¬ pl.inc x a →
      w (pl.jn a x c0) + w (pl.jn a x c1) + w (pl.jn a x c2) + w (pl.jn a x c3) = 0 :=
    fun w hw x hx => rel4_pt h0 h1 h2 h3 d01 d02 d03 d12 d13 d23 hw hx
  -- (F3)
  have F0 : ¬ (pl.Bal a c0 (u + s1) ∧ pl.Bal a c0 (u - s1)) := fun ⟨hp, hm⟩ =>
    not_four_bal (pl.cls a c0) u s1 bu0 b10 hp hm
  have F1 : ¬ (pl.Bal a c1 (u + s2) ∧ pl.Bal a c1 (u - s2)) := fun ⟨hp, hm⟩ =>
    not_four_bal (pl.cls a c1) u s2 bu1 b21 hp hm
  have F2 : ¬ (pl.Bal a c2 (u + s0) ∧ pl.Bal a c2 (u - s0)) := fun ⟨hp, hm⟩ =>
    not_four_bal (pl.cls a c2) u s0 bu2 b02 hp hm
  -- the six instances of (R)
  have R1 : pl.Bal a c0 (u + s1) ∨ pl.Bal a c1 (u - s2) := by
    have hb : pl.Bal a c2 (u - s2) :=
      bal_congr (fun ℓ hℓ => by simp only [Pi.sub_apply, z2 ℓ hℓ, sub_zero]) bu2
    rcases bal_pairing h0 h1 h2 h3 d01 d23 (pt4 _ (Submodule.sub_mem _ hu4 hs24)) hb with h | h
    · left
      exact bal_add_const k0 (fun ℓ hℓ => by
        have e := hk0 ℓ hℓ
        rw [z0 ℓ hℓ] at e
        simp only [Pi.add_apply, Pi.sub_apply]
        linear_combination e) h
    · exact Or.inr h
  have R2 : pl.Bal a c0 (u - s1) ∨ pl.Bal a c1 (u + s2) := by
    have hb : pl.Bal a c2 (u + s2) :=
      bal_congr (fun ℓ hℓ => by simp only [Pi.add_apply, z2 ℓ hℓ, add_zero]) bu2
    rcases bal_pairing h0 h1 h2 h3 d01 d23 (pt4 _ (Submodule.add_mem _ hu4 hs24)) hb with h | h
    · left
      exact bal_add_const (-k0) (fun ℓ hℓ => by
        have e := hk0 ℓ hℓ
        rw [z0 ℓ hℓ] at e
        simp only [Pi.add_apply, Pi.sub_apply]
        linear_combination -e) h
    · exact Or.inr h
  have R3 : pl.Bal a c1 (u + s2) ∨ pl.Bal a c2 (u - s0) := by
    have hb : pl.Bal a c0 (u - s0) :=
      bal_congr (fun ℓ hℓ => by simp only [Pi.sub_apply, z0 ℓ hℓ, sub_zero]) bu0
    rcases bal_pairing h1 h2 h0 h3 d12 d03
      (fun x hx => by linear_combination pt4 _ (Submodule.sub_mem _ hu4 hs04) x hx) hb with h | h
    · left
      exact bal_add_const k1 (fun ℓ hℓ => by
        have e := hk1 ℓ hℓ
        rw [z1 ℓ hℓ] at e
        simp only [Pi.add_apply, Pi.sub_apply]
        linear_combination e) h
    · exact Or.inr h
  have R4 : pl.Bal a c1 (u - s2) ∨ pl.Bal a c2 (u + s0) := by
    have hb : pl.Bal a c0 (u + s0) :=
      bal_congr (fun ℓ hℓ => by simp only [Pi.add_apply, z0 ℓ hℓ, add_zero]) bu0
    rcases bal_pairing h1 h2 h0 h3 d12 d03
      (fun x hx => by linear_combination pt4 _ (Submodule.add_mem _ hu4 hs04) x hx) hb with h | h
    · left
      exact bal_add_const (-k1) (fun ℓ hℓ => by
        have e := hk1 ℓ hℓ
        rw [z1 ℓ hℓ] at e
        simp only [Pi.add_apply, Pi.sub_apply]
        linear_combination -e) h
    · exact Or.inr h
  have R5 : pl.Bal a c2 (u + s0) ∨ pl.Bal a c0 (u - s1) := by
    have hb : pl.Bal a c1 (u - s1) :=
      bal_congr (fun ℓ hℓ => by simp only [Pi.sub_apply, z1 ℓ hℓ, sub_zero]) bu1
    rcases bal_pairing h2 h0 h1 h3 d02.symm d13
      (fun x hx => by linear_combination pt4 _ (Submodule.sub_mem _ hu4 hs14) x hx) hb with h | h
    · left
      exact bal_add_const k2 (fun ℓ hℓ => by
        have e := hk2 ℓ hℓ
        rw [z2 ℓ hℓ] at e
        simp only [Pi.add_apply, Pi.sub_apply]
        linear_combination e) h
    · exact Or.inr h
  have R6 : pl.Bal a c2 (u - s0) ∨ pl.Bal a c0 (u + s1) := by
    have hb : pl.Bal a c1 (u + s1) :=
      bal_congr (fun ℓ hℓ => by simp only [Pi.add_apply, z1 ℓ hℓ, add_zero]) bu1
    rcases bal_pairing h2 h0 h1 h3 d02.symm d13
      (fun x hx => by linear_combination pt4 _ (Submodule.add_mem _ hu4 hs14) x hx) hb with h | h
    · left
      exact bal_add_const (-k2) (fun ℓ hℓ => by
        have e := hk2 ℓ hℓ
        rw [z2 ℓ hℓ] at e
        simp only [Pi.add_apply, Pi.sub_apply]
        linear_combination -e) h
    · exact Or.inr h
  have key : (pl.Bal a c0 (u + s1) ∧ pl.Bal a c1 (u + s2) ∧ pl.Bal a c2 (u + s0)) ∨
      (pl.Bal a c0 (u - s1) ∧ pl.Bal a c1 (u - s2) ∧ pl.Bal a c2 (u - s0)) :=
    six_rules F0 F1 F2 R1 R2 R3 R4 R5 R6
  rcases key with ⟨p0, p1, p2⟩ | ⟨m0, m1, m2⟩
  · exact Or.inl (typeII_core h0 h1 h2 h3 d01 d02 d03 d12 d13 d23 h36 hs0 n0 hs1 n1 hs2 n2 hu nu hS
      p0 p1 p2)
  · refine Or.inr (typeII_core h0 h1 h2 h3 d01 d02 d03 d12 d13 d23 h36 hs0 n0 hs1 n1 hs2 n2
      (u := -u) (Submodule.neg_mem _ hu) (fun h => nu ((Submodule.neg_mem_iff _).1 h)) hS ?_ ?_ ?_)
    · exact bal_neg_add 0 (fun ℓ _ => by simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply]; ring) m0
    · exact bal_neg_add 0 (fun ℓ _ => by simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply]; ring) m1
    · exact bal_neg_add 0 (fun ℓ _ => by simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply]; ring) m2

/-- **Type I does not occur for `p = 3`.** -/
theorem typeI_false {s0 s1 s2 s3 : L → ZMod 3}
    (hs0 : s0 ∈ pl.rel a (ZMod 3) {c1, c2, c3}) (n0 : s0 ∉ pl.CC a (ZMod 3))
    (hs1 : s1 ∈ pl.rel a (ZMod 3) {c0, c2, c3}) (n1 : s1 ∉ pl.CC a (ZMod 3))
    (hs2 : s2 ∈ pl.rel a (ZMod 3) {c0, c1, c3}) (n2 : s2 ∉ pl.CC a (ZMod 3))
    (hs3 : s3 ∈ pl.rel a (ZMod 3) {c0, c1, c2}) (n3 : s3 ∉ pl.CC a (ZMod 3))
    (hS : s0 + s1 + s2 + s3 ∈ pl.CC a (ZMod 3)) : False := by
  have hn : 1 ≤ 12 := by norm_num
  have hK := hK4 h0 h1 h2 h3 d01 d02 d03 d12 d13 d23
  have hKs : ∀ K : Finset P, K ⊆ {c0, c1, c2, c3} → ∀ k ∈ K, pl.inc k a :=
    fun K hKK k hk => hK k (hKK hk)
  have z0 : ∀ ℓ, pl.IsCls a c0 ℓ → s0 ℓ = 0 := fun ℓ hℓ =>
    constOn_zero_of_not_mem (hKs _ (by intro x; simp only [mem_insert, mem_singleton]; tauto)) hs0 h0
      (by simp [d01, d02, d03]) hℓ
  have z1 : ∀ ℓ, pl.IsCls a c1 ℓ → s1 ℓ = 0 := fun ℓ hℓ =>
    constOn_zero_of_not_mem (hKs _ (by intro x; simp only [mem_insert, mem_singleton]; tauto)) hs1 h1
      (by simp [d01.symm, d12, d13]) hℓ
  have z2 : ∀ ℓ, pl.IsCls a c2 ℓ → s2 ℓ = 0 := fun ℓ hℓ =>
    constOn_zero_of_not_mem (hKs _ (by intro x; simp only [mem_insert, mem_singleton]; tauto)) hs2 h2
      (by simp [d02.symm, d12.symm, d23]) hℓ
  obtain ⟨k0, hk0⟩ := constOn_of_CC hS hn h0
  obtain ⟨k1, hk1⟩ := constOn_of_CC hS hn h1
  simp only [Pi.add_apply] at hk0 hk1
  obtain ⟨b30, b31, b32⟩ := bal_of_rel3 h0 h1 h2 d01 d02 d12 hs3 n3
  obtain ⟨b01, b02, b03⟩ := bal_of_rel3 h1 h2 h3 d12 d13 d23 hs0 n0
  obtain ⟨b10, b12, b13⟩ := bal_of_rel3 h0 h2 h3 d02 d03 d23 hs1 n1
  obtain ⟨b20, b21, b23⟩ := bal_of_rel3 h0 h1 h3 d01 d03 d13 hs2 n2
  have hw : s2 - s3 ∈ pl.rel a (ZMod 3) {c0, c1, c2, c3} :=
    Submodule.sub_mem _ (rel_mono (by intro x; simp only [mem_insert, mem_singleton]; tauto) hs2)
      (rel_mono (by intro x; simp only [mem_insert, mem_singleton]; tauto) hs3)
  have hb : pl.Bal a c2 (s2 - s3) :=
    bal_neg_add 0 (fun ℓ hℓ => by simp only [Pi.sub_apply, z2 ℓ hℓ]; ring) b32
  rcases bal_pairing h0 h1 h2 h3 d01 d23
    (fun x hx => rel4_pt h0 h1 h2 h3 d01 d02 d03 d12 d13 d23 hw hx) hb with h | h
  · have bs : pl.Bal a c0 (s2 + s3) := bal_neg_add k0 (fun ℓ hℓ => by
      have e := hk0 ℓ hℓ
      rw [z0 ℓ hℓ] at e
      simp only [Pi.add_apply]
      linear_combination e) b10
    exact not_four_bal (pl.cls a c0) s2 s3 b20 b30 bs h
  · have bs : pl.Bal a c1 (s2 + s3) := bal_neg_add k1 (fun ℓ hℓ => by
      have e := hk1 ℓ hℓ
      rw [z1 ℓ hℓ] at e
      simp only [Pi.add_apply]
      linear_combination e) b01
    exact not_four_bal (pl.cls a c1) s2 s3 b21 b31 bs h

end four

end ProjectivePlane

end MC
