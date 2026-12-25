import MC.TheoremU4p

/-!
# Shape IV is impossible for `p ≥ 13`

In the last step of `TheoremU4p` the case left open for `p ≡ 1 (mod 4)` is: `|A_k| = |A_j| = |A_i| = 4`
and every component of every word `t_i + s t_j + u t_k` (`s ∈ A_k`, `u ∈ A_j`) has multiplicities
`3 + p δ_v` (shape IV). The count of `theorem_u_4p.md` §8.4 (5)(6):

* (`ridge4`) on a class the pairs `(f, g)(ℓ)` cover the four lines `f + r g = sp r` exactly;
* (`row_core`) for a line `m` of class `l` and a fixed `s`, some point of `m` sees three special
  lines of one word `W_{s, sρ}`, which gives `W_{s, sρ}(m) = -(U s + V (sρ) + s W ρ)` (if `p > 12`);
  the same with a fixed `u` and a fixed ratio `ρ` (by permuting the roles);
* (`cover5`) a set of pairs covering every `s`, every `ρ` and every product `sρ` has at least
  5 elements (the product of the 4-th roots of unity is `-1`);
* (`shapeIV_false`) counting: `5 · 4p ≤ 16 (p + 3)`, so `p ≤ 12`.
-/

open Finset
open scoped Classical

namespace MC

namespace ProjectivePlane

variable {P L : Type*} [Fintype P] [Fintype L] {p : ℕ} [Fact p.Prime]

section gen

variable {n : ℕ} {pl : ProjectivePlane P L n} {a : L}

variable (pl a) in
/-- The component `f` on the class `c` has multiplicities `3 + p δ_v`. -/
def IsT (c : P) (f : L → ZMod p) (v : ZMod p) : Prop :=
  ∀ z, pl.cntp a c f z = 3 + p * (if z = v then 1 else 0)

lemma isT_congr {c : P} {f g : L → ZMod p} {v : ZMod p} (h : ∀ ℓ, pl.IsCls a c ℓ → g ℓ = f ℓ)
    (hf : pl.IsT a c f v) : pl.IsT a c g v := fun z => by rw [cntp_congr h]; exact hf z

lemma isT_smul {c : P} {f g : L → ZMod p} {v r : ZMod p} (hr : r ≠ 0)
    (h : ∀ ℓ, pl.IsCls a c ℓ → g ℓ = r * f ℓ) (hf : pl.IsT a c f v) : pl.IsT a c g (r * v) := by
  intro z
  rw [cntp_smul hr h, hf]
  congr 3
  apply propext
  constructor
  · intro e; rw [← e, ← mul_assoc, mul_inv_cancel₀ hr, one_mul]
  · intro e; rw [e, ← mul_assoc, inv_mul_cancel₀ hr, one_mul]

lemma isT_le {c : P} {f : L → ZMod p} {v : ZMod p} (hf : pl.IsT a c f v) (z : ZMod p) :
    pl.cntp a c f z ≤ p + 3 := by
  rw [hf z]; split_ifs <;> omega

omit [Fintype P] in
lemma sum_one_delta {G : ZMod p → ℕ} (h : ∑ z, G z = 1) :
    ∃ v, ∀ z, G z = if z = v then 1 else 0 := by
  obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := univ) (f := G) (by omega)
  have e := Finset.add_sum_erase univ G (mem_univ v)
  rw [h] at e
  have r : ∑ z ∈ univ.erase v, G z = 0 := by omega
  refine ⟨v, fun z => ?_⟩
  split_ifs with hz
  · subst hz; omega
  · exact (Finset.sum_eq_zero_iff.1 r) z (Finset.mem_erase.2 ⟨hz, mem_univ _⟩)

lemma isT_of {m : ℕ} (hn : n = p * m) (hm4 : m = 4) (hp5 : 4 < p) {c : P} (hc : pl.inc c a)
    {f : L → ZMod p} (h : ∀ z, (pl.cntp a c f z : ZMod p) = 3) : ∃ v, pl.IsT a c f v := by
  have cm : pl.CMod a c f := fun u => by rw [h u, h 0]
  obtain ⟨μ, G, hG, hs⟩ := cmod_form' hn hc cm
  have h0 := h 0
  rw [hG 0] at h0
  push_cast at h0
  rw [CharP.cast_eq_zero (ZMod p) p, zero_mul, add_zero] at h0
  have hμ : μ = 3 := by
    have : ((μ : ℕ) : ZMod p) = ((3 : ℕ) : ZMod p) := by exact_mod_cast h0
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega : μ < p),
      Nat.mod_eq_of_lt (by omega : 3 < p)] at this
    exact this
  obtain ⟨v, hv⟩ := sum_one_delta (G := G) (by omega)
  exact ⟨v, fun z => by rw [hG z, hμ, hv z]⟩

/-- The ridge identity in shape IV: the pair counts are the numbers of the four lines through
the pair. -/
lemma ridge4 {m : ℕ} (hn : n = p * m) (hm4 : m = 4) {c : P} (hc : pl.inc c a) {f g : L → ZMod p}
    (hg : pl.Balp a c g) (h4 : (pl.Aset a c f g).card = 4) (sp : ZMod p → ZMod p)
    (hT : ∀ r ∈ pl.Aset a c f g, pl.IsT a c (fun ℓ => f ℓ + r * g ℓ) (sp r)) (x y : ZMod p) :
    pl.cntp2 a c f g x y = ((pl.Aset a c f g).filter (fun r => x + r * y = sp r)).card := by
  have h := ridge_bal hn hc hg (pl.Aset a c f g) (fun s hs => by
    rw [mem_Aset, not_not] at hs; exact hs) x y
  rw [Finset.sum_congr rfl (fun r hr => hT r hr (x + r * y)), Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const, h4, hm4] at h
  simp only [smul_eq_mul, Nat.cast_id] at h
  have hp := (Fact.out : p.Prime).pos
  have : p * ((pl.Aset a c f g).filter (fun r => x + r * y = sp r)).card = p * pl.cntp2 a c f g x y := by
    omega
  exact (Nat.eq_of_mul_eq_mul_left hp this).symm

lemma cntp2_pos {c : P} {f g : L → ZMod p} {x y : ZMod p} (h : 0 < pl.cntp2 a c f g x y) :
    ∃ ℓ, pl.IsCls a c ℓ ∧ f ℓ = x ∧ g ℓ = y := by
  obtain ⟨ℓ, hℓ⟩ := Finset.card_pos.1 h
  rw [Finset.mem_filter, mem_cls] at hℓ
  exact ⟨ℓ, hℓ.1, hℓ.2.1, hℓ.2.2⟩

lemma line_on {m : ℕ} (hn : n = p * m) (hm4 : m = 4) {c : P} (hc : pl.inc c a) {f g : L → ZMod p}
    (hg : pl.Balp a c g) (h4 : (pl.Aset a c f g).card = 4) (sp : ZMod p → ZMod p)
    (hT : ∀ r ∈ pl.Aset a c f g, pl.IsT a c (fun ℓ => f ℓ + r * g ℓ) (sp r))
    {r : ZMod p} (hr : r ∈ pl.Aset a c f g) (X : ZMod p) :
    ∃ ℓ, pl.IsCls a c ℓ ∧ g ℓ = X ∧ f ℓ + r * g ℓ = sp r := by
  have e := ridge4 hn hm4 hc hg h4 sp hT (sp r - r * X) X
  have : 0 < pl.cntp2 a c f g (sp r - r * X) X := by
    rw [e]; exact Finset.card_pos.2 ⟨r, Finset.mem_filter.2 ⟨hr, by ring⟩⟩
  obtain ⟨ℓ, h1, h2, h3⟩ := cntp2_pos this
  exact ⟨ℓ, h1, h3, by rw [h2, h3]; ring⟩

lemma line_cov {m : ℕ} (hn : n = p * m) (hm4 : m = 4) {c : P} (hc : pl.inc c a) {f g : L → ZMod p}
    (hg : pl.Balp a c g) (h4 : (pl.Aset a c f g).card = 4) (sp : ZMod p → ZMod p)
    (hT : ∀ r ∈ pl.Aset a c f g, pl.IsT a c (fun ℓ => f ℓ + r * g ℓ) (sp r))
    {ℓ : L} (hℓ : pl.IsCls a c ℓ) : ∃ r ∈ pl.Aset a c f g, f ℓ + r * g ℓ = sp r := by
  have e := ridge4 hn hm4 hc hg h4 sp hT (f ℓ) (g ℓ)
  have : 0 < pl.cntp2 a c f g (f ℓ) (g ℓ) :=
    Finset.card_pos.2 ⟨ℓ, Finset.mem_filter.2 ⟨mem_cls.2 hℓ, rfl, rfl⟩⟩
  rw [e] at this
  obtain ⟨r, hr⟩ := Finset.card_pos.1 this
  exact ⟨r, (Finset.mem_filter.1 hr).1, (Finset.mem_filter.1 hr).2⟩

end gen

lemma sum4d {R : Type*} [AddCommMonoid R] {i j k l : Fin 4} (D : Dist i j k l) (F : Fin 4 → R) :
    ∑ q, F q = F i + F j + F k + F l := by
  have hu : (univ : Finset (Fin 4)) = {i, j, k, l} := by
    revert D; revert i j k l; unfold Dist; decide
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := D
  rw [hu, Finset.sum_insert (by simp [d1, d2, d3]), Finset.sum_insert (by simp [d4, d5]),
    Finset.sum_pair d6]
  abel

/-- A closed set of 4 nonzero residues: the product of its ratios to one element is `-1`. -/
lemma prodH (hp2 : p ≠ 2) {A : Finset (ZMod p)} (h0 : (0 : ZMod p) ∉ A) (hc : DegP.Closed A)
    (h4 : A.card = 4) {s0 : ZMod p} (hs0 : s0 ∈ A) : ∏ s ∈ A, s / s0 = -1 := by
  have nz : ∀ y ∈ A, y ≠ 0 := fun y hy e => h0 (e ▸ hy)
  have s00 := nz s0 hs0
  set H := A.image (fun s => s / s0) with hH
  have inj : Set.InjOn (fun s => s / s0) A := fun x _ y _ e => (div_left_inj₀ s00).1 e
  have hprod : ∏ s ∈ A, s / s0 = ∏ h ∈ H, h := (Finset.prod_image (f := id) inj).symm
  have hcard : H.card = 4 := by rw [Finset.card_image_of_injOn inj, h4]
  have memH : ∀ h, h ∈ H ↔ h * s0 ∈ A := by
    intro h
    constructor
    · intro hh
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hh
      rwa [div_mul_cancel₀ s s00]
    · intro hh
      exact Finset.mem_image.2 ⟨h * s0, hh, mul_div_cancel_right₀ h s00⟩
  have mul : ∀ x ∈ H, ∀ y ∈ H, x * y ∈ H := by
    intro x hx y hy
    rw [memH] at hx hy ⊢
    exact hc s0 hs0 (x * s0) hx (y * s0) hy (x * y * s0) (by ring)
  have one : (1 : ZMod p) ∈ H := (memH 1).2 (by rwa [one_mul])
  have pow4 : ∀ h ∈ H, h ^ 4 = 1 := by
    intro h hh
    have := DegP.ratio_pow_card h0 hc ((memH h).1 hh) hs0
    rwa [h4, mul_div_cancel_right₀ h s00] at this
  have sq : ∀ h ∈ H, h ^ 2 = 1 ∨ h ^ 2 = -1 := by
    intro h hh
    have : (h ^ 2 - 1) * (h ^ 2 + 1) = 0 := by linear_combination pow4 h hh
    rcases mul_eq_zero.1 this with e | e
    · exact Or.inl (sub_eq_zero.1 e)
    · exact Or.inr (eq_neg_of_add_eq_zero_left e)
  have pm : ∀ h : ZMod p, h ^ 2 = 1 → h = 1 ∨ h = -1 := by
    intro h e
    have : (h - 1) * (h + 1) = 0 := by linear_combination e
    rcases mul_eq_zero.1 this with e | e
    · exact Or.inl (sub_eq_zero.1 e)
    · exact Or.inr (eq_neg_of_add_eq_zero_left e)
  have two : (2 : ZMod p) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
    rcases (Nat.dvd_prime Nat.prime_two).1 this with e | e
    · exact (Fact.out : p.Prime).one_lt.ne' e
    · exact hp2 e
  have m1 : (-1 : ZMod p) ≠ 1 := by
    intro e; apply two; linear_combination -e
  -- some element is not `±1`
  obtain ⟨ι, hι, hι1, hι2⟩ : ∃ ι ∈ H, ι ≠ 1 ∧ ι ≠ -1 := by
    by_contra hcon
    push_neg at hcon
    have : H ⊆ {1, -1} := by
      intro h hh
      by_cases e : h = 1
      · simp [e]
      · simp [hcon h hh e]
    have := (Finset.card_le_card this).trans (Finset.card_le_two (a := (1 : ZMod p)) (b := -1))
    omega
  have ι2 : ι ^ 2 = -1 := by
    rcases sq ι hι with e | e
    · rcases pm ι e with e' | e'
      · exact absurd e' hι1
      · exact absurd e' hι2
    · exact e
  have mone : (-1 : ZMod p) ∈ H := by rw [← ι2, pow_two]; exact mul ι hι ι hι
  have mι : -ι ∈ H := by rw [neg_eq_neg_one_mul]; exact mul _ mone ι hι
  have ι0 : ι ≠ 0 := by intro e; rw [e] at ι2; simp at ι2
  have n1 : -ι ≠ 1 := fun e => hι2 (by linear_combination -e)
  have n2 : -ι ≠ -1 := fun e => hι1 (by linear_combination -e)
  have n3 : -ι ≠ ι := fun e => ι0 (by
    have : (2 : ZMod p) * ι = 0 := by linear_combination -e
    exact (mul_eq_zero.1 this).resolve_left two)
  have sub : ({1, -1, ι, -ι} : Finset (ZMod p)) ⊆ H := by
    intro h hh
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl | rfl | rfl <;> assumption
  have c4 : ({1, -1, ι, -ι} : Finset (ZMod p)).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [m1.symm, hι1.symm, n1.symm]),
      Finset.card_insert_of_notMem (by simp [hι2.symm, n2.symm]), Finset.card_pair n3.symm]
  have eq := Finset.eq_of_subset_of_card_le sub (by rw [hcard, c4])
  rw [hprod, ← eq, Finset.prod_insert (by simp [m1.symm, hι1.symm, n1.symm]),
    Finset.prod_insert (by simp [hι2.symm, n2.symm]), Finset.prod_pair n3.symm]
  linear_combination ι2


lemma prod_of_image {T : Finset (ZMod p)} {G : Finset (ZMod p × ZMod p)} (φ : ZMod p × ZMod p → ZMod p)
    (himg : G.image φ = T) (hcard : T.card = 4) (hG4 : G.card ≤ 4) :
    ∏ x ∈ T, x = ∏ q ∈ G, φ q := by
  have : (G.image φ).card = G.card := by
    have := Finset.card_image_le (s := G) (f := φ); rw [himg] at this ⊢; omega
  rw [← himg, Finset.prod_image (f := fun x => x) (Finset.card_image_iff.1 this)]

lemma prod_scale {A B : Finset (ZMod p)} {c : ZMod p} (c0 : c ≠ 0) (hA : A.card = 4) (hB : B.card = 4)
    (h : ∀ x ∈ A, x * c ∈ B) : ∏ x ∈ B, x = (∏ x ∈ A, x) * c ^ 4 := by
  have inj : Set.InjOn (fun x => x * c) A := fun x _ y _ e => mul_right_cancel₀ c0 e
  have sub : A.image (fun x => x * c) ⊆ B := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy; exact h x hx
  have eq := Finset.eq_of_subset_of_card_le sub (by rw [Finset.card_image_of_injOn inj, hA, hB])
  rw [← eq, Finset.prod_image (f := fun x => x) inj]
  simp only [Finset.prod_mul_distrib, Finset.prod_const, hA]

/-- Pairs `(s, ρ)` covering every `s ∈ A_k`, every `ρ ∈ A_i` and every product `sρ ∈ A_j` are at
least 5 (no complete mapping of the cyclic group of order 4). -/
lemma cover5 (hp2 : p ≠ 2) {Ak Ai Aj : Finset (ZMod p)} (h0 : (0 : ZMod p) ∉ Ak)
    (hc : DegP.Closed Ak) (hk : Ak.card = 4) (hi : Ai.card = 4) (hj : Aj.card = 4)
    (hi0 : (0 : ZMod p) ∉ Ai) (hm : ∀ s ∈ Ak, ∀ ρ ∈ Ai, s * ρ ∈ Aj)
    {G : Finset (ZMod p × ZMod p)} (hG : G ⊆ Ak ×ˢ Ai)
    (h1 : ∀ s ∈ Ak, ∃ ρ, (s, ρ) ∈ G) (h2 : ∀ ρ ∈ Ai, ∃ s, (s, ρ) ∈ G)
    (h3 : ∀ u ∈ Aj, ∃ q ∈ G, q.1 * q.2 = u) : 5 ≤ G.card := by
  by_contra hlt
  have hG4 : G.card ≤ 4 := by omega
  have e1 : G.image Prod.fst = Ak := by
    ext s; constructor
    · intro hs; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hs; exact (Finset.mem_product.1 (hG hq)).1
    · intro hs; obtain ⟨ρ, h⟩ := h1 s hs; exact Finset.mem_image.2 ⟨_, h, rfl⟩
  have e2 : G.image Prod.snd = Ai := by
    ext s; constructor
    · intro hs; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hs; exact (Finset.mem_product.1 (hG hq)).2
    · intro hs; obtain ⟨σ, h⟩ := h2 s hs; exact Finset.mem_image.2 ⟨_, h, rfl⟩
  have e3 : G.image (fun q => q.1 * q.2) = Aj := by
    ext u; constructor
    · intro hu; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hu
      have := Finset.mem_product.1 (hG hq); exact hm _ this.1 _ this.2
    · intro hu; obtain ⟨q, hq, e⟩ := h3 u hu; exact Finset.mem_image.2 ⟨q, hq, e⟩
  have P1 := prod_of_image _ e1 hk hG4
  have P2 := prod_of_image _ e2 hi hG4
  have P3 := prod_of_image _ e3 hj hG4
  rw [Finset.prod_mul_distrib, ← P1, ← P2] at P3
  obtain ⟨s0, hs0⟩ : Ak.Nonempty := Finset.card_pos.1 (by omega)
  have s00 : s0 ≠ 0 := fun e => h0 (e ▸ hs0)
  have Q := prod_scale s00 hi hj (fun ρ hρ => by rw [mul_comm]; exact hm s0 hs0 ρ hρ)
  have R := prodH hp2 h0 hc hk hs0
  have R' : ∏ s ∈ Ak, s = -(s0 ^ 4) := by
    have : ∏ s ∈ Ak, s = ∏ s ∈ Ak, (s / s0 * s0) :=
      Finset.prod_congr rfl (fun s _ => (div_mul_cancel₀ s s00).symm)
    rw [this, Finset.prod_mul_distrib, R, Finset.prod_const, hk]; ring
  have ne : ∏ x ∈ Ai, x ≠ 0 := Finset.prod_ne_zero_iff.2 (fun x hx e => hi0 (e ▸ hx))
  have two : (2 : ZMod p) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
    rcases (Nat.dvd_prime Nat.prime_two).1 this with e | e
    · exact (Fact.out : p.Prime).one_lt.ne' e
    · exact hp2 e
  have : (2 : ZMod p) * (s0 ^ 4 * ∏ x ∈ Ai, x) = 0 := by
    rw [R'] at P3; linear_combination P3 - Q
  rcases mul_eq_zero.1 this with e | e
  · exact two e
  · exact mul_ne_zero (pow_ne_zero 4 s00) ne e

lemma alg_ratio {ρ u A B C Uv Vv Wv : ZMod p} (ρ0 : ρ ≠ 0) (u0 : u ≠ 0)
    (h : B + ρ * C + (ρ * u⁻¹) * A = -(Wv + (ρ * u⁻¹) * Uv + ρ * (u⁻¹ * Vv))) :
    A + u / ρ * B + u * C = -(Uv + Vv + u / ρ * Wv) := by
  have k : u / ρ * ρ * u⁻¹ = 1 := by field_simp
  have k2 : u / ρ * ρ = u := by field_simp
  linear_combination (u / ρ) * h - (A + Uv + Vv) * k - C * k2

section g4

variable {pl : ProjectivePlane P L (4 * p)} {a : L} {κ : Fin 4 → P} {t : Fin 4 → L → ZMod p} {l : Fin 4}
  (N : pl.Net4p a κ t l)

include N

variable {i j k : Fin 4}

/-- The point argument of §8.4 (5): for a line `m` of class `l` and a fixed `s`, some word
`t_i + s t_j + sρ t_k` takes at `m` minus the sum of its three special values. -/
lemma row_core (D : Dist i j k l) (hp : 12 < p) {s U : ZMod p}
    (H1 : ∀ X, ∃ ℓ, pl.IsCls a (κ k) ℓ ∧ t j ℓ = X ∧ t i ℓ + s * t j ℓ = U)
    (Sj Si : Finset (ZMod p)) (V Wf : ZMod p → ZMod p) (hSj : Sj.card = 4) (hSi : Si.card = 4)
    (hSij : ∀ ρ ∈ Si, s * ρ ∈ Sj)
    (H2 : ∀ ℓ, pl.IsCls a (κ j) ℓ → ∃ u ∈ Sj, t i ℓ + u * t k ℓ = V u)
    (H3 : ∀ ℓ, pl.IsCls a (κ i) ℓ → ∃ ρ ∈ Si, t j ℓ + ρ * t k ℓ = Wf ρ)
    {m : L} (hm : pl.IsCls a (κ l) m) :
    ∃ ρ ∈ Si, t i m + s * t j m + (s * ρ) * t k m = -(U + V (s * ρ) + s * Wf ρ) := by
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := D
  set A := t i m
  set B := t j m
  set C := t k m
  set T := (Sj ×ˢ Si).filter (fun q => q.1 ≠ s * q.2) with hT
  have cT : T.card ≤ 12 := by
    set I := Si.image (fun ρ => (s * ρ, ρ))
    have sub1 : I ⊆ Sj ×ˢ Si := by
      intro q hq
      obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.1 hq
      exact Finset.mem_product.2 ⟨hSij ρ hρ, hρ⟩
    have sub2 : T ⊆ (Sj ×ˢ Si) \ I := by
      intro q hq
      rw [hT, Finset.mem_filter] at hq
      refine Finset.mem_sdiff.2 ⟨hq.1, fun hI => ?_⟩
      obtain ⟨ρ, -, rfl⟩ := Finset.mem_image.1 hI
      exact hq.2 rfl
    have cI : I.card = 4 := by
      rw [Finset.card_image_of_injective _ (fun x y e => (Prod.ext_iff.1 e).2), hSi]
    have := Finset.card_le_card sub2
    rw [Finset.card_sdiff_of_subset sub1, Finset.card_product, hSj, hSi, cI] at this
    omega
  set F : ZMod p × ZMod p → ZMod p := fun q =>
    -(C * q.1 * q.2 + q.2 * (V q.1 + U + A) + q.1 * (Wf q.2 + B)) / (q.1 - s * q.2) with hF
  obtain ⟨X, hX⟩ : ∃ X, X ∉ T.image F := by
    by_contra hcon
    push Not at hcon
    have : (univ : Finset (ZMod p)) ⊆ T.image F := fun x _ => hcon x
    have := (Finset.card_le_card this).trans (Finset.card_image_le.trans cT)
    rw [Finset.card_univ, ZMod.card] at this
    omega
  obtain ⟨xk, hxk, e1, e2⟩ := H1 X
  obtain ⟨P0, hP, hPk, hPm⟩ := meet_aff (N.ha k) (N.ha l) (N.inj.ne d6) hxk hm
  have jk : pl.jn a P0 (κ k) = xk := jn_eq_of_cls hP (N.ha k) hxk hPk
  have jl : pl.jn a P0 (κ l) = m := jn_eq_of_cls hP (N.ha l) hm hPm
  set xj := pl.jn a P0 (κ j)
  set xi := pl.jn a P0 (κ i)
  have cj : pl.IsCls a (κ j) xj := isCls_jn hP (N.ha j)
  have ci : pl.IsCls a (κ i) xi := isCls_jn hP (N.ha i)
  obtain ⟨u, hu, e3⟩ := H2 xj cj
  obtain ⟨ρ, hρ, e4⟩ := H3 xi ci
  have D : Dist i j k l := ⟨d1, d2, d3, d4, d5, d6⟩
  have S : ∀ q, t q xi + t q xj + t q xk + t q m = 0 := by
    intro q
    have := N.sum q P0 hP
    rwa [sum4d D, jk, jl] at this
  have Si' := S i
  have Sj' := S j
  have Sk' := S k
  rw [N.zero i xi ci] at Si'
  rw [N.zero j xj cj] at Sj'
  rw [N.zero k xk hxk] at Sk'
  by_cases hus : u = s * ρ
  · refine ⟨ρ, hρ, ?_⟩
    rw [hus] at e3
    linear_combination -e2 - e3 - s * e4 + Si' + s * Sj' + s * ρ * Sk'
  · exfalso
    apply hX
    refine Finset.mem_image.2 ⟨(u, ρ), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hu, hρ⟩, hus⟩, ?_⟩
    have hne : u - s * ρ ≠ 0 := sub_ne_zero.2 hus
    simp only [hF]
    rw [div_eq_iff hne, ← e1]
    linear_combination ρ * e3 + ρ * e2 + u * e4 - ρ * Si' - u * Sj' - u * ρ * Sk'

/-- Shape IV is impossible for `p > 12` (§8.4 (5)(6)). -/
lemma shapeIV_false (hp : 12 < p) (D : Dist i j k l)
    (hk4 : (pl.Aset a (κ k) (t i) (t j)).card = 4) (hj4 : (pl.Aset a (κ j) (t i) (t k)).card = 4)
    (hi4 : (pl.Aset a (κ i) (t j) (t k)).card = 4) (U V Wf : ZMod p → ZMod p)
    (hU : ∀ s ∈ pl.Aset a (κ k) (t i) (t j), pl.IsT a (κ k) (fun ℓ => t i ℓ + s * t j ℓ) (U s))
    (hV : ∀ u ∈ pl.Aset a (κ j) (t i) (t k), pl.IsT a (κ j) (fun ℓ => t i ℓ + u * t k ℓ) (V u))
    (hW : ∀ ρ ∈ pl.Aset a (κ i) (t j) (t k), pl.IsT a (κ i) (fun ℓ => t j ℓ + ρ * t k ℓ) (Wf ρ))
    (hL : ∀ s ∈ pl.Aset a (κ k) (t i) (t j), ∀ u ∈ pl.Aset a (κ j) (t i) (t k), ∀ z,
      pl.cntp a (κ l) (w3 t i j k s u) z ≤ p + 3) : False := by
  have hp2 : p ≠ 2 := by omega
  have hp4 : ¬ p ∣ 4 := not_dvd4 (by omega)
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := D
  have D' : Dist i j k l := ⟨d1, d2, d3, d4, d5, d6⟩
  have Dj : Dist i k j l := ⟨d2, d1, d3, d4.symm, d6, d5⟩
  have Di : Dist j k i l := ⟨d4, d1.symm, d5, d2.symm, d6, d3⟩
  set Ak := pl.Aset a (κ k) (t i) (t j) with hAk
  set Aj := pl.Aset a (κ j) (t i) (t k) with hAj
  set Ai := pl.Aset a (κ i) (t j) (t k) with hAi
  have zk : (0 : ZMod p) ∉ Ak := zero_notin_g N j d2.symm (by nel)
  have zj : (0 : ZMod p) ∉ Aj := zero_notin_g N k d1.symm (by nel)
  have zi : (0 : ZMod p) ∉ Ai := zero_notin_g N k d1 (by nel)
  have nz : ∀ {A : Finset (ZMod p)}, (0 : ZMod p) ∉ A → ∀ {x}, x ∈ A → x ≠ 0 :=
    fun h0 _ hx e => h0 (e ▸ hx)
  have bk : pl.Balp a (κ k) (t j) := N.bal k j d4.symm (by nel)
  have bj : pl.Balp a (κ j) (t k) := N.bal j k d4 (by nel)
  have bi : pl.Balp a (κ i) (t k) := N.bal i k d2 (by nel)
  have Ok := fun {s} (hs : s ∈ Ak) X => line_on (hn4p p) rfl (N.ha k) bk hk4 U hU hs X
  have Oj := fun {u} (hu : u ∈ Aj) X => line_on (hn4p p) rfl (N.ha j) bj hj4 V hV hu X
  have Oi := fun {ρ} (hρ : ρ ∈ Ai) X => line_on (hn4p p) rfl (N.ha i) bi hi4 Wf hW hρ X
  have Ck := fun ℓ (hℓ : pl.IsCls a (κ k) ℓ) => line_cov (hn4p p) rfl (N.ha k) bk hk4 U hU hℓ
  have Cj := fun ℓ (hℓ : pl.IsCls a (κ j) ℓ) => line_cov (hn4p p) rfl (N.ha j) bj hj4 V hV hℓ
  have Ci := fun ℓ (hℓ : pl.IsCls a (κ i) ℓ) => line_cov (hn4p p) rfl (N.ha i) bi hi4 Wf hW hℓ
  set c : ZMod p × ZMod p → ZMod p := fun q => -(U q.1 + V (q.1 * q.2) + q.1 * Wf q.2) with hc
  set G : L → Finset (ZMod p × ZMod p) := fun m =>
    (Ak ×ˢ Ai).filter (fun q => w3 t i j k q.1 (q.1 * q.2) m = c q) with hG
  have memG : ∀ m s ρ, s ∈ Ak → ρ ∈ Ai →
      t i m + s * t j m + (s * ρ) * t k m = -(U s + V (s * ρ) + s * Wf ρ) → (s, ρ) ∈ G m := by
    intro m s ρ hs hρ e
    exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hs, hρ⟩, by simp only [w3, hc]; exact e⟩
  have cinv : ∀ {A : Finset (ZMod p)}, A.card = 4 → (A.image (·⁻¹)).card = 4 := fun h => by
    rw [Finset.card_image_of_injective _ inv_injective, h]
  have low : ∀ m ∈ pl.cls a (κ l), 5 ≤ (G m).card := by
    intro m hm
    rw [mem_cls] at hm
    refine cover5 hp2 zk (closed_g N hp4 D') hk4 hi4 hj4 zi (fun s hs ρ hρ => C2_g N D' hs hρ)
      (Finset.filter_subset _ _) ?_ ?_ ?_
    · -- rows
      intro s hs
      obtain ⟨ρ, hρ, e⟩ := row_core N D' hp (Ok hs) Aj Ai V Wf hj4 hi4
        (fun ρ hρ => C2_g N D' hs hρ) Cj Ci hm
      exact ⟨ρ, memG m s ρ hs hρ e⟩
    · -- ratios
      intro ρ hρ
      have ρ0 := nz zi hρ
      obtain ⟨r, hr, e⟩ := row_core N Di hp (Oi hρ) (Ak.image (·⁻¹)) (Aj.image (·⁻¹))
        (fun r => r * U r⁻¹) (fun r => r * V r⁻¹) (cinv hk4) (cinv hj4)
        (by
          intro r hr
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hr
          refine Finset.mem_image.2 ⟨u / ρ, C3_g N D' hu hρ, ?_⟩
          rw [inv_div, div_eq_mul_inv])
        (by
          intro ℓ hℓ
          obtain ⟨s, hs, e⟩ := Ck ℓ hℓ
          have s0 := nz zk hs
          refine ⟨s⁻¹, Finset.mem_image.2 ⟨s, hs, rfl⟩, ?_⟩
          simp only [inv_inv, ← e]; field_simp; ring)
        (by
          intro ℓ hℓ
          obtain ⟨u, hu, e⟩ := Cj ℓ hℓ
          have u0 := nz zj hu
          refine ⟨u⁻¹, Finset.mem_image.2 ⟨u, hu, rfl⟩, ?_⟩
          simp only [inv_inv, ← e]; field_simp; ring) hm
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hr
      have u0 := nz zj hu
      have e5 : (ρ * u⁻¹)⁻¹ = u / ρ := by rw [mul_inv, inv_inv, div_eq_mul_inv, mul_comm]
      rw [e5, inv_inv] at e
      have k2 : u / ρ * ρ = u := by field_simp
      refine ⟨u / ρ, memG m _ ρ (C3_g N D' hu hρ) hρ ?_⟩
      rw [k2]
      exact alg_ratio ρ0 u0 e
    · -- columns
      intro u hu
      obtain ⟨r, hr, e⟩ := row_core N Dj hp (Oj hu) Ak (Ai.image (·⁻¹)) U (fun r => r * Wf r⁻¹)
        hk4 (cinv hi4)
        (by
          intro r hr
          obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.1 hr
          rw [← div_eq_mul_inv]; exact C3_g N D' hu hρ)
        Ck
        (by
          intro ℓ hℓ
          obtain ⟨ρ, hρ, e⟩ := Ci ℓ hℓ
          have ρ0 := nz zi hρ
          refine ⟨ρ⁻¹, Finset.mem_image.2 ⟨ρ, hρ, rfl⟩, ?_⟩
          simp only [inv_inv, ← e]; field_simp; ring) hm
      obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.1 hr
      have ρ0 := nz zi hρ
      rw [inv_inv] at e
      have hs : u * ρ⁻¹ ∈ Ak := by rw [← div_eq_mul_inv]; exact C3_g N D' hu hρ
      refine ⟨(u * ρ⁻¹, ρ), memG m _ ρ hs hρ ?_, inv_mul_cancel_right₀ ρ0 u⟩
      rw [inv_mul_cancel_right₀ ρ0]
      linear_combination e
  -- the count
  have hcl := card_cls (pl := pl) (N.ha l)
  have lower : (pl.cls a (κ l)).card * 5 ≤ ∑ m ∈ pl.cls a (κ l), (G m).card := by
    have := Finset.card_nsmul_le_sum _ _ _ low; rwa [smul_eq_mul] at this
  have upper : ∑ m ∈ pl.cls a (κ l), (G m).card ≤ 16 * (p + 3) := by
    have e : ∑ m ∈ pl.cls a (κ l), (G m).card =
        ∑ q ∈ Ak ×ˢ Ai, pl.cntp a (κ l) (w3 t i j k q.1 (q.1 * q.2)) (c q) := by
      simp only [hG, Finset.card_filter, cntp]
      exact Finset.sum_comm
    rw [e]
    calc ∑ q ∈ Ak ×ˢ Ai, pl.cntp a (κ l) (w3 t i j k q.1 (q.1 * q.2)) (c q)
        ≤ ∑ q ∈ Ak ×ˢ Ai, (p + 3) := Finset.sum_le_sum (fun q hq => by
          have := Finset.mem_product.1 hq
          exact hL _ this.1 _ (C2_g N D' this.1 this.2) _)
      _ = 16 * (p + 3) := by rw [Finset.sum_const, Finset.card_product, hk4, hi4]; simp
  rw [hcl] at lower
  omega

lemma isT_cast {c : P} {f : L → ZMod p} {v : ZMod p} (hf : pl.IsT a c f v) (z : ZMod p) :
    (pl.cntp a c f z : ZMod p) = 3 := by
  rw [hf z]; push_cast; rw [CharP.cast_eq_zero (ZMod p) p, zero_mul, add_zero]

lemma card_four (hp5 : 4 < p) {c : P} (hc : pl.inc c a) {f g : L → ZMod p} (hg : pl.Balp a c g)
    (h0 : (0 : ZMod p) ∉ pl.Aset a c f g)
    (h3 : ∀ r ∈ pl.Aset a c f g, (pl.cntp a c (fun ℓ => f ℓ + r * g ℓ) 0 : ZMod p) = 3) :
    (pl.Aset a c f g).card = 4 := by
  have R0 := ridge_mod (hn4p p) hc hg (f := f) 0 0
  simp only [mul_zero, add_zero] at R0
  rw [Finset.sum_congr rfl h3, Finset.sum_const, nsmul_eq_mul] at R0
  have c4 : ((pl.Aset a c f g).card : ZMod p) = ((4 : ℕ) : ZMod p) := by
    push_cast at R0 ⊢; linear_combination -R0
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (card_lt_p h0), Nat.mod_eq_of_lt hp5] at c4
  exact c4

/-- The constant word for every prime `p > 10`. -/
lemma const_word_all (hp : 10 < p) (hT : TabHyp p) (D : Dist i j k l) :
    ∃ s u : ZMod p, s ≠ 0 ∧ u ≠ 0 ∧ pl.AllConstp a κ (w3 t i j k s u) := by
  have hp5 : 4 < p := by omega
  by_cases h3 : p % 4 = 3
  · exact const_word_g N hp5 hT h3 D
  have hp12 : 12 < p := by
    have hpr : p.Prime := Fact.out
    have : p ≠ 12 := by rintro rfl; norm_num at hpr
    omega
  have hp4 := not_dvd4 hp5
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := D
  have D' : Dist i j k l := ⟨d1, d2, d3, d4, d5, d6⟩
  set Ak := pl.Aset a (κ k) (t i) (t j) with hAk
  set Aj := pl.Aset a (κ j) (t i) (t k) with hAj
  set Ai := pl.Aset a (κ i) (t j) (t k) with hAi
  have zk : (0 : ZMod p) ∉ Ak := zero_notin_g N j d2.symm (by nel)
  have zj : (0 : ZMod p) ∉ Aj := zero_notin_g N k d1.symm (by nel)
  have zi : (0 : ZMod p) ∉ Ai := zero_notin_g N k d1 (by nel)
  by_contra hno
  have hTw : ∀ s ∈ Ak, ∀ u ∈ Aj, ∀ q z, (pl.cntp a (κ q) (w3 t i j k s u) z : ZMod p) = 3 := by
    intro s hs u hu
    rcases tab_word_g N hp5 hT D' hs hu with h | h
    · exfalso
      apply hno
      refine ⟨s, u, fun e => zk (e ▸ hs), fun e => zj (e ▸ hu), fun q => ?_⟩
      obtain ⟨z, hz⟩ := h q
      exact const_of_cardp (N.ha q) hz
    · exact h
  obtain ⟨s0, hs0⟩ := aset_nonempty_g N hp4 (t := t) (x := i) (y := j) (c := k) d4.symm (by nel)
  obtain ⟨u0, hu0⟩ := aset_nonempty_g N hp4 (t := t) (x := i) (y := k) (c := j) d4 (by nel)
  have s00 : s0 ≠ 0 := fun e => zk (e ▸ hs0)
  have hU' : ∀ s, ∃ v, s ∈ Ak → pl.IsT a (κ k) (fun ℓ => t i ℓ + s * t j ℓ) v := by
    intro s
    by_cases hs : s ∈ Ak
    · obtain ⟨v, hv⟩ := isT_of (hn4p p) rfl hp5 (N.ha k) (f := fun ℓ => t i ℓ + s * t j ℓ)
        (fun z => by rw [← cntp_congr (fun ℓ h => on_k_g N s u0 h)]; exact hTw s hs u0 hu0 k z)
      exact ⟨v, fun _ => hv⟩
    · exact ⟨0, fun h => absurd h hs⟩
  have hV' : ∀ u, ∃ v, u ∈ Aj → pl.IsT a (κ j) (fun ℓ => t i ℓ + u * t k ℓ) v := by
    intro u
    by_cases hu : u ∈ Aj
    · obtain ⟨v, hv⟩ := isT_of (hn4p p) rfl hp5 (N.ha j) (f := fun ℓ => t i ℓ + u * t k ℓ)
        (fun z => by rw [← cntp_congr (fun ℓ h => on_j_g N D' s0 u h)]; exact hTw s0 hs0 u hu j z)
      exact ⟨v, fun _ => hv⟩
    · exact ⟨0, fun h => absurd h hu⟩
  have hW' : ∀ ρ, ∃ v, ρ ∈ Ai → pl.IsT a (κ i) (fun ℓ => t j ℓ + ρ * t k ℓ) v := by
    intro ρ
    by_cases hρ : ρ ∈ Ai
    · have hu := C2_g N D' hs0 hρ
      have e : s0 * ρ / s0 = ρ := by field_simp
      obtain ⟨v, hv⟩ := isT_of (hn4p p) rfl hp5 (N.ha i) (f := fun ℓ => t j ℓ + ρ * t k ℓ)
        (fun z => by
          have := hTw s0 hs0 _ hu i (s0 * z)
          rw [cntp_smul s00 (fun ℓ h => on_i_g N s00 (s0 * ρ) h), inv_mul_cancel_left₀ s00, e] at this
          exact this)
      exact ⟨v, fun _ => hv⟩
    · exact ⟨0, fun h => absurd h hρ⟩
  choose U hU using hU'
  choose V hV using hV'
  choose Wf hW using hW'
  have hk4 := card_four N hp5 (N.ha k) (N.bal k j d4.symm (by nel)) zk (fun r hr => isT_cast N (hU r hr) 0)
  have hj4 := card_four N hp5 (N.ha j) (N.bal j k d4 (by nel)) zj (fun r hr => isT_cast N (hV r hr) 0)
  have hi4 := card_four N hp5 (N.ha i) (N.bal i k d2 (by nel)) zi (fun r hr => isT_cast N (hW r hr) 0)
  have hL : ∀ s ∈ Ak, ∀ u ∈ Aj, ∀ z, pl.cntp a (κ l) (w3 t i j k s u) z ≤ p + 3 := by
    intro s hs u hu z
    obtain ⟨v, hv⟩ := isT_of (hn4p p) rfl hp5 (N.ha l) (hTw s hs u hu l)
    exact isT_le hv z
  exact shapeIV_false N hp12 D' hk4 hj4 hi4 U V Wf hU hV hW hL

end g4

variable {pl : ProjectivePlane P L (4 * p)} {a : L}

theorem coherent_all {κ : Fin 4 → P} {t : Fin 4 → L → ZMod p}
    (N : ∀ l, pl.Net4p a κ t l) (hp : 10 < p) (hT : TabHyp p) : pl.CoherentType a (ZMod p) t := by
  have D1 : Dist 0 1 2 3 := by unfold Dist; decide
  have D2 : Dist 1 2 3 0 := by unfold Dist; decide
  obtain ⟨s, u, -, -, h1⟩ := const_word_all (N 3) hp hT D1
  obtain ⟨s', u', -, -, h2⟩ := const_word_all (N 0) hp hT D2
  have e1 : wdp t ![1, s, u, 0] = w3 t 0 1 2 s u := by
    funext ℓ; simp [wdp, w3, Fin.sum_univ_four]
  have e2 : wdp t ![0, 1, s', u'] = w3 t 1 2 3 s' u' := by
    funext ℓ; simp [wdp, w3, Fin.sum_univ_four]
  exact coh_of_twop (N 0) (d := ![1, s, u, 0]) (e := ![0, 1, s', u']) (by simp) (e1 ▸ h1) (e2 ▸ h2)

/-- **Theorem U for order `4p`**, every prime `p > 10`, assuming the word table `TabHyp p`. -/
theorem theoremU_4p_all (hp : 10 < p) (hT : TabHyp p) : pl.TheoremUHyp a (ZMod p) :=
  fun _ hκ ha _ ht => coherent_all (net4p_all (by omega) hκ ha ht) hp hT

theorem lemmaX_4p_all (hp : 10 < p) (hT : TabHyp p) : pl.LemmaXHyp a (ZMod p) :=
  fun _ hκ ha _ _ ht => coherent_all (net4p_all (by omega) hκ ha ht) hp hT

/-- **Theorem A for order `4p`**, every prime `p > 10`, assuming the word table `TabHyp p`. -/
theorem theoremA_4p_all (hp : 10 < p) (hT : TabHyp p) (hM : pl.HypM a (ZMod p)) : False :=
  theoremA (p := p) (m := 4) (hn4p p) (by norm_num) (not_dvd4 (by omega)) hM (lemmaX_4p_all hp hT)

/-- **Theorem C for order `4p`**, every prime `p > 10`, assuming the word table `TabHyp p`. -/
theorem theoremC_4p_all (hp : 10 < p) (hT : TabHyp p) (hM : pl.HypMn1 a (ZMod p)) : False :=
  theoremC (p := p) (m := 4) (hn4p p) (by norm_num) (not_dvd4 (by omega)) hM (theoremU_4p_all hp hT)

end ProjectivePlane

end MC
