import MC.NetP
import MC.Tab7
import MC.Rank

/-!
# Theorem U, Lemma X, Theorems A and C for order 28 (`p = 7`)

Let `t j` be the non-constant relation of the 3-subnet without the class `κ j`. For distinct
`i, j, k, l` we look at the words `w(s, u) = t i + s t j + u t k` (the coordinate plane `δ_l = 0`).

* `A_k = {s : t i + s t j is not balanced on κ k}`, similarly `A_j`, `A_i`. By (R) these sets are
  closed under `(x, y, z) ↦ y z / x` (`closed`), so they are cosets of subgroups of `F_7^*`; by
  (F2) on the class `l` they are proper, hence of size `≤ 3` (`card_le3`).
* The congruence `∑_{s ∈ A} h_s(x + s y) ≡ (|A| − 1) m (mod 7)` (integrality of the pair counts)
  makes every `h_s` constant mod 7 for `|A| ≤ 2`, and affine mod 7 for `|A| = 3`
  (`fam_cmod`). For `|A| = 3` the autocorrelation of `h_s` is invariant under `F_7^*` (`flat`, by
  comparing the words `w(s, u)` and `w(s', (s'/s) u)`), and no affine non-constant `h` is flat.
* So the four components of `w(s, u)` (`s ∈ A_k`, `u ∈ A_j`) have multiplicities constant mod 7
  (the fourth by `fourth_const`), and `Tab7.tab7` applies: all concentrated, or all `3 + 7δ`.
  The congruence at `0` then forces `|A_k| = 1` and concentration: `w(s, u)` is a constant word.
* Two constant words from two coordinate planes give the coherent type.

No support patterns (Prop. 6.2), no LP (Prop. 3.3), no cross / parallel pair (§6.5), and the three
types of §6.1 are not distinguished.
-/

open Finset Module

namespace MC

lemma hn28 : (28 : ℕ) = 7 * 4 := rfl

/-! ## Algebra on `ZMod p` -/

section alg

variable {p : ℕ} [Fact p.Prime]

lemma two_dir {H1 H2 : ZMod p → ZMod p} {s1 s2 c : ZMod p} (hs : s1 ≠ s2)
    (h : ∀ x y, H1 (x + s1 * y) + H2 (x + s2 * y) = c) : ∀ u, H1 u = H1 0 := by
  have hd : s1 - s2 ≠ 0 := sub_ne_zero.2 hs
  have key : ∀ u, H1 u = c - H2 0 := by
    intro u
    have := h (-(s2 * (u / (s1 - s2)))) (u / (s1 - s2))
    have e1 : -(s2 * (u / (s1 - s2))) + s1 * (u / (s1 - s2)) = u := by field_simp; ring
    have e2 : -(s2 * (u / (s1 - s2))) + s2 * (u / (s1 - s2)) = 0 := by ring
    rw [e1, e2] at this
    linear_combination this
  intro u; rw [key u, key 0]

lemma three_dir {H1 H2 H3 : ZMod p → ZMod p} {s1 s2 s3 c : ZMod p} (h12 : s1 ≠ s2)
    (h13 : s1 ≠ s3) (h : ∀ x y, H1 (x + s1 * y) + H2 (x + s2 * y) + H3 (x + s3 * y) = c) :
    ∀ u w, H1 (u + w) - H1 u = H2 0 - H2 ((s2 - s3) * (w / (s1 - s3))) := by
  have d12 : s1 - s2 ≠ 0 := sub_ne_zero.2 h12
  have d13 : s1 - s3 ≠ 0 := sub_ne_zero.2 h13
  intro u w
  have A := h (-(s2 * (u / (s1 - s2)))) (u / (s1 - s2))
  have B := h (-(s2 * (u / (s1 - s2))) - s3 * (w / (s1 - s3))) (u / (s1 - s2) + w / (s1 - s3))
  have a1 : -(s2 * (u / (s1 - s2))) + s1 * (u / (s1 - s2)) = u := by field_simp; ring
  have a2 : -(s2 * (u / (s1 - s2))) + s2 * (u / (s1 - s2)) = 0 := by ring
  have b1 : -(s2 * (u / (s1 - s2))) - s3 * (w / (s1 - s3)) + s1 * (u / (s1 - s2) + w / (s1 - s3)) =
      u + w := by field_simp; ring
  have b2 : -(s2 * (u / (s1 - s2))) - s3 * (w / (s1 - s3)) + s2 * (u / (s1 - s2) + w / (s1 - s3)) =
      (s2 - s3) * (w / (s1 - s3)) := by ring
  have b3 : -(s2 * (u / (s1 - s2))) - s3 * (w / (s1 - s3)) + s3 * (u / (s1 - s2) + w / (s1 - s3)) =
      -(s2 * (u / (s1 - s2))) + s3 * (u / (s1 - s2)) := by ring
  rw [a1, a2] at A
  rw [b1, b2, b3] at B
  linear_combination B - A

lemma affine_of_diff {H : ZMod p → ZMod p} (h : ∀ u w, H (u + w) - H u = H w - H 0) :
    ∀ u, H u = H 0 + u * (H 1 - H 0) := by
  have : ∀ k : ℕ, H k = H 0 + k * (H 1 - H 0) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have := h k 1
      push_cast
      linear_combination this + ih
  intro u
  have := this u.val
  rwa [ZMod.natCast_zmod_val] at this

lemma affine_of_three {H1 H2 H3 : ZMod p → ZMod p} {s1 s2 s3 c : ZMod p} (h12 : s1 ≠ s2)
    (h13 : s1 ≠ s3) (h : ∀ x y, H1 (x + s1 * y) + H2 (x + s2 * y) + H3 (x + s3 * y) = c) :
    ∀ u, H1 u = H1 0 + u * (H1 1 - H1 0) := by
  apply affine_of_diff
  intro u w
  rw [three_dir h12 h13 h u w, ← three_dir h12 h13 h 0 w, zero_add]

lemma corr_neg (A : ZMod p → ℤ) (d : ZMod p) : CycP.corr A (-d) = CycP.corr A d := by
  unfold CycP.corr
  rw [← Equiv.sum_comp (Equiv.addRight d)]
  apply Finset.sum_congr rfl
  intro c _
  simp only [Equiv.coe_addRight]
  rw [add_neg_cancel_right, mul_comm]

lemma corr_scale (A : ZMod p → ℤ) {c : ZMod p} (hc : c ≠ 0) (d : ZMod p) :
    CycP.corr (fun u => A (c * u)) d = CycP.corr A (c * d) := by
  unfold CycP.corr
  rw [← Equiv.sum_comp (Equiv.mulLeft₀ c hc) (fun u => A u * A (u + c * d))]
  apply Finset.sum_congr rfl
  intro u _
  show A (c * u) * A (c * (u + d)) = A (c * u) * A (c * u + c * d)
  rw [mul_add]

end alg

/-! ## Finite facts about `F_7` -/

set_option maxRecDepth 100000 in
lemma coset7b : ∀ X : ZMod 7 → Bool, X 0 = false →
    (∀ x y z w : ZMod 7, X x = true → X y = true → X z = true → w * x = y * z → X w = true) →
    (Finset.univ.filter fun x => X x = true).card ≤ 5 →
      (Finset.univ.filter fun x => X x = true).card ≤ 3 := by
  decide +kernel

/-- A subset of `F_7^*` closed under `(x, y, z) ↦ y z / x` with at most 5 elements has at most 3
(it is a coset of a subgroup). -/
lemma coset7 (X : Finset (ZMod 7)) (h0 : (0 : ZMod 7) ∉ X)
    (hc : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, ∀ w : ZMod 7, w * x = y * z → w ∈ X) (h5 : X.card ≤ 5) :
    X.card ≤ 3 := by
  classical
  have e : (Finset.univ.filter fun x => decide (x ∈ X) = true) = X := by ext x; simp
  have := coset7b (fun x => decide (x ∈ X)) (by simpa using h0)
    (fun x y z w hx hy hz hw => by simp only [decide_eq_true_eq] at *; exact hc x hx y hy z hz w hw)
    (by rw [e]; exact h5)
  rwa [e] at this

lemma pow_cover7 : ∀ x d : ZMod 7, x ≠ 0 → x ≠ 1 → x ≠ -1 → d ≠ 0 →
    (List.range 6).any (fun j => decide (d = x ^ j) || decide (d = -x ^ j)) = true := by
  decide

lemma flat_of_inv7 (f : ZMod 7 → ℤ) {x : ZMod 7} (h0 : x ≠ 0) (h1 : x ≠ 1) (h2 : x ≠ -1)
    (hx : ∀ d, f (x * d) = f d) (hn : ∀ d, f (-d) = f d) (d : ZMod 7) (hd : d ≠ 0) :
    f d = f 1 := by
  have hp : ∀ j : ℕ, f (x ^ j) = f 1 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, mul_comm, hx, ih]
  have := pow_cover7 x d h0 h1 h2 hd
  simp only [List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this
  obtain ⟨j, -, h | h⟩ := this
  · rw [h, hp]
  · rw [h, hn, hp]

lemma val_sum7 : ∀ α β : ZMod 7, α ≠ 0 → ∑ u : ZMod 7, (α * u + β).val = 21 := by decide

lemma no_flat7 : ∀ α β u0 : ZMod 7, α ≠ 0 →
    ¬ (∀ d : ZMod 7, d ≠ 0 →
      Tab7.co (fun u => (((α * u + β).val + if u = u0 then 7 else 0 : ℕ) : ℤ)) d =
      Tab7.co (fun u => (((α * u + β).val + if u = u0 then 7 else 0 : ℕ) : ℤ)) 1) := by
  decide +kernel

/-- An `h ≥ 0` with sum 28 that is affine mod 7 and flat is constant mod 7. -/
lemma cmod_affine7 (h : ZMod 7 → ℕ) (hs : ∑ u, h u = 28) (α β : ZMod 7)
    (ha : ∀ u, (h u : ZMod 7) = α * u + β)
    (hf : ∀ d : ZMod 7, d ≠ 0 →
      CycP.corr (fun u => (h u : ℤ)) d = CycP.corr (fun u => (h u : ℤ)) 1) : α = 0 := by
  by_contra hα
  have hv : ∀ u, h u = (α * u + β).val + 7 * (h u / 7) := by
    intro u
    have : (α * u + β).val = h u % 7 := by rw [← ha u, ZMod.val_natCast]
    rw [this]; exact (Nat.mod_add_div _ _).symm
  have hG : ∑ u, h u / 7 = 1 := by
    have e := hs
    rw [Finset.sum_congr rfl (fun u _ => hv u), Finset.sum_add_distrib, val_sum7 α β hα,
      ← Finset.mul_sum] at e
    omega
  obtain ⟨u0, -, hu0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hG]; norm_num :
    ∑ u, h u / 7 ≠ 0)
  have le1 : h u0 / 7 ≤ 1 :=
    hG ▸ Finset.single_le_sum (f := fun u => h u / 7) (fun _ _ => Nat.zero_le _) (Finset.mem_univ u0)
  have hz : ∀ u, u ≠ u0 → h u / 7 = 0 := by
    intro u hu
    have := Finset.sum_le_sum_of_subset (f := fun u => h u / 7) (Finset.subset_univ {u, u0})
    rw [Finset.sum_pair hu, hG] at this
    omega
  have hh : (fun u => (h u : ℤ)) =
      fun u => (((α * u + β).val + if u = u0 then 7 else 0 : ℕ) : ℤ) := by
    funext u
    congr 1
    rw [hv u]
    by_cases e : u = u0
    · subst e; rw [if_pos rfl]; omega
    · rw [if_neg e, hz u e]
  apply no_flat7 α β u0 hα
  intro d hd
  have := hf d hd
  rw [hh, Tab7.co_eq, Tab7.co_eq] at this
  exact this

lemma mu_sum2 : ∀ x y : ZMod 7, (x = 0 ∨ x = 3) → (y = 0 ∨ y = 3) → x + y + 4 ≠ 2 * 4 := by
  decide

lemma mu_sum3 : ∀ x y z : ZMod 7, (x = 0 ∨ x = 3) → (y = 0 ∨ y = 3) → (z = 0 ∨ z = 3) →
    x + y + z + 4 ≠ 3 * 4 := by
  decide

lemma fin4_cases : ∀ i j k l q : Fin 4, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    q = i ∨ q = j ∨ q = k ∨ q = l := by decide

open scoped Classical

namespace ProjectivePlane

variable {P L : Type*} [Fintype P] [Fintype L]

section gen

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {pl : ProjectivePlane P L n} {a : L}

variable (pl a) in
/-- A 4-net with three special 3-subnets, those that contain the class `l`; nothing is assumed about `t l`
except that it is a relation of the net vanishing on the class `l` (it may be `0`). -/
structure Net4p (κ : Fin 4 → P) (t : Fin 4 → L → ZMod p) (l : Fin 4) : Prop where
  inj : Function.Injective κ
  ha : ∀ i, pl.inc (κ i) a
  mem : ∀ j, t j ∈ pl.rel a (ZMod p) {κ 0, κ 1, κ 2, κ 3}
  zero : ∀ i ℓ, pl.IsCls a (κ i) ℓ → t i ℓ = 0
  sum : ∀ j x, ¬ pl.inc x a → ∑ i, t j (pl.jn a x (κ i)) = 0
  bal : ∀ i j, i ≠ j → j ≠ l → pl.Balp a (κ i) (t j)

variable (pl a) in
/-- All components of `w` are constant. -/
def AllConstp (κ : Fin 4 → P) (w : L → ZMod p) : Prop := ∀ i, pl.ConstOn a (ZMod p) w (κ i)

/-- The word `∑ δ_j t_j`. -/
def wdp (t : Fin 4 → L → ZMod p) (δ : Fin 4 → ZMod p) : L → ZMod p := fun ℓ => ∑ j, δ j * t j ℓ

lemma wdp_eq (t : Fin 4 → L → ZMod p) (δ : Fin 4 → ZMod p) : wdp t δ = ∑ j, δ j • t j := by
  funext ℓ; simp [wdp, Finset.sum_apply]

variable (pl a) in
/-- The set of `s` with `f + s g` not balanced on the class `c`. -/
noncomputable def Aset (c : P) (f g : L → ZMod p) : Finset (ZMod p) :=
  univ.filter fun s => ¬ pl.Balp a c (fun ℓ => f ℓ + s * g ℓ)

lemma mem_Aset {c : P} {f g : L → ZMod p} {s : ZMod p} :
    s ∈ pl.Aset a c f g ↔ ¬ pl.Balp a c (fun ℓ => f ℓ + s * g ℓ) := by simp [Aset]

lemma ridge_mod {m : ℕ} (hn : n = p * m) {c : P} (hc : pl.inc c a) {f g : L → ZMod p}
    (hg : pl.Balp a c g) (x y : ZMod p) :
    ∑ s ∈ pl.Aset a c f g, (pl.cntp a c (fun ℓ => f ℓ + s * g ℓ) (x + s * y) : ZMod p) + m =
      (pl.Aset a c f g).card * m := by
  have h := ridge_bal hn hc hg (pl.Aset a c f g) (fun s hs => by
    rw [mem_Aset, not_not] at hs; exact hs) x y
  have h2 := congrArg (Nat.cast : ℕ → ZMod p) h
  push_cast at h2
  rw [CharP.cast_eq_zero (ZMod p) p, zero_mul, add_zero] at h2
  exact h2

lemma cmod_congr {c : P} {f g : L → ZMod p} (h : ∀ ℓ, pl.IsCls a c ℓ → g ℓ = f ℓ)
    (hf : pl.CMod a c f) : pl.CMod a c g := by
  intro u; rw [cntp_congr h, cntp_congr h]; exact hf u

lemma cmod_smul {c : P} {f g : L → ZMod p} {r : ZMod p} (hr : r ≠ 0)
    (h : ∀ ℓ, pl.IsCls a c ℓ → g ℓ = r * f ℓ) (hf : pl.CMod a c f) : pl.CMod a c g := by
  intro u; rw [cntp_smul hr h, cntp_smul hr h, mul_zero]; exact hf _

lemma const_of_cardp {c : P} (hc : pl.inc c a) {w : L → ZMod p} {z : ZMod p}
    (h : pl.cntp a c w z = n) : pl.ConstOn a (ZMod p) w c := by
  refine ⟨z, fun ℓ hℓ => ?_⟩
  have e : (pl.cls a c).filter (fun ℓ => w ℓ = z) = pl.cls a c :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by
      rw [card_cls hc]; exact le_of_eq h.symm)
  have := mem_cls.2 hℓ
  rw [← e] at this
  exact (Finset.mem_filter.1 this).2

lemma net4p_of (hn : 1 ≤ n) {κ : Fin 4 → P} (hκ : Function.Injective κ) (ha : ∀ i, pl.inc (κ i) a)
    {t : Fin 4 → L → ZMod p} {l : Fin 4} (hr : ∀ i, t i ∈ pl.rel a (ZMod p) (sub3 κ i))
    (ht : ∀ i, i ≠ l → t i ∉ pl.CC a (ZMod p)) : pl.Net4p a κ t l := by
  have d01 : κ 0 ≠ κ 1 := hκ.ne (by decide)
  have d02 : κ 0 ≠ κ 2 := hκ.ne (by decide)
  have d03 : κ 0 ≠ κ 3 := hκ.ne (by decide)
  have d12 : κ 1 ≠ κ 2 := hκ.ne (by decide)
  have d13 : κ 1 ≠ κ 3 := hκ.ne (by decide)
  have d23 : κ 2 ≠ κ 3 := hκ.ne (by decide)
  have r0 : t 0 ∈ pl.rel a (ZMod p) {κ 1, κ 2, κ 3} := hr 0
  have r1 : t 1 ∈ pl.rel a (ZMod p) {κ 0, κ 2, κ 3} := hr 1
  have r2 : t 2 ∈ pl.rel a (ZMod p) {κ 0, κ 1, κ 3} := hr 2
  have r3 : t 3 ∈ pl.rel a (ZMod p) {κ 0, κ 1, κ 2} := hr 3
  have hK : ∀ (K : Finset P), K ⊆ {κ 0, κ 1, κ 2, κ 3} → ∀ k ∈ K, pl.inc k a := by
    intro K hKs k hk
    have := hKs hk
    simp only [mem_insert, mem_singleton] at this
    rcases this with rfl | rfl | rfl | rfl <;> exact ha _
  have ht4 : ∀ i, t i ∈ pl.rel a (ZMod p) {κ 0, κ 1, κ 2, κ 3} := by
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
  have nc0 : 0 ≠ l → ∀ k, k = κ 1 ∨ k = κ 2 ∨ k = κ 3 → ¬ pl.ConstOn a (ZMod p) (t 0) k := fun hjl k hk h =>
    ht 0 hjl (three_mem_CC hn (ha 1) (ha 2) (ha 3) d12 d13 d23 r0 hk h)
  have nc1 : 1 ≠ l → ∀ k, k = κ 0 ∨ k = κ 2 ∨ k = κ 3 → ¬ pl.ConstOn a (ZMod p) (t 1) k := fun hjl k hk h =>
    ht 1 hjl (three_mem_CC hn (ha 0) (ha 2) (ha 3) d02 d03 d23 r1 hk h)
  have nc2 : 2 ≠ l → ∀ k, k = κ 0 ∨ k = κ 1 ∨ k = κ 3 → ¬ pl.ConstOn a (ZMod p) (t 2) k := fun hjl k hk h =>
    ht 2 hjl (three_mem_CC hn (ha 0) (ha 1) (ha 3) d01 d03 d13 r2 hk h)
  have nc3 : 3 ≠ l → ∀ k, k = κ 0 ∨ k = κ 1 ∨ k = κ 2 → ¬ pl.ConstOn a (ZMod p) (t 3) k := fun hjl k hk h =>
    ht 3 hjl (three_mem_CC hn (ha 0) (ha 1) (ha 2) d01 d02 d12 r3 hk h)
  have hnc : ∀ i j : Fin 4, i ≠ j → j ≠ l → ¬ pl.ConstOn a (ZMod p) (t j) (κ i) := by
    intro i j hij hjl
    fin_cases j
    · exact nc0 hjl _ (by fin_cases i <;> first | exact absurd rfl hij | simp)
    · exact nc1 hjl _ (by fin_cases i <;> first | exact absurd rfl hij | simp)
    · exact nc2 hjl _ (by fin_cases i <;> first | exact absurd rfl hij | simp)
    · exact nc3 hjl _ (by fin_cases i <;> first | exact absurd rfl hij | simp)
  have hs : ∀ j x, ¬ pl.inc x a → ∑ i, t j (pl.jn a x (κ i)) = 0 := by
    intro j x hx
    have := rel_sum (hK _ (fun _ h => h)) (ht4 j) hx
    rw [Finset.sum_insert (by simp [d01, d02, d03]), Finset.sum_insert (by simp [d12, d13]),
      Finset.sum_insert (by simp [d23]), Finset.sum_singleton] at this
    rw [Fin.sum_univ_four]
    linear_combination this
  refine ⟨hκ, ha, ht4, hz, hs, fun i j hij hjl => ?_⟩
  -- two further classes `u, v`
  have two : ∀ i j : Fin 4, i ≠ j → ∃ u v, u ≠ v ∧ u ≠ i ∧ u ≠ j ∧ v ≠ i ∧ v ≠ j := by decide
  obtain ⟨u, v, huv, hui, huj, hvi, hvj⟩ := two i j hij
  refine balp_of_rel (ha u) (ha v) (ha i) (hκ.ne huv) (hκ.ne hui) hn (fun x hx => ?_) (hnc u j huj hjl)
  have := hs j x hx
  rw [sum4p u v i j huv hui huj hvi hvj hij, hz j _ (isCls_jn hx (ha j)), add_zero] at this
  exact this

/-- Four special 3-subnets: `Net4p` holds for every choice of the common class `l`. -/
lemma net4p_all (hn : 1 ≤ n) {κ : Fin 4 → P} (hκ : Function.Injective κ) (ha : ∀ i, pl.inc (κ i) a)
    {t : Fin 4 → L → ZMod p}
    (ht : ∀ i, t i ∈ pl.rel a (ZMod p) (sub3 κ i) ∧ t i ∉ pl.CC a (ZMod p)) (l : Fin 4) :
    pl.Net4p a κ t l :=
  net4p_of hn hκ ha (fun i => (ht i).1) (fun i _ => (ht i).2)

section net

variable {κ : Fin 4 → P} {t : Fin 4 → L → ZMod p} {l : Fin 4} (N : pl.Net4p a κ t l)

include N

lemma wdp_mem (δ : Fin 4 → ZMod p) : wdp t δ ∈ pl.rel a (ZMod p) {κ 0, κ 1, κ 2, κ 3} := by
  rw [wdp_eq]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (N.mem j)

lemma coh_of_twop {d e : Fin 4 → ZMod p} (hm : d 0 * e 1 - d 1 * e 0 ≠ 0) (hd : pl.AllConstp a κ (wdp t d))
    (he : pl.AllConstp a κ (wdp t e)) : pl.CoherentType a (ZMod p) t := by
  have hK : ∀ k ∈ ({κ 0, κ 1, κ 2, κ 3} : Finset P), pl.inc k a := by
    intro k hk
    simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> exact N.ha _
  have cc : ∀ δ : Fin 4 → ZMod p, pl.AllConstp a κ (wdp t δ) → wdp t δ ∈ pl.CC a (ZMod p) := by
    intro δ h
    apply mem_CC_of_constOn hK (wdp_mem N δ)
    intro k hk
    simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> exact h _
  set q := (pl.CC a (ZMod p)).mkQ with hq
  set Φ : (Fin 4 → ZMod p) →ₗ[ZMod p] ((L → ZMod p) ⧸ pl.CC a (ZMod p)) :=
    Fintype.linearCombination (ZMod p) (fun i => q (t i)) with hΦ
  have ker : ∀ δ : Fin 4 → ZMod p, pl.AllConstp a κ (wdp t δ) → δ ∈ LinearMap.ker Φ := by
    intro δ h
    rw [LinearMap.mem_ker, hΦ, Fintype.linearCombination_apply]
    have : q (wdp t δ) = 0 := (Submodule.Quotient.mk_eq_zero _).2 (cc δ h)
    rw [wdp_eq, map_sum] at this
    simpa only [map_smul] using this
  have hli : LinearIndependent (ZMod p) ![(⟨d, ker d hd⟩ : LinearMap.ker Φ), ⟨e, ker e he⟩] := by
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
  have h2 : 2 ≤ finrank (ZMod p) (LinearMap.ker Φ) := by
    simpa using hli.fintype_card_le_finrank
  have h4 := LinearMap.finrank_range_add_finrank_ker Φ
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h4
  have hr : LinearMap.range Φ = Submodule.span (ZMod p) (Set.range fun i => q (t i)) :=
    Fintype.range_linearCombination _ _
  show finrank (ZMod p) (Submodule.span (ZMod p) (Set.range fun i => q (t i))) ≤ 2
  rw [← hr]; omega

end net

end gen

/-! ## Order 28 -/

/-- Four distinct indices. -/
def Dist (i j k l : Fin 4) : Prop := i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l

lemma Dist.il {i j k l : Fin 4} (D : Dist i j k l) : i ≠ l := D.2.2.1
lemma Dist.jl {i j k l : Fin 4} (D : Dist i j k l) : j ≠ l := D.2.2.2.2.1
lemma Dist.kl {i j k l : Fin 4} (D : Dist i j k l) : k ≠ l := D.2.2.2.2.2

/-- `x ≠ l` from a `Dist` or a hypothesis. -/
syntax "nel" : tactic
macro_rules | `(tactic| nel) => `(tactic| assumption)
macro_rules | `(tactic| nel) => `(tactic| (apply Dist.il; assumption))
macro_rules | `(tactic| nel) => `(tactic| (apply Dist.jl; assumption))
macro_rules | `(tactic| nel) => `(tactic| (apply Dist.kl; assumption))

/-- The word `t i + s t j + u t k`. -/
def w3 {p : ℕ} (t : Fin 4 → L → ZMod p) (i j k : Fin 4) (s u : ZMod p) : L → ZMod p :=
  fun ℓ => t i ℓ + s * t j ℓ + u * t k ℓ

section n28

variable {pl : ProjectivePlane P L 28} {a : L} {κ : Fin 4 → P} {t : Fin 4 → L → ZMod 7} {l : Fin 4}
  (N : pl.Net4p a κ t l)

include N

lemma w3_sum (i j k : Fin 4) (s u : ZMod 7) (x : P) (hx : ¬ pl.inc x a) :
    ∑ q, w3 t i j k s u (pl.jn a x (κ q)) = 0 := by
  simp only [w3, Finset.sum_add_distrib, ← Finset.mul_sum, N.sum _ x hx, mul_zero, add_zero]

variable {i j k : Fin 4}

lemma on_k (s u : ZMod 7) {ℓ : L} (h : pl.IsCls a (κ k) ℓ) :
    w3 t i j k s u ℓ = t i ℓ + s * t j ℓ := by
  simp only [w3, N.zero k ℓ h, mul_zero, add_zero]

lemma on_j (D : Dist i j k l) (s u : ZMod 7) {ℓ : L} (h : pl.IsCls a (κ j) ℓ) :
    w3 t i j k s u ℓ = t i ℓ + u * t k ℓ := by
  simp only [w3, N.zero j ℓ h, mul_zero, add_zero]

lemma on_i {s : ZMod 7} (hs : s ≠ 0) (u : ZMod 7) {ℓ : L} (h : pl.IsCls a (κ i) ℓ) :
    w3 t i j k s u ℓ = s * (t j ℓ + u / s * t k ℓ) := by
  simp only [w3, N.zero i ℓ h, zero_add]
  field_simp

lemma zero_notin {c x : Fin 4} (y : Fin 4) (h : c ≠ x) (hl : x ≠ l) :
    (0 : ZMod 7) ∉ pl.Aset a (κ c) (t x) (t y) := by
  rw [mem_Aset, not_not, balp_congr (fun ℓ _ => by ring : ∀ ℓ, pl.IsCls a (κ c) ℓ →
    t x ℓ + 0 * t y ℓ = t x ℓ)]
  exact N.bal c x h hl

lemma aset_nonempty {c x y : Fin 4} (h : c ≠ y) (hl : y ≠ l) : (pl.Aset a (κ c) (t x) (t y)).Nonempty := by
  obtain ⟨s, hs⟩ := rule_F2p (f := t x) hn28 (by norm_num) (N.ha c) (N.bal c y h hl)
  exact ⟨s, mem_Aset.2 hs⟩

lemma nbk (s u : ZMod 7) :
    ¬ pl.Balp a (κ k) (w3 t i j k s u) ↔ s ∈ pl.Aset a (κ k) (t i) (t j) := by
  rw [mem_Aset]; exact not_congr (balp_congr (fun ℓ h => on_k N s u h))

lemma nbj (D : Dist i j k l) (s u : ZMod 7) :
    ¬ pl.Balp a (κ j) (w3 t i j k s u) ↔ u ∈ pl.Aset a (κ j) (t i) (t k) := by
  rw [mem_Aset]; exact not_congr (balp_congr (fun ℓ h => on_j N D s u h))

lemma nbi {s : ZMod 7} (hs : s ≠ 0) (u : ZMod 7) :
    ¬ pl.Balp a (κ i) (w3 t i j k s u) ↔ u / s ∈ pl.Aset a (κ i) (t j) (t k) := by
  rw [mem_Aset]; exact not_congr (balp_smul_iff hs (fun ℓ h => on_i N hs u h))

lemma all_nb (s u : ZMod 7) {c1 c2 : Fin 4} (hc : c1 ≠ c2)
    (h1 : ¬ pl.Balp a (κ c1) (w3 t i j k s u)) (h2 : ¬ pl.Balp a (κ c2) (w3 t i j k s u))
    (q : Fin 4) : ¬ pl.Balp a (κ q) (w3 t i j k s u) :=
  rule_Rp N.inj N.ha (w3_sum N i j k s u) hc h1 h2 q

lemma C1 (D : Dist i j k l) {s u : ZMod 7} (hs : s ∈ pl.Aset a (κ k) (t i) (t j))
    (hu : u ∈ pl.Aset a (κ j) (t i) (t k)) : u / s ∈ pl.Aset a (κ i) (t j) (t k) := by
  have s0 : s ≠ 0 := fun h => zero_notin N (t := t) j (Ne.symm D.2.1) (by nel) (h ▸ hs)
  exact (nbi N s0 u).1 (all_nb N s u (Ne.symm D.2.2.2.1) ((nbk N s u).2 hs) ((nbj N D s u).2 hu) i)

lemma C2 (D : Dist i j k l) {s r : ZMod 7} (hs : s ∈ pl.Aset a (κ k) (t i) (t j))
    (hr : r ∈ pl.Aset a (κ i) (t j) (t k)) : s * r ∈ pl.Aset a (κ j) (t i) (t k) := by
  have s0 : s ≠ 0 := fun h => zero_notin N (t := t) j (Ne.symm D.2.1) (by nel) (h ▸ hs)
  have e : s * r / s = r := by field_simp
  exact (nbj N D s (s * r)).1 (all_nb N s (s * r) (Ne.symm D.2.1) ((nbk N s _).2 hs)
    ((nbi N s0 _).2 (by rw [e]; exact hr)) j)

lemma C3 (D : Dist i j k l) {u r : ZMod 7} (hu : u ∈ pl.Aset a (κ j) (t i) (t k))
    (hr : r ∈ pl.Aset a (κ i) (t j) (t k)) : u / r ∈ pl.Aset a (κ k) (t i) (t j) := by
  have u0 : u ≠ 0 := fun h => zero_notin N (t := t) k (Ne.symm D.1) (by nel) (h ▸ hu)
  have r0 : r ≠ 0 := fun h => zero_notin N (t := t) k D.1 (by nel) (h ▸ hr)
  have s0 : u / r ≠ 0 := div_ne_zero u0 r0
  have e : u / (u / r) = r := by field_simp
  exact (nbk N _ u).1 (all_nb N (u / r) u (Ne.symm D.1) ((nbj N D _ u).2 hu)
    ((nbi N s0 u).2 (by rw [e]; exact hr)) k)

lemma closed (D : Dist i j k l) : ∀ x ∈ pl.Aset a (κ k) (t i) (t j),
    ∀ y ∈ pl.Aset a (κ k) (t i) (t j), ∀ z ∈ pl.Aset a (κ k) (t i) (t j), ∀ w : ZMod 7,
      w * x = y * z → w ∈ pl.Aset a (κ k) (t i) (t j) := by
  intro x hx y hy z hz w hw
  obtain ⟨t0, ht0⟩ := aset_nonempty N (t := t) (x := i) (y := k) (c := j) D.2.2.2.1 (by nel)
  have x0 : x ≠ 0 := fun h => zero_notin N (t := t) j (Ne.symm D.2.1) (by nel) (h ▸ hx)
  have z0 : z ≠ 0 := fun h => zero_notin N (t := t) j (Ne.symm D.2.1) (by nel) (h ▸ hz)
  have t00 : t0 ≠ 0 := fun h => zero_notin N (t := t) k (Ne.symm D.1) (by nel) (h ▸ ht0)
  have h1 := C1 N D hx ht0
  have h2 := C2 N D hy h1
  have h3 := C1 N D hz ht0
  have h4 := C3 N D h2 h3
  have e1 : w = y * z / x := by rw [eq_div_iff x0]; exact hw
  have e2 : y * (t0 / x) / (t0 / z) = y * z / x := by field_simp
  rw [e1, ← e2]; exact h4

lemma card_le3 (D : Dist i j k l) : (pl.Aset a (κ k) (t i) (t j)).card ≤ 3 := by
  obtain ⟨s0, hs0⟩ := rule_F2p (f := t i) hn28 (by norm_num) (N.ha l) (N.bal l j D.2.2.2.2.1.symm (by nel))
  have n0 : s0 ≠ 0 := by
    rintro rfl
    apply hs0
    rw [balp_congr (fun ℓ _ => by ring : ∀ ℓ, pl.IsCls a (κ l) ℓ → t i ℓ + 0 * t j ℓ = t i ℓ)]
    exact N.bal l i D.2.2.1.symm (by nel)
  have nm : s0 ∉ pl.Aset a (κ k) (t i) (t j) := by
    intro h
    have hl : ¬ pl.Balp a (κ l) (w3 t i j k s0 0) := by
      rwa [balp_congr (fun ℓ _ => by simp [w3] : ∀ ℓ, pl.IsCls a (κ l) ℓ →
        w3 t i j k s0 0 ℓ = t i ℓ + s0 * t j ℓ)]
    have := all_nb N s0 0 D.2.2.2.2.2 ((nbk N s0 0).2 h) hl i
    rw [nbi N n0, zero_div] at this
    exact zero_notin N (t := t) k D.1 (by nel) this
  apply coset7 _ (zero_notin N j (Ne.symm D.2.1) (by nel)) (closed N D)
  have sub : pl.Aset a (κ k) (t i) (t j) ⊆ (univ.erase 0).erase s0 := by
    intro x hx
    rw [Finset.mem_erase, Finset.mem_erase]
    exact ⟨fun h => nm (h ▸ hx), fun h => zero_notin N j (Ne.symm D.2.1) (by nel) (h ▸ hx),
      Finset.mem_univ _⟩
  have := Finset.card_le_card sub
  rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨n0, Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card] at this
  omega

omit N in
lemma fam_cmod {c : P} (hc : pl.inc c a) {f g : L → ZMod 7} (hg : pl.Balp a c g)
    (hA : (pl.Aset a c f g).card ≤ 3)
    (hflat : (pl.Aset a c f g).card = 3 → ∀ s ∈ pl.Aset a c f g, ∀ d : ZMod 7, d ≠ 0 →
      CycP.corr (pl.cz a c (fun ℓ => f ℓ + s * g ℓ)) d =
        CycP.corr (pl.cz a c (fun ℓ => f ℓ + s * g ℓ)) 1)
    {s : ZMod 7} (hs : s ∈ pl.Aset a c f g) : pl.CMod a c (fun ℓ => f ℓ + s * g ℓ) := by
  obtain ⟨H, hH⟩ : ∃ H : ZMod 7 → ZMod 7 → ZMod 7,
      H = fun r u => (pl.cntp a c (fun ℓ => f ℓ + r * g ℓ) u : ZMod 7) := ⟨_, rfl⟩
  have R : ∀ x y, ∑ r ∈ pl.Aset a c f g, H r (x + r * y) + 4 = (pl.Aset a c f g).card * 4 := by
    intro x y
    have := ridge_mod hn28 hc hg (f := f) x y
    rw [hH]
    push_cast at this
    exact this
  have goal : ∀ u, H s u = H s 0 → (pl.cntp a c (fun ℓ => f ℓ + s * g ℓ) u : ZMod 7) =
      pl.cntp a c (fun ℓ => f ℓ + s * g ℓ) 0 := by
    intro u h; rw [hH] at h; exact h
  have aff : ∀ {r1 r2 r3 : ZMod 7}, r1 ≠ r2 → r1 ≠ r3 → (pl.Aset a c f g).card = 3 →
      r1 ∈ pl.Aset a c f g →
      (∀ x y, H r1 (x + r1 * y) + H r2 (x + r2 * y) + H r3 (x + r3 * y) = 3 * 4 - 4) →
      ∀ u, H r1 u = H r1 0 := by
    intro r1 r2 r3 h12 h13 h3 hr1 hR u
    have A := affine_of_three h12 h13 hR
    have z := cmod_affine7 (pl.cntp a c (fun ℓ => f ℓ + r1 * g ℓ)) (cntp_sum hc _)
      (H r1 1 - H r1 0) (H r1 0) (fun u => by rw [add_comm, mul_comm, ← A u, hH])
      (hflat h3 r1 hr1)
    rw [A u, z, mul_zero, add_zero]
  have hpos : 0 < (pl.Aset a c f g).card := Finset.card_pos.2 ⟨s, hs⟩
  intro u
  apply goal
  rcases (by omega : (pl.Aset a c f g).card = 1 ∨ (pl.Aset a c f g).card = 2 ∨
      (pl.Aset a c f g).card = 3) with h1 | h2 | h3
  · obtain ⟨s1, e⟩ := Finset.card_eq_one.1 h1
    have a1 := R u 0
    have a2 := R 0 0
    rw [h1, e, Finset.sum_singleton] at a1 a2
    rw [e, Finset.mem_singleton] at hs
    subst hs
    simp only [mul_zero, add_zero] at a1 a2
    linear_combination a1 - a2
  · obtain ⟨s1, s2, hne, e⟩ := Finset.card_eq_two.1 h2
    have R2 : ∀ x y, H s1 (x + s1 * y) + H s2 (x + s2 * y) = 2 * 4 - 4 := by
      intro x y
      have := R x y
      rw [h2, e, Finset.sum_pair hne] at this
      push_cast at this
      linear_combination this
    rw [e, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact two_dir hne R2 u
    · exact two_dir (Ne.symm hne) (fun x y => by rw [add_comm]; exact R2 x y) u
  · obtain ⟨s1, s2, s3, h12, h13, h23, e⟩ := Finset.card_eq_three.1 h3
    have R3 : ∀ x y, H s1 (x + s1 * y) + H s2 (x + s2 * y) + H s3 (x + s3 * y) = 3 * 4 - 4 := by
      intro x y
      have := R x y
      rw [h3, e, Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
        Finset.sum_singleton] at this
      push_cast at this
      linear_combination this
    have hs' := hs
    rw [e, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hs'
    rcases hs' with rfl | rfl | rfl
    · exact aff h12 h13 h3 hs R3 u
    · exact aff (Ne.symm h12) h23 h3 hs (fun x y => by linear_combination R3 x y) u
    · exact aff (Ne.symm h13) (Ne.symm h23) h3 hs (fun x y => by linear_combination R3 x y) u

lemma cz_k (s u : ZMod 7) :
    pl.cz a (κ k) (w3 t i j k s u) = pl.cz a (κ k) (fun ℓ => t i ℓ + s * t j ℓ) := by
  funext z; unfold cz; rw [cntp_congr (fun ℓ h => on_k N s u h)]

lemma cz_j (D : Dist i j k l) (s u : ZMod 7) :
    pl.cz a (κ j) (w3 t i j k s u) = pl.cz a (κ j) (fun ℓ => t i ℓ + u * t k ℓ) := by
  funext z; unfold cz; rw [cntp_congr (fun ℓ h => on_j N D s u h)]

lemma nb_all (D : Dist i j k l) {s u : ZMod 7} (hs : s ∈ pl.Aset a (κ k) (t i) (t j))
    (hu : u ∈ pl.Aset a (κ j) (t i) (t k)) (q : Fin 4) : ¬ pl.Balp a (κ q) (w3 t i j k s u) :=
  all_nb N s u D.2.2.2.1.symm ((nbk N s u).2 hs) ((nbj N D s u).2 hu) q

lemma homo3 (D : Dist i j k l) {s u : ZMod 7} (hs : s ∈ pl.Aset a (κ k) (t i) (t j))
    (hu : u ∈ pl.Aset a (κ j) (t i) (t k)) (q1 q2 : Fin 4) (d : ZMod 7) :
    CycP.corr (pl.cz a (κ q1) (w3 t i j k s u)) d - CycP.corr (pl.cz a (κ q1) (w3 t i j k s u)) 0 =
      CycP.corr (pl.cz a (κ q2) (w3 t i j k s u)) d -
        CycP.corr (pl.cz a (κ q2) (w3 t i j k s u)) 0 :=
  homo_word N.inj N.ha (w3_sum N i j k s u) (nb_all N D hs hu) q1 q2 d

lemma flat (D : Dist i j k l) (h3 : (pl.Aset a (κ k) (t i) (t j)).card = 3) {s : ZMod 7}
    (hs : s ∈ pl.Aset a (κ k) (t i) (t j)) (d : ZMod 7) (hd : d ≠ 0) :
    CycP.corr (pl.cz a (κ k) (fun ℓ => t i ℓ + s * t j ℓ)) d =
      CycP.corr (pl.cz a (κ k) (fun ℓ => t i ℓ + s * t j ℓ)) 1 := by
  obtain ⟨t0, ht0⟩ := aset_nonempty N (t := t) (x := i) (y := k) (c := j) D.2.2.2.1 (by nel)
  set Ak := pl.Aset a (κ k) (t i) (t j) with hAk
  have nz : ∀ r ∈ Ak, r ≠ 0 := fun r hr h => zero_notin N (t := t) j (Ne.symm D.2.1) (by nel) (h ▸ hr)
  set F : ZMod 7 → ZMod 7 → ℤ := fun r d =>
    CycP.corr (pl.cz a (κ k) (fun ℓ => t i ℓ + r * t j ℓ)) d -
      CycP.corr (pl.cz a (κ k) (fun ℓ => t i ℓ + r * t j ℓ)) 0 with hF
  -- (a) all `h_r`, `r ∈ A_k`, are homometric
  have stepa : ∀ r ∈ Ak, ∀ d, F r d = F s d := by
    intro r hr d
    have e1 := homo3 N D hr ht0 k j d
    have e2 := homo3 N D hs ht0 k j d
    rw [cz_k N, cz_j N D] at e1 e2
    simp only [hF]
    linarith
  -- (b) scaling
  have stepb : ∀ r ∈ Ak, ∀ d, F s d = F s (s / r * d) := by
    intro r hr d
    have s0 := nz s hs
    have r0 := nz r hr
    have hu' : r * (t0 / s) ∈ pl.Aset a (κ j) (t i) (t k) := C2 N D hr (C1 N D hs ht0)
    have lam0 : r / s ≠ 0 := div_ne_zero r0 s0
    have sc : pl.cz a (κ i) (w3 t i j k r (r * (t0 / s))) =
        fun z => pl.cz a (κ i) (w3 t i j k s t0) ((r / s)⁻¹ * z) := by
      funext z
      unfold cz
      rw [cntp_smul (f := w3 t i j k s t0) lam0 (fun ℓ h => by simp only [w3, N.zero i ℓ h]; field_simp; ring)]
    have e1 := homo3 N D hr hu' i k d
    have e2 := homo3 N D hs ht0 i k (s / r * d)
    rw [sc, corr_scale _ (inv_ne_zero lam0), corr_scale _ (inv_ne_zero lam0), mul_zero,
      inv_div, cz_k N] at e1
    rw [cz_k N] at e2
    have := stepa r hr d
    simp only [hF] at this ⊢
    linarith
  -- (c) an element `r ∉ {s, −s}`
  obtain ⟨r, hr, h1, h2⟩ : ∃ r ∈ Ak, r ≠ s ∧ r ≠ -s := by
    by_contra hc
    push_neg at hc
    have sub : Ak ⊆ {s, -s} := fun r hr => by
      rw [Finset.mem_insert, Finset.mem_singleton]
      by_cases e : r = s
      · exact Or.inl e
      · exact Or.inr (hc r hr e)
    have := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
    rw [Finset.card_singleton] at this
    omega
  have s0 := nz s hs
  have r0 := nz r hr
  have x0 : s / r ≠ 0 := div_ne_zero s0 r0
  have x1 : s / r ≠ 1 := fun h => h1 ((div_eq_one_iff_eq r0).1 h).symm
  have x2 : s / r ≠ -1 := fun h => h2 (by
    have := (div_eq_iff r0).1 h
    linear_combination this)
  have fl := flat_of_inv7 (F s) x0 x1 x2 (fun d => (stepb r hr d).symm)
    (fun d => by simp only [hF, corr_neg]) d hd
  simp only [hF] at fl
  linarith

/-- The word `w(s, u)` of `T`: its four components have multiplicities constant mod 7, and
`Tab7.tab7` applies. -/
lemma tab_word (D : Dist i j k l) {s u : ZMod 7} (hs : s ∈ pl.Aset a (κ k) (t i) (t j))
    (hu : u ∈ pl.Aset a (κ j) (t i) (t k)) :
    (∀ q, ∃ z, pl.cntp a (κ q) (w3 t i j k s u) z = 28) ∨
      (∀ q z, (pl.cntp a (κ q) (w3 t i j k s u) z : ZMod 7) = 3) := by
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := D
  have Dj : Dist i k j l := ⟨d2, d1, d3, d4.symm, d6, d5⟩
  have Di : Dist j k i l := ⟨d4, d1.symm, d5, d2.symm, d6, d3⟩
  have D' : Dist i j k l := ⟨d1, d2, d3, d4, d5, d6⟩
  have fam : ∀ {x y z : Fin 4}, Dist x y z l → ∀ r ∈ pl.Aset a (κ z) (t x) (t y),
      pl.CMod a (κ z) (fun ℓ => t x ℓ + r * t y ℓ) := fun {x y z} E r hr =>
    fam_cmod (N.ha z) (N.bal z y E.2.2.2.1.symm (by nel)) (card_le3 N E)
      (fun h3 r hr d hd => flat N E h3 hr d hd) hr
  have s0 : s ≠ 0 := fun h => zero_notin N (t := t) j d2.symm (by nel) (h ▸ hs)
  have ck : pl.CMod a (κ k) (w3 t i j k s u) := cmod_congr (fun ℓ h => on_k N s u h) (fam D' s hs)
  have cj : pl.CMod a (κ j) (w3 t i j k s u) :=
    cmod_congr (fun ℓ h => on_j N D' s u h) (fam Dj u hu)
  have ci : pl.CMod a (κ i) (w3 t i j k s u) :=
    cmod_smul s0 (fun ℓ h => on_i N s0 u h) (fam Di (u / s) (C1 N D' hs hu))
  have cl : pl.CMod a (κ l) (w3 t i j k s u) :=
    fourth_const hn28 (by norm_num) N.inj N.ha (w3_sum N i j k s u) d1 d2 d3 d4 d5 d6
      ((nbk N s u).2 hs) ci cj ck
  have cq : ∀ q, pl.CMod a (κ q) (w3 t i j k s u) := by
    intro q
    rcases fin4_cases i j k l q d1 d2 d3 d4 d5 d6 with rfl | rfl | rfl | rfl <;> assumption
  have hf : ∀ q, Tab7.Form (pl.cz a (κ q) (w3 t i j k s u)) := by
    intro q
    obtain ⟨μ, G, hG, hs⟩ := cmod_form' hn28 (N.ha q) (cq q)
    exact ⟨μ, G, fun z => by simp only [cz, hG]; push_cast; ring, hs⟩
  rcases Tab7.tab7 (fun q => pl.cz a (κ q) (w3 t i j k s u)) hf
      (fun q h => nb_all N D' hs hu q (balp_iff.2 h))
      (fun _ _ _ _ h1 h2 h3 h4 h5 h6 z => pairingp N.inj N.ha (w3_sum N i j k s u) h1 h2 h3 h4 h5 h6 z)
      (fun r b v hv => by
        have := moment N.inj N.ha (w3_sum N i j k s u) r b v hv
        simpa only [Nat.cast_ofNat] using this) with h | h
  · left
    intro q
    obtain ⟨z, hz⟩ := h q
    exact ⟨z, by unfold cz at hz; exact_mod_cast hz⟩
  · right
    intro q z
    have := h q z
    unfold cz at this
    simpa only [Int.cast_natCast] using this

omit N in
lemma cnt0_of_28 {c : P} (hc : pl.inc c a) {w : L → ZMod 7} {z : ZMod 7}
    (h : pl.cntp a c w z = 28) (y : ZMod 7) : (pl.cntp a c w y : ZMod 7) = 0 := by
  by_cases e : y = z
  · rw [e, h]; decide
  · have s := cntp_sum hc w
    have := Finset.sum_le_sum_of_subset (f := fun u => pl.cntp a c w u) (Finset.subset_univ {y, z})
    rw [Finset.sum_pair e, s, h] at this
    have : pl.cntp a c w y = 0 := by omega
    rw [this, Nat.cast_zero]

/-- In the coordinate plane `δ_l = 0` there is a constant word `t i + s t j + u t k`. -/
lemma const_word (D : Dist i j k l) :
    ∃ s u : ZMod 7, s ≠ 0 ∧ u ≠ 0 ∧ pl.AllConstp a κ (w3 t i j k s u) := by
  obtain ⟨s, hs⟩ := aset_nonempty N (t := t) (x := i) (y := j) (c := k) D.2.2.2.1.symm (by nel)
  obtain ⟨u, hu⟩ := aset_nonempty N (t := t) (x := i) (y := k) (c := j) D.2.2.2.1 (by nel)
  set Ak := pl.Aset a (κ k) (t i) (t j) with hAk
  have val : ∀ r ∈ Ak, (pl.cntp a (κ k) (fun ℓ => t i ℓ + r * t j ℓ) 0 : ZMod 7) = 0 ∨
      (pl.cntp a (κ k) (fun ℓ => t i ℓ + r * t j ℓ) 0 : ZMod 7) = 3 := by
    intro r hr
    rw [← cntp_congr (fun ℓ h => on_k N r u h)]
    rcases tab_word N D hr hu with h | h
    · obtain ⟨z, hz⟩ := h k
      exact Or.inl (cnt0_of_28 (N.ha k) hz 0)
    · exact Or.inr (h k 0)
  have R0 := ridge_mod hn28 (N.ha k) (N.bal k j D.2.2.2.1.symm (by nel)) (f := t i) 0 0
  simp only [mul_zero, add_zero] at R0
  push_cast at R0
  have H0 : (pl.cntp a (κ k) (fun ℓ => t i ℓ + s * t j ℓ) 0 : ZMod 7) = 0 := by
    have hpos : 0 < Ak.card := Finset.card_pos.2 ⟨s, hs⟩
    have hle : Ak.card ≤ 3 := card_le3 N D
    rcases (by omega : Ak.card = 1 ∨ Ak.card = 2 ∨ Ak.card = 3) with h1 | h2 | h3
    · obtain ⟨s1, e⟩ := Finset.card_eq_one.1 h1
      rw [← hAk, h1, e, Finset.sum_singleton] at R0
      rw [e, Finset.mem_singleton] at hs
      subst hs
      linear_combination R0
    · exfalso
      obtain ⟨s1, s2, hne, e⟩ := Finset.card_eq_two.1 h2
      have v1 := val s1 (by rw [e]; simp)
      have v2 := val s2 (by rw [e]; simp)
      rw [← hAk, h2, e, Finset.sum_pair hne] at R0
      exact mu_sum2 _ _ v1 v2 (by push_cast at R0; exact R0)
    · exfalso
      obtain ⟨s1, s2, s3, h12, h13, h23, e⟩ := Finset.card_eq_three.1 h3
      have v1 := val s1 (by rw [e]; simp)
      have v2 := val s2 (by rw [e]; simp)
      have v3 := val s3 (by rw [e]; simp)
      rw [← hAk, h3, e, Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
        Finset.sum_singleton] at R0
      exact mu_sum3 _ _ _ v1 v2 v3 (by push_cast at R0; linear_combination R0)
  refine ⟨s, u, fun h => zero_notin N (t := t) j D.2.1.symm (by nel) (h ▸ hs),
    fun h => zero_notin N (t := t) k D.1.symm (by nel) (h ▸ hu), ?_⟩
  rcases tab_word N D hs hu with h | h
  · intro q
    obtain ⟨z, hz⟩ := h q
    exact const_of_cardp (N.ha q) hz
  · exfalso
    have := h k 0
    rw [cntp_congr (fun ℓ h => on_k N s u h), H0] at this
    exact absurd this (by decide)

end n28

variable {pl : ProjectivePlane P L 28} {a : L}

theorem coherent_28 {κ : Fin 4 → P} {t : Fin 4 → L → ZMod 7}
    (N : ∀ l, pl.Net4p a κ t l) : pl.CoherentType a (ZMod 7) t := by
  have D1 : Dist 0 1 2 3 := by unfold Dist; decide
  have D2 : Dist 1 2 3 0 := by unfold Dist; decide
  obtain ⟨s, u, -, -, h1⟩ := const_word (N 3) D1
  obtain ⟨s', u', -, -, h2⟩ := const_word (N 0) D2
  have e1 : wdp t ![1, s, u, 0] = w3 t 0 1 2 s u := by
    funext ℓ; simp [wdp, w3, Fin.sum_univ_four]
  have e2 : wdp t ![0, 1, s', u'] = w3 t 1 2 3 s' u' := by
    funext ℓ; simp [wdp, w3, Fin.sum_univ_four]
  exact coh_of_twop (N 0) (d := ![1, s, u, 0]) (e := ![0, 1, s', u']) (by simp) (e1 ▸ h1) (e2 ▸ h2)

/-- **Theorem U for order 28** (`p = 7`): in `Π ∖ a`, a 4-net whose four 3-subnets are special
over `F_7` is of coherent type. -/
theorem theoremU_28 : pl.TheoremUHyp a (ZMod 7) := fun _ hκ ha _ ht =>
  coherent_28 (net4p_all (by norm_num) hκ ha ht)

/-- **Lemma X for order 28** (`p = 7`); a special case of Theorem U. -/
theorem lemmaX_28 : pl.LemmaXHyp a (ZMod 7) := fun _ hκ ha _ _ ht =>
  coherent_28 (net4p_all (by norm_num) hκ ha ht)

/-- **Theorem A for order 28**: a projective plane of order 28 does not satisfy Moorhouse's
Hypothesis M(28, 7) for the nets of `Π ∖ a`. No further hypothesis. -/
theorem theoremA_28_final (hM : pl.HypM a (ZMod 7)) : False :=
  theoremA (p := 7) (m := 4) (by norm_num) (by norm_num) (by norm_num) hM lemmaX_28

/-- **Theorem C for order 28**: a projective plane of order 28 does not satisfy the case
`|K| = 27` of Moorhouse's Hypothesis M(28, 7) for the nets of `Π ∖ a`. No further hypothesis. -/
theorem theoremC_28_final (hM : pl.HypMn1 a (ZMod 7)) : False :=
  theoremC (p := 7) (m := 4) (by norm_num) (by norm_num) (by norm_num) hM theoremU_28

end ProjectivePlane

end MC
