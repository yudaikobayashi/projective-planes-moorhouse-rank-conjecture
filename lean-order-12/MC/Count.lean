import MC.Assembly
import MC.LP

/-!
# Counting in the nets of `Π ∖ a` (order 12, `F = F_3`)

* `card_aff_pair`: affine points correspond to pairs of lines of two different classes.
* `cnt i f u`: the number of lines `ℓ` of the class `i` with `f ℓ = u`; `Bal i f`: `f` takes every
  value of `F_3` on exactly 4 lines of the class `i`.
* `bal_of_rel3` (Lemma 2.1): a non-constant relation of a 3-net is balanced on its three classes.
  The proof is by counting points only (no exponential sums).
* `bal_pairing` (the part of Lemma 3.1 that is used): for a relation of a 4-net, if the component
  on one class is balanced, then one of the components on the two other classes of a splitting is
  balanced.
* `nine_cell`, `not_four_bal`: the 3 × 3 table of a pair of functions on a class.
-/

open Finset
open scoped Classical

namespace MC

lemma sum_z3 {M : Type*} [AddCommMonoid M] (f : ZMod 3 → M) : ∑ u, f u = f 0 + f 1 + f 2 :=
  Fin.sum_univ_three f

lemma card_fiber_z3 {α : Type*} (S : Finset α) (f : α → ZMod 3) :
    S.card = (S.filter (fun x => f x = 0)).card + (S.filter (fun x => f x = 1)).card +
      (S.filter (fun x => f x = 2)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := univ) (fun x _ => by simp), sum_z3]

/-- The table of a pair of functions. -/
lemma cell_sum {α : Type*} (S : Finset α) (f h : α → ZMod 3) (Φ : ZMod 3 → ZMod 3 → Prop)
    [∀ s r, Decidable (Φ s r)] :
    (S.filter (fun x => Φ (f x) (h x))).card =
      ∑ s : ZMod 3, ∑ r : ZMod 3,
        if Φ s r then (S.filter (fun x => f x = s ∧ h x = r)).card else 0 := by
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := univ) (fun x _ => by simp)]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.card_eq_sum_card_fiberwise (f := h) (t := univ) (fun x _ => by simp)]
  apply Finset.sum_congr rfl
  intro r _
  split_ifs with hΦ
  · congr 1
    ext x
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨⟨hx, _⟩, h1⟩, h2⟩
      exact ⟨hx, h1, h2⟩
    · rintro ⟨hx, h1, h2⟩
      exact ⟨⟨⟨hx, by rw [h1, h2]; exact hΦ⟩, h1⟩, h2⟩
  · apply Finset.card_eq_zero.2
    ext x
    simp only [mem_filter, notMem_empty, iff_false]
    rintro ⟨⟨⟨_, hp⟩, h1⟩, h2⟩
    rw [h1, h2] at hp
    exact hΦ hp

/-- If `f`, `h` and `f + h` take every value 4 times on `S`, the table of `(f, h)` is constant
along the diagonals `s − r = d`. -/
lemma nine_cell {α : Type*} (S : Finset α) (f h : α → ZMod 3)
    (hf : ∀ u, (S.filter (fun x => f x = u)).card = 4)
    (hh : ∀ u, (S.filter (fun x => h x = u)).card = 4)
    (hfh : ∀ u, (S.filter (fun x => f x + h x = u)).card = 4) :
    ∀ s d, (S.filter (fun x => f x = s ∧ h x = s - d)).card =
        (S.filter (fun x => f x = 0 ∧ h x = 0 - d)).card := by
  obtain ⟨M, hM⟩ : ∃ M : ZMod 3 → ZMod 3 → ℕ,
      ∀ s r, M s r = (S.filter (fun x => f x = s ∧ h x = r)).card := ⟨_, fun _ _ => rfl⟩
  have e1 : ∀ u, (∑ s : ZMod 3, ∑ r : ZMod 3, if s = u then M s r else 0) = 4 := fun u => by
    have := cell_sum S f h (fun s _ => s = u)
    simp only [← hM] at this
    rw [← this]; exact hf u
  have e2 : ∀ u, (∑ s : ZMod 3, ∑ r : ZMod 3, if r = u then M s r else 0) = 4 := fun u => by
    have := cell_sum S f h (fun _ r => r = u)
    simp only [← hM] at this
    rw [← this]; exact hh u
  have e3 : ∀ u, (∑ s : ZMod 3, ∑ r : ZMod 3, if s + r = u then M s r else 0) = 4 := fun u => by
    have := cell_sum S f h (fun s r => s + r = u)
    simp only [← hM] at this
    rw [← this]; exact hfh u
  have a0 := e1 0; have a1 := e1 1; have a2 := e1 2
  have b0 := e2 0; have b1 := e2 1; have b2 := e2 2
  have c0 := e3 0; have c1 := e3 1; have c2 := e3 2
  simp only [sum_z3, z3] at a0 a1 a2 b0 b1 b2 c0 c1 c2
  intro s d
  rw [← hM, ← hM]
  rcases z3_cases s with rfl | rfl | rfl <;> rcases z3_cases d with rfl | rfl | rfl <;>
    simp only [z3] <;> omega

/-- `f`, `h`, `f + h`, `f − h` cannot all take every value 4 times on a set of 12 elements. -/
lemma not_four_bal {α : Type*} (S : Finset α) (f h : α → ZMod 3)
    (hf : ∀ u, (S.filter (fun x => f x = u)).card = 4)
    (hh : ∀ u, (S.filter (fun x => h x = u)).card = 4)
    (hfh : ∀ u, (S.filter (fun x => f x + h x = u)).card = 4)
    (hfm : ∀ u, (S.filter (fun x => f x - h x = u)).card = 4) : False := by
  obtain ⟨M, hM⟩ : ∃ M : ZMod 3 → ZMod 3 → ℕ,
      ∀ s r, M s r = (S.filter (fun x => f x = s ∧ h x = r)).card := ⟨_, fun _ _ => rfl⟩
  have e1 : ∀ u, (∑ s : ZMod 3, ∑ r : ZMod 3, if s = u then M s r else 0) = 4 := fun u => by
    have := cell_sum S f h (fun s _ => s = u)
    simp only [← hM] at this
    rw [← this]; exact hf u
  have e2 : ∀ u, (∑ s : ZMod 3, ∑ r : ZMod 3, if r = u then M s r else 0) = 4 := fun u => by
    have := cell_sum S f h (fun _ r => r = u)
    simp only [← hM] at this
    rw [← this]; exact hh u
  have e3 : ∀ u, (∑ s : ZMod 3, ∑ r : ZMod 3, if s + r = u then M s r else 0) = 4 := fun u => by
    have := cell_sum S f h (fun s r => s + r = u)
    simp only [← hM] at this
    rw [← this]; exact hfh u
  have e4 : ∀ u, (∑ s : ZMod 3, ∑ r : ZMod 3, if s - r = u then M s r else 0) = 4 := fun u => by
    have := cell_sum S f h (fun s r => s - r = u)
    simp only [← hM] at this
    rw [← this]; exact hfm u
  have a0 := e1 0; have a1 := e1 1; have a2 := e1 2
  have b0 := e2 0
  have c0 := e3 0
  have d0 := e4 0
  simp only [sum_z3, z3] at a0 a1 a2 b0 c0 d0
  omega

namespace ProjectivePlane

variable {P L : Type*} [Fintype P] [Fintype L]

section general

variable {n : ℕ} (pl : ProjectivePlane P L n) (a : L)

/-- The lines of the class `i`. -/
noncomputable def cls (i : P) : Finset L := univ.filter (fun ℓ => pl.IsCls a i ℓ)

/-- The affine points. -/
noncomputable def aff : Finset P := univ.filter (fun x => ¬ pl.inc x a)

variable {pl a}

@[simp] lemma mem_cls {i : P} {ℓ : L} : ℓ ∈ pl.cls a i ↔ pl.IsCls a i ℓ := by simp [cls]

@[simp] lemma mem_aff {x : P} : x ∈ pl.aff a ↔ ¬ pl.inc x a := by simp [aff]

lemma card_cls {i : P} (hi : pl.inc i a) : (pl.cls a i).card = n := by
  have : pl.cls a i = (univ.filter (fun ℓ => pl.inc i ℓ)).erase a := by
    ext ℓ; rw [mem_cls, mem_erase, mem_filter]; simp [IsCls]
  rw [this, Finset.card_erase_of_mem (by simp [hi]), pl.card_through]; simp

/-- An affine point is determined by its lines of two different classes. -/
lemma aff_ext {i j : P} (hi : pl.inc i a) (hj : pl.inc j a) (hij : i ≠ j) {x y : P}
    (hx : ¬ pl.inc x a) (hy : ¬ pl.inc y a) (h1 : pl.jn a x i = pl.jn a y i)
    (h2 : pl.jn a x j = pl.jn a y j) : x = y := by
  have c1 := isCls_jn hx hi
  have c2 := isCls_jn hx hj
  have hne : pl.jn a x i ≠ pl.jn a x j := by
    intro e
    rw [← e] at c2
    exact hij (eq_of_cls hi hj c1 c2.2).symm
  refine pl.point_eq hne (pl.jn_spec a (ne_of_aff hx hi)).1 (pl.jn_spec a (ne_of_aff hx hj)).1 ?_ ?_
  · rw [h1]; exact (pl.jn_spec a (ne_of_aff hy hi)).1
  · rw [h2]; exact (pl.jn_spec a (ne_of_aff hy hj)).1

/-- Affine points correspond to pairs of lines of two different classes. -/
lemma card_aff_pair {i j : P} (hi : pl.inc i a) (hj : pl.inc j a) (hij : i ≠ j) (A B : L → Prop)
    [DecidablePred A] [DecidablePred B] :
    ((pl.aff a).filter (fun x => A (pl.jn a x i) ∧ B (pl.jn a x j))).card =
      ((pl.cls a i).filter A).card * ((pl.cls a j).filter B).card := by
  rw [← Finset.card_product]
  apply Finset.card_bij (fun x _ => (pl.jn a x i, pl.jn a x j))
  · intro x hx
    simp only [mem_filter, mem_aff] at hx
    simp only [mem_product, mem_filter, mem_cls]
    exact ⟨⟨isCls_jn hx.1 hi, hx.2.1⟩, ⟨isCls_jn hx.1 hj, hx.2.2⟩⟩
  · intro x hx y hy e
    simp only [mem_filter, mem_aff] at hx hy
    simp only [Prod.mk.injEq] at e
    exact aff_ext hi hj hij hx.1 hy.1 e.1 e.2
  · rintro ⟨ℓ, m⟩ h
    simp only [mem_product, mem_filter, mem_cls] at h
    obtain ⟨x, hx, hxℓ, hxm⟩ := meet_aff hi hj hij h.1.1 h.2.1
    refine ⟨x, ?_, ?_⟩
    · simp only [mem_filter, mem_aff]
      rw [jn_eq_of_cls hx hi h.1.1 hxℓ, jn_eq_of_cls hx hj h.2.1 hxm]
      exact ⟨hx, h.1.2, h.2.2⟩
    · rw [jn_eq_of_cls hx hi h.1.1 hxℓ, jn_eq_of_cls hx hj h.2.1 hxm]

lemma card_aff_one {i j : P} (hi : pl.inc i a) (hj : pl.inc j a) (hij : i ≠ j) (A : L → Prop)
    [DecidablePred A] :
    ((pl.aff a).filter (fun x => A (pl.jn a x i))).card = ((pl.cls a i).filter A).card * n := by
  have := card_aff_pair hi hj hij A (fun _ => True)
  simpa [card_cls hj] using this

lemma card_aff {i j : P} (hi : pl.inc i a) (hj : pl.inc j a) (hij : i ≠ j) :
    (pl.aff a).card = n * n := by
  have := card_aff_one hi hj hij (fun _ => True)
  simpa [card_cls hi] using this

end general

section twelve

variable (pl : ProjectivePlane P L 12) (a : L)

/-- The number of lines `ℓ` of the class `i` with `f ℓ = u`. -/
noncomputable def cnt (i : P) (f : L → ZMod 3) (u : ZMod 3) : ℕ :=
  ((pl.cls a i).filter (fun ℓ => f ℓ = u)).card

/-- `f` is balanced on the class `i`. -/
def Bal (i : P) (f : L → ZMod 3) : Prop := ∀ u, pl.cnt a i f u = 4

variable {pl a}

lemma cnt_sum {i : P} (hi : pl.inc i a) (f : L → ZMod 3) :
    pl.cnt a i f 0 + pl.cnt a i f 1 + pl.cnt a i f 2 = 12 := by
  have := card_fiber_z3 (pl.cls a i) f
  rw [card_cls hi] at this
  exact this.symm

lemma cnt_congr {i : P} {f g : L → ZMod 3} (h : ∀ ℓ, pl.IsCls a i ℓ → f ℓ = g ℓ) (u : ZMod 3) :
    pl.cnt a i f u = pl.cnt a i g u := by
  unfold cnt
  congr 1
  apply Finset.filter_congr
  intro ℓ hℓ
  rw [h ℓ (mem_cls.1 hℓ)]

lemma bal_congr {i : P} {f g : L → ZMod 3} (h : ∀ ℓ, pl.IsCls a i ℓ → g ℓ = f ℓ)
    (hb : pl.Bal a i f) : pl.Bal a i g := fun u => by rw [cnt_congr h u]; exact hb u

lemma bal_add_const {i : P} {f g : L → ZMod 3} (k : ZMod 3)
    (h : ∀ ℓ, pl.IsCls a i ℓ → g ℓ = f ℓ + k) (hb : pl.Bal a i f) : pl.Bal a i g := by
  intro u
  have : pl.cnt a i g u = pl.cnt a i f (u - k) := by
    unfold cnt
    congr 1
    apply Finset.filter_congr
    intro ℓ hℓ
    rw [h ℓ (mem_cls.1 hℓ)]
    constructor <;> intro e <;> linear_combination e
  rw [this]; exact hb _

lemma bal_neg_add {i : P} {f g : L → ZMod 3} (k : ZMod 3)
    (h : ∀ ℓ, pl.IsCls a i ℓ → g ℓ = -f ℓ + k) (hb : pl.Bal a i f) : pl.Bal a i g := by
  intro u
  have : pl.cnt a i g u = pl.cnt a i f (k - u) := by
    unfold cnt
    congr 1
    apply Finset.filter_congr
    intro ℓ hℓ
    rw [h ℓ (mem_cls.1 hℓ)]
    constructor <;> intro e <;> linear_combination -e
  rw [this]; exact hb _

lemma bal_of_three {i : P} (hi : pl.inc i a) {f : L → ZMod 3}
    (h01 : pl.cnt a i f 0 = pl.cnt a i f 1) (h12 : pl.cnt a i f 1 = pl.cnt a i f 2) :
    pl.Bal a i f := by
  have := cnt_sum hi f
  show ∀ u, pl.cnt a i f u = 4
  rw [forall_z3]
  omega

/-- The table of `(f ∘ L_i, g ∘ L_j)` on the affine points. -/
lemma card_aff_fun {i j : P} (hi : pl.inc i a) (hj : pl.inc j a) (hij : i ≠ j)
    (f g : L → ZMod 3) (Φ : ZMod 3 → ZMod 3 → Prop) [∀ s r, Decidable (Φ s r)] :
    ((pl.aff a).filter (fun x => Φ (f (pl.jn a x i)) (g (pl.jn a x j)))).card =
      ∑ s : ZMod 3, ∑ r : ZMod 3, if Φ s r then pl.cnt a i f s * pl.cnt a j g r else 0 := by
  rw [cell_sum (pl.aff a) (fun x => f (pl.jn a x i)) (fun x => g (pl.jn a x j)) Φ]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro r _
  split_ifs
  · exact card_aff_pair hi hj hij (fun ℓ => f ℓ = s) (fun m => g m = r)
  · rfl

lemma card_aff_sum {i j : P} (hi : pl.inc i a) (hj : pl.inc j a) (hij : i ≠ j)
    (f g : L → ZMod 3) (s : ZMod 3) :
    ((pl.aff a).filter (fun x => f (pl.jn a x i) + g (pl.jn a x j) = s)).card =
      LP.conv (pl.cnt a i f) (pl.cnt a j g) s := by
  rw [card_aff_fun hi hj hij f g (fun u v => u + v = s)]
  rcases z3_cases s with rfl | rfl | rfl <;> simp only [sum_z3, z3, LP.conv, LP.S3]

lemma card_aff_diff {i j : P} (hi : pl.inc i a) (hj : pl.inc j a) (hij : i ≠ j)
    (f g : L → ZMod 3) (e : ZMod 3) :
    ((pl.aff a).filter (fun x => f (pl.jn a x i) - g (pl.jn a x j) = e)).card =
      LP.corr (pl.cnt a i f) (pl.cnt a j g) e := by
  rw [card_aff_fun hi hj hij f g (fun u v => u - v = e)]
  rcases z3_cases e with rfl | rfl | rfl <;> simp only [sum_z3, z3, LP.corr, LP.S3] <;> ring

end twelve

end ProjectivePlane

end MC
