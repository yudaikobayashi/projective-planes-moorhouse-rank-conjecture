import MC.Rup
import MC.Z5

/-!
# Proposition 3.5 (order 20) as a finite statement

A point is `(a₁, c₁, a₂, c₂)` with `c₁, c₂ ≠ 0`: the labels `(a_i, ψ_i)` of its lines of the classes
1 and 2. The unknown is `f = ψ₃`. The four labels are

* class 1: `(a₁, c₁)`, class 2: `(a₂, c₂)`, class 3: `(a₁ + a₂, f)`,
* class 4: `(a₁ + c₁ + ρ a₂ + σ c₂, c₁ + c₂ + f)`

(up to signs). `Star ρ σ f` says that `f` and `c₁ + c₂ + f` are not zero and that two points with
the same labels on two classes are equal.
-/

namespace MC.Star5

structure Pt where
  a1 : ZMod 5
  c1 : ZMod 5
  a2 : ZMod 5
  c2 : ZMod 5
deriving DecidableEq

def Pt.ok (x : Pt) : Prop := x.c1 ≠ 0 ∧ x.c2 ≠ 0

instance (x : Pt) : Decidable x.ok := inferInstanceAs (Decidable (_ ∧ _))

/-- The label of class `k` (`k = 0, 1, 2, 3`) of the point `x` with `ψ₃ = f`. -/
def lab (ρ σ : ZMod 5) (k : Fin 4) (x : Pt) (f : ZMod 5) : ZMod 5 × ZMod 5 := match k with
  | 0 => (x.a1, x.c1)
  | 1 => (x.a2, x.c2)
  | 2 => (x.a1 + x.a2, f)
  | 3 => (x.a1 + x.c1 + ρ * x.a2 + σ * x.c2, x.c1 + x.c2 + f)

structure Star (ρ σ : ZMod 5) (f : Pt → ZMod 5) : Prop where
  h3 : ∀ x : Pt, x.ok → f x ≠ 0
  h4 : ∀ x : Pt, x.ok → x.c1 + x.c2 + f x ≠ 0
  inj : ∀ (x y : Pt), x.ok → y.ok → ∀ i j : Fin 4, i ≠ j →
    lab ρ σ i x (f x) = lab ρ σ i y (f y) → lab ρ σ j x (f x) = lab ρ σ j y (f y) → x = y

def var (x : Pt) (f : ZMod 5) : Nat :=
  (((x.a1.val * 4 + (x.c1.val - 1)) * 5 + x.a2.val) * 4 + (x.c2.val - 1)) * 4 + (f.val - 1)

inductive Ax
  | alo (x : Pt)
  | amo (i j : Fin 4) (x : Pt) (f : ZMod 5) (y : Pt) (g : ZMod 5)

def Ax.ok (ρ σ : ZMod 5) : Ax → Bool
  | .alo x => decide x.ok
  | .amo i j x f y g => decide (x ≠ y) && decide x.ok && decide y.ok && decide (f ≠ 0) &&
      decide (g ≠ 0) && decide (i ≠ j) &&
      decide (lab ρ σ i x f = lab ρ σ i y g) && decide (lab ρ σ j x f = lab ρ σ j y g)

def m2 (v w : Nat) : Nat := 2 ^ (2 * v + 1) ||| 2 ^ (2 * w + 1)

def Ax.clause : Ax → Nat
  | .alo x => Rup.mk ((([1, 2, 3, 4] : List (ZMod 5)).filter
      (fun f => decide (x.c1 + x.c2 + f ≠ 0))).map fun f => 2 * var x f)
  | .amo _ _ x f y g => m2 (var x f) (var y g)

/-- The assignment given by `f`. -/
def tau (f : Pt → ZMod 5) (v : Nat) : Bool :=
  decide (f ⟨((v / 320 : Nat) : ZMod 5), ((v / 80 % 4 + 1 : Nat) : ZMod 5), ((v / 16 % 5 : Nat) : ZMod 5),
    ((v / 4 % 4 + 1 : Nat) : ZMod 5)⟩ = ((v % 4 + 1 : Nat) : ZMod 5))

lemma val_facts : ∀ u : ZMod 5, u.val < 5 ∧ ((u.val : Nat) : ZMod 5) = u ∧ (u ≠ 0 → 1 ≤ u.val) := by
  decide

lemma tau_var (f : Pt → ZMod 5) (x : Pt) (hx : x.ok) (u : ZMod 5) (hu : u ≠ 0) :
    tau f (var x u) = decide (f x = u) := by
  obtain ⟨a1, c1, a2, c2⟩ := x
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨p1, q1, -⟩ := val_facts a1
  obtain ⟨p2, q2, r2⟩ := val_facts c1
  obtain ⟨p3, q3, -⟩ := val_facts a2
  obtain ⟨p4, q4, r4⟩ := val_facts c2
  obtain ⟨p5, q5, r5⟩ := val_facts u
  have r2 := r2 h1
  have r4 := r4 h2
  have r5 := r5 hu
  have e1 : var ⟨a1, c1, a2, c2⟩ u / 320 = a1.val := by simp only [var]; omega
  have e2 : var ⟨a1, c1, a2, c2⟩ u / 80 % 4 + 1 = c1.val := by simp only [var]; omega
  have e3 : var ⟨a1, c1, a2, c2⟩ u / 16 % 5 = a2.val := by simp only [var]; omega
  have e4 : var ⟨a1, c1, a2, c2⟩ u / 4 % 4 + 1 = c2.val := by simp only [var]; omega
  have e5 : var ⟨a1, c1, a2, c2⟩ u % 4 + 1 = u.val := by simp only [var]; omega
  unfold tau
  rw [e1, e2, e3, e4, e5, q1, q2, q3, q4, q5]

lemma mem_nonzero (f : ZMod 5) (h : f ≠ 0) : f ∈ ([1, 2, 3, 4] : List (ZMod 5)) := by
  revert f; decide

theorem Ax.sound {ρ σ : ZMod 5} {f : Pt → ZMod 5} (h : Star ρ σ f) (ax : Ax)
    (hok : ax.ok ρ σ = true) : Rup.Sat (tau f) ax.clause := by
  cases ax with
  | alo x =>
    simp only [Ax.ok, decide_eq_true_eq] at hok
    refine Rup.sat_mk_pos (v := var x (f x)) ?_ (by
      rw [tau_var f x hok _ (h.h3 x hok)]; simp)
    exact List.mem_map.2 ⟨f x, List.mem_filter.2 ⟨mem_nonzero _ (h.h3 x hok),
      by simpa using h.h4 x hok⟩, rfl⟩
  | amo i j x u y v =>
    simp only [Ax.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨⟨⟨⟨hxy, hx⟩, hy⟩, hu⟩, hv⟩, hij⟩, l1⟩, l2⟩ := hok
    by_cases h1 : f x = u
    · by_cases h2 : f y = v
      · subst h1; subst h2
        exact absurd (h.inj x y hx hy i j hij l1 l2) hxy
      · refine Rup.sat_neg (v := var y v) ?_ (by rw [tau_var f y hy _ hv]; simpa using h2)
        simp [Ax.clause, m2, Nat.testBit_or, Nat.testBit_two_pow]
    · refine Rup.sat_neg (v := var x u) ?_ (by rw [tau_var f x hx _ hu]; simpa using h1)
      simp [Ax.clause, m2, Nat.testBit_or, Nat.testBit_two_pow]

end MC.Star5
