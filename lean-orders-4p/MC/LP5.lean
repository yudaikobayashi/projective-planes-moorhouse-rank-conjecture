import MC.Ring5

/-!
# Proposition 3.3 for `(p, m) = (5, 4)` as a finite statement

`g₀, …, g₃ : F_5 → ℕ` with `∑ g_i = 4` are the multiplicities of the components `ψ_i` of a relation
of a 4-net. The hypotheses are

* the three convolution identities of §3.3 (they give homometry, `R5.homometric`), and
* the *second-moment inequalities*: for `r, a₀, …, a₃ ∈ F_5` let `λ_i(c) ∈ {0, …, 4}` be the
  representative of `r (c − a_i)`. Then `S = ∑ λ_i(ψ_i) ≡ −r ∑ a_i (mod 5)` at every point, so
  `(S − v)(S − v − 5) ≥ 0` for `v ≡ −r ∑ a_i`. By pairwise independence the mean of the left-hand
  side is a quadratic expression `momv` in the first and second moments of the `λ_i`.

No linear program is solved: `lp_table` checks in the kernel that in every homometry class except
that of `J − x^u` each quadruple satisfying the convolution identities violates one of the moment
inequalities (the kernel searches for `(a₀, …, a₃)`; `r` and `v` are given by formulas).
-/

namespace MC.LP5

open R5

/-- The representative in `{0, …, 4}` of `r (c − a)`. -/
def lam (r a c : ZMod 5) : ℤ := ((r * (c - a)).val : ℤ)

/-- First and second moment (times 4) of `λ(ψ)`. -/
def st (r : ZMod 5) (g : ZMod 5 → ℕ) (a : ZMod 5) : ℤ × ℤ :=
  (S5 fun c => (g c : ℤ) * lam r a c, S5 fun c => (g c : ℤ) * lam r a c ^ 2)

/-- `8 · E[(S − v)(S − v − 5)]` in terms of the moments. -/
def momv (p0 p1 p2 p3 : ℤ × ℤ) (v : ℤ) : ℤ :=
  2 * (p0.2 + p1.2 + p2.2 + p3.2) +
    (p0.1 * p1.1 + p0.1 * p2.1 + p0.1 * p3.1 + p1.1 * p2.1 + p1.1 * p3.1 + p2.1 * p3.1) -
    2 * (2 * v + 5) * (p0.1 + p1.1 + p2.1 + p3.1) + 8 * v * (v + 5)

/-- The largest `v ≡ −r ∑ a_i (mod 5)` with `4 v ≤ mt`. -/
def vof (r a0 a1 a2 a3 : ZMod 5) (mt : ℤ) : ℤ :=
  ((-(r * (a0 + a1 + a2 + a3))).val : ℤ) + 5 * ((mt - 4 * ((-(r * (a0 + a1 + a2 + a3))).val : ℤ)) / 20)

lemma vof_cong (r a0 a1 a2 a3 : ZMod 5) (mt : ℤ) :
    ((vof r a0 a1 a2 a3 mt : ℤ) : ZMod 5) = -(r * (a0 + a1 + a2 + a3)) := by
  unfold vof
  push_cast
  have h5 : (5 : ZMod 5) = 0 := by decide
  rw [h5, zero_mul, add_zero, ZMod.natCast_zmod_val]

def z5l : List (ZMod 5) := [0, 1, 2, 3, 4]

lemma mem_z5l (u : ZMod 5) : u ∈ z5l := by revert u; decide

def ci (g : ZMod 5 → ℕ) : ZMod 5 → ℤ := fun u => (g u : ℤ)

/-- `r = 1` if `A₁ > A₂`, else `r = 3`. -/
def rof (g : ZMod 5 → ℕ) : ZMod 5 := if 0 < E2 (ci g) then 1 else 3

def test (p0 p1 p2 p3 : ℤ × ℤ) (r a0 a1 a2 a3 : ZMod 5) : Bool :=
  decide (momv p0 p1 p2 p3 (vof r a0 a1 a2 a3 (p0.1 + p1.1 + p2.1 + p3.1)) < 0)

/-- Search for a violated moment inequality. -/
def kill (g0 g1 g2 g3 : ZMod 5 → ℕ) : Bool :=
  z5l.any fun a0 => z5l.any fun a1 => z5l.any fun a2 => z5l.any fun a3 =>
    test (st (rof g0) g0 a0) (st (rof g0) g1 a1) (st (rof g0) g2 a2) (st (rof g0) g3 a3)
      (rof g0) a0 a1 a2 a3

def tf (t : ℕ × ℕ × ℕ × ℕ × ℕ) (u : ZMod 5) : ℕ :=
  if u = 0 then t.1 else if u = 1 then t.2.1 else if u = 2 then t.2.2.1 else
    if u = 3 then t.2.2.2.1 else t.2.2.2.2

lemma tf_eq (g : ZMod 5 → ℕ) : tf (g 0, g 1, g 2, g 3, g 4) = g := by
  funext u
  rcases z5_cases u with rfl | rfl | rfl | rfl | rfl <;> simp [tf, z5]

/-- All `(a, b, c, d, e)` with sum 4. -/
def cands : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (List.range 5).flatMap fun a => (List.range (5 - a)).flatMap fun b =>
    (List.range (5 - a - b)).flatMap fun c => (List.range (5 - a - b - c)).map fun d =>
      (a, b, c, d, 4 - a - b - c - d)

lemma mem_cands (a b c d e : ℕ) (h : a + b + c + d + e = 4) : (a, b, c, d, e) ∈ cands := by
  simp only [cands, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  exact ⟨a, by omega, b, by omega, c, by omega, d, by omega, rfl, rfl, rfl, rfl, by omega⟩

def sameE (g h : ZMod 5 → ℕ) : Bool :=
  decide (E1 (ci h) = E1 (ci g)) && decide (E2 (ci h) = E2 (ci g))

def chkconv (g0 g1 g2 g3 : ZMod 5 → ℕ) : Bool :=
  z5l.all fun s => decide (conv (ci g0) (ci g1) s = conv (ci g2) (ci g3) (-s)) &&
    decide (conv (ci g0) (ci g2) s = conv (ci g1) (ci g3) (-s)) &&
    decide (conv (ci g0) (ci g3) s = conv (ci g1) (ci g2) (-s))

def isConc (g : ZMod 5 → ℕ) : Bool := z5l.any fun z => g z == 4

/-- The hole `u` of `g = J − x^u`. -/
def hole (g : ZMod 5 → ℕ) : Option (ZMod 5) :=
  z5l.find? fun u => z5l.all fun c => g c == if c = u then 0 else 1

def concl (g0 g1 g2 g3 : ZMod 5 → ℕ) : Bool :=
  (isConc g0 && isConc g1 && isConc g2 && isConc g3) ||
  (match hole g0, hole g1, hole g2, hole g3 with
   | some u0, some u1, some u2, some u3 => decide (u0 + u1 + u2 + u3 = 0)
   | _, _, _, _ => false)

set_option maxRecDepth 1000000 in
theorem lp_table : (cands.all fun t0 => cands.all fun t1 => !sameE (tf t0) (tf t1) ||
    cands.all fun t2 => !sameE (tf t0) (tf t2) || cands.all fun t3 => !sameE (tf t0) (tf t3) ||
      !chkconv (tf t0) (tf t1) (tf t2) (tf t3) || concl (tf t0) (tf t1) (tf t2) (tf t3) ||
      kill (tf t0) (tf t1) (tf t2) (tf t3)) = true := by
  decide +kernel

/-- `g` is concentrated at one point. -/
def Conc (g : ZMod 5 → ℕ) : Prop := ∃ z, g z = 4

/-- `g = J − x^u`. -/
def IsJ (g : ZMod 5 → ℕ) (u : ZMod 5) : Prop := ∀ c, g c = if c = u then 0 else 1

lemma conc_spec (g : ZMod 5 → ℕ) (h : isConc g = true) : Conc g := by
  obtain ⟨z, -, hz⟩ := List.any_eq_true.1 h
  exact ⟨z, by simpa using hz⟩

lemma hole_spec (g : ZMod 5 → ℕ) (u : ZMod 5) (h : hole g = some u) : IsJ g u := by
  have := List.find?_some h
  rw [List.all_eq_true] at this
  intro c
  simpa using this c (mem_z5l c)

lemma nonconst (g : ZMod 5 → ℕ) (s : S5 g = 4) : ¬ ∀ u, ci g u = ci g 0 := by
  intro h
  have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
  simp only [ci, Nat.cast_inj] at h1 h2 h3 h4
  simp only [S5] at s
  omega

/-- **Proposition 3.3 for `(p, m) = (5, 4)`.** -/
theorem lp_main (g0 g1 g2 g3 : ZMod 5 → ℕ)
    (s0 : S5 g0 = 4) (s1 : S5 g1 = 4) (s2 : S5 g2 = 4) (s3 : S5 g3 = 4)
    (hc1 : ∀ s, conv (ci g0) (ci g1) s = conv (ci g2) (ci g3) (-s))
    (hc2 : ∀ s, conv (ci g0) (ci g2) s = conv (ci g1) (ci g3) (-s))
    (hc3 : ∀ s, conv (ci g0) (ci g3) s = conv (ci g1) (ci g2) (-s))
    (hmom : ∀ (r a0 a1 a2 a3 : ZMod 5) (v : ℤ), (v : ZMod 5) = -(r * (a0 + a1 + a2 + a3)) →
      0 ≤ momv (st r g0 a0) (st r g1 a1) (st r g2 a2) (st r g3 a3) v) :
    (Conc g0 ∧ Conc g1 ∧ Conc g2 ∧ Conc g3) ∨
    ∃ u0 u1 u2 u3, u0 + u1 + u2 + u3 = 0 ∧ IsJ g0 u0 ∧ IsJ g1 u1 ∧ IsJ g2 u2 ∧ IsJ g3 u3 := by
  obtain ⟨⟨e1a, e1b⟩, ⟨e2a, e2b⟩, ⟨e3a, e3b⟩⟩ := homometric (ci g0) (ci g1) (ci g2) (ci g3)
    (nonconst g0 s0) (nonconst g1 s1) (nonconst g2 s2) (nonconst g3 s3) hc1 hc2 hc3
  have T := lp_table
  have m0 : (g0 0, g0 1, g0 2, g0 3, g0 4) ∈ cands := mem_cands _ _ _ _ _ s0
  have m1 : (g1 0, g1 1, g1 2, g1 3, g1 4) ∈ cands := mem_cands _ _ _ _ _ s1
  have m2 : (g2 0, g2 1, g2 2, g2 3, g2 4) ∈ cands := mem_cands _ _ _ _ _ s2
  have m3 : (g3 0, g3 1, g3 2, g3 3, g3 4) ∈ cands := mem_cands _ _ _ _ _ s3
  rw [List.all_eq_true] at T
  have T0 := T _ m0
  rw [List.all_eq_true] at T0
  have T1 := T0 _ m1
  rw [tf_eq, tf_eq] at T1
  have q1 : sameE g0 g1 = true := by simp [sameE, e1a, e1b]
  rw [q1, Bool.not_true, Bool.false_or, List.all_eq_true] at T1
  have T2 := T1 _ m2
  rw [tf_eq] at T2
  have q2 : sameE g0 g2 = true := by simp [sameE, e2a, e2b]
  rw [q2, Bool.not_true, Bool.false_or, List.all_eq_true] at T2
  have T3 := T2 _ m3
  rw [tf_eq] at T3
  have q3 : sameE g0 g3 = true := by simp [sameE, e3a, e3b]
  have q4 : chkconv g0 g1 g2 g3 = true := by
    simp only [chkconv, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact fun s _ => ⟨⟨hc1 s, hc2 s⟩, hc3 s⟩
  rw [q3, q4] at T3
  simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true] at T3
  rcases T3 with T3 | T3
  · simp only [concl, Bool.or_eq_true, Bool.and_eq_true] at T3
    rcases T3 with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ | h
    · exact Or.inl ⟨conc_spec _ h0, conc_spec _ h1, conc_spec _ h2, conc_spec _ h3⟩
    · right
      cases p0 : hole g0 with
      | none => simp [p0] at h
      | some u0 =>
        cases p1 : hole g1 with
        | none => simp [p0, p1] at h
        | some u1 =>
          cases p2 : hole g2 with
          | none => simp [p0, p1, p2] at h
          | some u2 =>
            cases p3 : hole g3 with
            | none => simp [p0, p1, p2, p3] at h
            | some u3 =>
              simp only [p0, p1, p2, p3, decide_eq_true_eq] at h
              exact ⟨u0, u1, u2, u3, h, hole_spec _ _ p0, hole_spec _ _ p1, hole_spec _ _ p2,
                hole_spec _ _ p3⟩
  · exfalso
    simp only [kill, List.any_eq_true] at T3
    obtain ⟨a0, -, a1, -, a2, -, a3, -, ht⟩ := T3
    simp only [test, decide_eq_true_eq] at ht
    exact absurd ht (not_lt.2 (hmom (rof g0) a0 a1 a2 a3 _ (vof_cong (rof g0) a0 a1 a2 a3 _)))

end MC.LP5
