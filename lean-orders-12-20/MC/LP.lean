import MC.Z3Attr

/-!
# Proposition 3.3 for `(p, m) = (3, 4)` as a finite statement

`g₀, …, g₃ : F_3 → ℕ` with `∑ g_i = 4` are the multiplicities of `ψ_i`. Since every character of
`{c ∈ F_3⁴ : ∑ c_i = 0}` is trivial on two coordinates up to the diagonal, the joint distribution
`q` of `(ψ_0, …, ψ_3)` is determined by the pairwise marginals:

`9 q(c) = −4 n² + ∑_i #{ψ_i = c_i} + ∑_{i<j} #{ψ_i − ψ_j = c_i − c_j} + ∑_{j=1,2,3} #{ψ_0 + ψ_j = c_0 + c_j}`.

So the linear program of Prop. 3.3 is the finite condition "this `q` is `≥ 0`, and the three
convolution identities hold". `lp_table` checks all `15⁴` quadruples in the kernel: the survivors
are the quadruples of concentrated functions and the quadruples `J + x^{u_i}` with `∑ u_i = 0`.
-/

namespace MC

@[z3] lemma z3_1p1 : (1 : ZMod 3) + 1 = 2 := by decide
@[z3] lemma z3_1p2 : (1 : ZMod 3) + 2 = 0 := by decide
@[z3] lemma z3_2p1 : (2 : ZMod 3) + 1 = 0 := by decide
@[z3] lemma z3_2p2 : (2 : ZMod 3) + 2 = 1 := by decide
@[z3] lemma z3_n1 : (-1 : ZMod 3) = 2 := by decide
@[z3] lemma z3_n2 : (-2 : ZMod 3) = 1 := by decide
@[z3] lemma z3_1m2 : (1 : ZMod 3) - 2 = 2 := by decide
@[z3] lemma z3_2m1 : (2 : ZMod 3) - 1 = 1 := by decide
@[z3] lemma z3_0m1 : (0 : ZMod 3) - 1 = 2 := by decide
@[z3] lemma z3_0m2 : (0 : ZMod 3) - 2 = 1 := by decide
@[z3] lemma z3_2t2 : (2 : ZMod 3) * 2 = 1 := by decide
@[z3] lemma z3_10 : ((1 : ZMod 3) = 0) = False := eq_false (by decide)
@[z3] lemma z3_20 : ((2 : ZMod 3) = 0) = False := eq_false (by decide)
@[z3] lemma z3_01 : ((0 : ZMod 3) = 1) = False := eq_false (by decide)
@[z3] lemma z3_21 : ((2 : ZMod 3) = 1) = False := eq_false (by decide)
@[z3] lemma z3_02 : ((0 : ZMod 3) = 2) = False := eq_false (by decide)
@[z3] lemma z3_12 : ((1 : ZMod 3) = 2) = False := eq_false (by decide)
attribute [z3] zero_add add_zero sub_zero sub_self neg_zero mul_one one_mul mul_zero zero_mul
  if_true if_false eq_self_iff_true

lemma z3_cases (u : ZMod 3) : u = 0 ∨ u = 1 ∨ u = 2 := by revert u; decide

lemma forall_z3 {p : ZMod 3 → Prop} : (∀ u, p u) ↔ p 0 ∧ p 1 ∧ p 2 :=
  ⟨fun h => ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ u => by
    rcases z3_cases u with rfl | rfl | rfl <;> assumption⟩

end MC

namespace MC.LP

def S3 (f : ZMod 3 → ℕ) : ℕ := f 0 + f 1 + f 2

def conv (x y : ZMod 3 → ℕ) (s : ZMod 3) : ℕ := S3 fun u => x u * y (s - u)

def corr (x y : ZMod 3 → ℕ) (e : ZMod 3) : ℕ := S3 fun u => x (u + e) * y u

/-- The right-hand side of the identity for `9 q(c) + 4 n²`, with the weight `k` on the
one-point terms (`k = n = 12` for the counts, `k = 4` for the multiplicities). -/
def lpvk (k : ℕ) (g0 g1 g2 g3 : ZMod 3 → ℕ) (c0 c1 c2 : ZMod 3) : ℕ :=
  k * (g0 c0 + g1 c1 + g2 c2 + g3 (-c0 - c1 - c2)) +
    corr g0 g1 (c0 - c1) + corr g0 g2 (c0 - c2) + corr g0 g3 (c0 - (-c0 - c1 - c2)) +
    corr g1 g2 (c1 - c2) + corr g1 g3 (c1 - (-c0 - c1 - c2)) + corr g2 g3 (c2 - (-c0 - c1 - c2)) +
    conv g0 g1 (c0 + c1) + conv g0 g2 (c0 + c2) + conv g0 g3 (c0 + (-c0 - c1 - c2))

def lpv (g0 g1 g2 g3 : ZMod 3 → ℕ) (c0 c1 c2 : ZMod 3) : ℕ := lpvk 4 g0 g1 g2 g3 c0 c1 c2

/-- The pointwise form of the identity `9 q(c) = −4 n² + …` (only `≥` is needed). -/
lemma pt_ineq : ∀ w0 w1 w2 w3 c0 c1 c2 : ZMod 3, w0 + w1 + w2 + w3 = 0 →
    4 ≤ (if w0 = c0 then 1 else 0) + (if w1 = c1 then 1 else 0) + (if w2 = c2 then 1 else 0) +
      (if w3 = -c0 - c1 - c2 then 1 else 0) +
      (if w0 - w1 = c0 - c1 then 1 else 0) + (if w0 - w2 = c0 - c2 then 1 else 0) +
      (if w0 - w3 = c0 - (-c0 - c1 - c2) then 1 else 0) +
      (if w1 - w2 = c1 - c2 then 1 else 0) + (if w1 - w3 = c1 - (-c0 - c1 - c2) then 1 else 0) +
      (if w2 - w3 = c2 - (-c0 - c1 - c2) then 1 else 0) +
      (if w0 + w1 = c0 + c1 then 1 else 0) + (if w0 + w2 = c0 + c2 then 1 else 0) +
      (if w0 + w3 = c0 + (-c0 - c1 - c2) then 1 else 0) := by
  decide +kernel

lemma lpvk_three (g0 g1 g2 g3 : ZMod 3 → ℕ) (c0 c1 c2 : ZMod 3) :
    lpvk 12 (fun u => 3 * g0 u) (fun u => 3 * g1 u) (fun u => 3 * g2 u) (fun u => 3 * g3 u) c0 c1 c2
      = 9 * lpv g0 g1 g2 g3 c0 c1 c2 := by
  simp only [lpv, lpvk, corr, conv, S3]; ring

lemma conv_three (x y : ZMod 3 → ℕ) (s : ZMod 3) :
    conv (fun u => 3 * x u) (fun u => 3 * y u) s = 9 * conv x y s := by
  simp only [conv, S3]; ring

def tf (t : ℕ × ℕ × ℕ) (u : ZMod 3) : ℕ := if u = 0 then t.1 else if u = 1 then t.2.1 else t.2.2

def z3l : List (ZMod 3) := [0, 1, 2]

def cands : List (ℕ × ℕ × ℕ) :=
  [(4,0,0), (0,4,0), (0,0,4), (3,1,0), (3,0,1), (1,3,0), (0,3,1), (1,0,3), (0,1,3),
   (2,2,0), (2,0,2), (0,2,2), (2,1,1), (1,2,1), (1,1,2)]

def chk (g0 g1 g2 g3 : ZMod 3 → ℕ) : Bool :=
  z3l.all (fun s => conv g0 g1 s == conv g2 g3 (-s) && conv g0 g2 s == conv g1 g3 (-s) &&
    conv g0 g3 s == conv g1 g2 (-s)) &&
  z3l.all (fun c0 => z3l.all fun c1 => z3l.all fun c2 => Nat.ble 64 (lpv g0 g1 g2 g3 c0 c1 c2))

def isConc (t : ℕ × ℕ × ℕ) : Bool := t == (4,0,0) || t == (0,4,0) || t == (0,0,4)

/-- peak of a function `J + x^u` -/
def peak (t : ℕ × ℕ × ℕ) : Option (ZMod 3) :=
  if t = (2,1,1) then some 0 else if t = (1,2,1) then some 1 else if t = (1,1,2) then some 2
  else none

def concl (t0 t1 t2 t3 : ℕ × ℕ × ℕ) : Bool :=
  (isConc t0 && isConc t1 && isConc t2 && isConc t3) ||
  (match peak t0, peak t1, peak t2, peak t3 with
   | some u0, some u1, some u2, some u3 => decide (u0 + u1 + u2 + u3 = 0)
   | _, _, _, _ => false)

set_option maxRecDepth 100000 in
theorem lp_table : (cands.all fun t0 => cands.all fun t1 => cands.all fun t2 => cands.all fun t3 =>
    !chk (tf t0) (tf t1) (tf t2) (tf t3) || concl t0 t1 t2 t3) = true := by
  decide +kernel

lemma tf_eq (g : ZMod 3 → ℕ) : tf (g 0, g 1, g 2) = g := by
  funext u
  have h10 : (1 : ZMod 3) ≠ 0 := by decide
  have h20 : (2 : ZMod 3) ≠ 0 := by decide
  have h21 : (2 : ZMod 3) ≠ 1 := by decide
  rcases z3_cases u with rfl | rfl | rfl <;> simp [tf, h10, h20, h21]

lemma mem_cands (a b c : ℕ) (h : a + b + c = 4) : (a, b, c) ∈ cands := by
  obtain rfl : c = 4 - a - b := by omega
  have ha : a ≤ 4 := by omega
  have hb : b ≤ 4 := by omega
  interval_cases a <;> interval_cases b <;> first | omega | decide

/-- `g` is concentrated at one point. -/
def Conc (g : ZMod 3 → ℕ) : Prop := ∃ z, ∀ c, c ≠ z → g c = 0

/-- `g = J + x^u`. -/
def Is211 (g : ZMod 3 → ℕ) (u : ZMod 3) : Prop := ∀ c, g c = if c = u then 2 else 1

lemma conc_spec (g : ZMod 3 → ℕ) (h : isConc (g 0, g 1, g 2) = true) : Conc g := by
  simp only [isConc, Bool.or_eq_true, beq_iff_eq, Prod.mk.injEq] at h
  rcases h with (⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩) | ⟨h0, h1, h2⟩
  · refine ⟨0, fun c hc => ?_⟩
    rcases z3_cases c with rfl | rfl | rfl
    · exact absurd rfl hc
    · exact h1
    · exact h2
  · refine ⟨1, fun c hc => ?_⟩
    rcases z3_cases c with rfl | rfl | rfl
    · exact h0
    · exact absurd rfl hc
    · exact h2
  · refine ⟨2, fun c hc => ?_⟩
    rcases z3_cases c with rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact absurd rfl hc

lemma peak_spec (g : ZMod 3 → ℕ) (u : ZMod 3) (h : peak (g 0, g 1, g 2) = some u) : Is211 g u := by
  unfold peak at h
  split_ifs at h with h1 h2 h3
  · obtain rfl : (0 : ZMod 3) = u := by simpa using h
    simp only [Prod.mk.injEq] at h1
    intro c
    rcases z3_cases c with rfl | rfl | rfl
    · simpa using h1.1
    · rw [if_neg (by decide)]; exact h1.2.1
    · rw [if_neg (by decide)]; exact h1.2.2
  · obtain rfl : (1 : ZMod 3) = u := by simpa using h
    simp only [Prod.mk.injEq] at h2
    intro c
    rcases z3_cases c with rfl | rfl | rfl
    · rw [if_neg (by decide)]; exact h2.1
    · simpa using h2.2.1
    · rw [if_neg (by decide)]; exact h2.2.2
  · obtain rfl : (2 : ZMod 3) = u := by simpa using h
    simp only [Prod.mk.injEq] at h3
    intro c
    rcases z3_cases c with rfl | rfl | rfl
    · rw [if_neg (by decide)]; exact h3.1
    · rw [if_neg (by decide)]; exact h3.2.1
    · simpa using h3.2.2

/-- **Proposition 3.3 for `(p, m) = (3, 4)`.** -/
theorem lp_main (g0 g1 g2 g3 : ZMod 3 → ℕ)
    (s0 : S3 g0 = 4) (s1 : S3 g1 = 4) (s2 : S3 g2 = 4) (s3 : S3 g3 = 4)
    (hc1 : ∀ s, conv g0 g1 s = conv g2 g3 (-s)) (hc2 : ∀ s, conv g0 g2 s = conv g1 g3 (-s))
    (hc3 : ∀ s, conv g0 g3 s = conv g1 g2 (-s))
    (hn : ∀ c0 c1 c2, 64 ≤ lpv g0 g1 g2 g3 c0 c1 c2) :
    (Conc g0 ∧ Conc g1 ∧ Conc g2 ∧ Conc g3) ∨
    ∃ u0 u1 u2 u3, u0 + u1 + u2 + u3 = 0 ∧ Is211 g0 u0 ∧ Is211 g1 u1 ∧ Is211 g2 u2 ∧ Is211 g3 u3 := by
  have T := lp_table
  rw [List.all_eq_true] at T
  have T0 := T _ (mem_cands _ _ _ s0)
  rw [List.all_eq_true] at T0
  have T1 := T0 _ (mem_cands _ _ _ s1)
  rw [List.all_eq_true] at T1
  have T2 := T1 _ (mem_cands _ _ _ s2)
  rw [List.all_eq_true] at T2
  have T3 := T2 _ (mem_cands _ _ _ s3)
  rw [tf_eq, tf_eq, tf_eq, tf_eq] at T3
  have hchk : chk g0 g1 g2 g3 = true := by
    simp [chk, z3l, hc1, hc2, hc3, hn]
  rw [hchk] at T3
  simp only [Bool.not_true, Bool.false_or, concl, Bool.or_eq_true, Bool.and_eq_true] at T3
  rcases T3 with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ | h
  · exact Or.inl ⟨conc_spec _ h0, conc_spec _ h1, conc_spec _ h2, conc_spec _ h3⟩
  · right
    cases p0 : peak (g0 0, g0 1, g0 2) with
    | none => simp [p0] at h
    | some u0 =>
      cases p1 : peak (g1 0, g1 1, g1 2) with
      | none => simp [p0, p1] at h
      | some u1 =>
        cases p2 : peak (g2 0, g2 1, g2 2) with
        | none => simp [p0, p1, p2] at h
        | some u2 =>
          cases p3 : peak (g3 0, g3 1, g3 2) with
          | none => simp [p0, p1, p2, p3] at h
          | some u3 =>
            simp only [p0, p1, p2, p3, decide_eq_true_eq] at h
            exact ⟨u0, u1, u2, u3, h, peak_spec _ _ p0, peak_spec _ _ p1, peak_spec _ _ p2,
              peak_spec _ _ p3⟩

end MC.LP
