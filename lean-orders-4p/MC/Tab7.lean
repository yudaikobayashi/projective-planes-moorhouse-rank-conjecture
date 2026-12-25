import MC.NetP

/-!
# Words with multiplicities constant mod 7 (replaces Prop. 3.3 for `(7, 4)` and §6.5)

`tab7`: let `h_0, …, h_3 : F_7 → ℕ` have sum 28, be constant mod 7 but not constant, satisfy the
three convolution identities of §3.3, be homometric, and satisfy the second-moment inequalities
(`moment`). Then all `h_i` are concentrated at one point, or all `h_i` are `3 + 7 δ`.

Up to translations there are 29 homometry classes, 3563 quadruples to look at, 157 of them satisfy
the convolution identities, and 10 moment inequalities exclude all but the two shapes above. The
kernel checks this (`decide +kernel`). No linear program and no SAT solver is used.
-/

open Finset

namespace MC.Tab7

instance fact_prime_seven : Fact (Nat.Prime 7) := ⟨by norm_num⟩

lemma z7_cases (u : ZMod 7) : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 := by
  revert u; decide

lemma sum_z7 {M : Type*} [AddCommMonoid M] (f : ZMod 7 → M) :
    ∑ u, f u = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := Fin.sum_univ_seven f

def S7 (f : ZMod 7 → ℤ) : ℤ := f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6

lemma sum_S7 (f : ZMod 7 → ℤ) : ∑ u, f u = S7 f := sum_z7 f

def z7l : List (ZMod 7) := [0, 1, 2, 3, 4, 5, 6]

lemma mem_z7l (u : ZMod 7) : u ∈ z7l := by revert u; decide

/-- A list of 7 numbers as a function. -/
def tf (l : List ℕ) (u : ZMod 7) : ℤ := ((l.getD u.val 0 : ℕ) : ℤ)

def cv (x y : ZMod 7 → ℤ) (s : ZMod 7) : ℤ := S7 fun u => x u * y (s - u)

def co (x : ZMod 7 → ℤ) (d : ZMod 7) : ℤ := S7 fun c => x c * x (c + d)

lemma cv_eq (x y : ZMod 7 → ℤ) (s : ZMod 7) : CycP.conv x y s = cv x y s := sum_S7 _

lemma co_eq (x : ZMod 7 → ℤ) (d : ZMod 7) : CycP.corr x d = co x d := sum_S7 _

def key (x : ZMod 7 → ℤ) : ℤ × ℤ × ℤ := (co x 1 - co x 0, co x 2 - co x 0, co x 3 - co x 0)

def groups : List ((ℤ × ℤ × ℤ) × List (List ℕ)) :=
  [((-784, -784, -784), [[28, 0, 0, 0, 0, 0, 0]]),
   ((-343, -490, -490), [[21, 0, 0, 0, 0, 0, 7], [21, 7, 0, 0, 0, 0, 0]]),
   ((-196, -392, -392), [[14, 14, 0, 0, 0, 0, 0]]),
   ((-490, -343, -490), [[21, 0, 0, 0, 0, 7, 0], [21, 0, 7, 0, 0, 0, 0]]),
   ((-147, -196, -294), [[14, 0, 0, 0, 0, 7, 7], [14, 7, 7, 0, 0, 0, 0]]),
   ((-98, -245, -294), [[14, 7, 0, 0, 0, 0, 7]]),
   ((-392, -196, -392), [[14, 0, 14, 0, 0, 0, 0]]),
   ((-490, -490, -343), [[21, 0, 0, 0, 7, 0, 0], [21, 0, 0, 7, 0, 0, 0]]),
   ((-196, -245, -196), [[14, 0, 0, 0, 7, 0, 7], [14, 7, 0, 7, 0, 0, 0]]),
   ((-196, -196, -245), [[14, 7, 0, 0, 0, 7, 0], [14, 0, 7, 0, 0, 0, 7]]),
   ((-245, -196, -196), [[14, 0, 0, 0, 7, 7, 0], [14, 0, 7, 7, 0, 0, 0]]),
   ((-49, -98, -147), [[7, 7, 7, 7, 0, 0, 0], [8, 8, 8, 1, 1, 1, 1]]),
   ((-392, -392, -196), [[14, 0, 0, 14, 0, 0, 0]]),
   ((-196, -294, -147), [[14, 0, 0, 7, 0, 0, 7], [14, 7, 0, 0, 7, 0, 0]]),
   ((-294, -147, -196), [[14, 0, 0, 7, 0, 7, 0], [14, 0, 7, 0, 7, 0, 0]]),
   ((-98, -98, -98), [[7, 7, 7, 0, 0, 7, 0], [7, 7, 7, 0, 7, 0, 0], [8, 8, 1, 1, 1, 8, 1], [8, 8, 1, 8, 1, 1, 1]]),
   ((-294, -98, -245), [[14, 0, 7, 0, 0, 7, 0]]),
   ((-245, -294, -98), [[14, 0, 0, 7, 7, 0, 0]]),
   ((-98, -147, -49), [[7, 7, 0, 7, 7, 0, 0], [8, 8, 1, 1, 8, 1, 1]]),
   ((-147, -49, -98), [[7, 7, 0, 7, 0, 7, 0], [8, 1, 8, 1, 8, 1, 1]]),
   ((-441, -441, -441), [[22, 1, 1, 1, 1, 1, 1]]),
   ((-147, -245, -245), [[15, 1, 1, 1, 1, 1, 8], [15, 8, 1, 1, 1, 1, 1]]),
   ((-245, -147, -245), [[15, 1, 1, 1, 1, 8, 1], [15, 1, 8, 1, 1, 1, 1]]),
   ((-245, -245, -147), [[15, 1, 1, 1, 8, 1, 1], [15, 1, 1, 8, 1, 1, 1]]),
   ((-196, -196, -196), [[16, 2, 2, 2, 2, 2, 2]]),
   ((-49, -98, -98), [[9, 9, 2, 2, 2, 2, 2]]),
   ((-98, -49, -98), [[9, 2, 9, 2, 2, 2, 2]]),
   ((-98, -98, -49), [[9, 2, 2, 9, 2, 2, 2]]),
   ((-49, -49, -49), [[10, 3, 3, 3, 3, 3, 3]])]

def certs : List (List (ZMod 7)) :=
  [[1, 5, 6, 6, 6],
   [2, 5, 5, 1, 5],
   [1, 6, 5, 0, 6],
   [1, 5, 6, 1, 6],
   [3, 0, 4, 2, 2],
   [2, 6, 4, 6, 6],
   [3, 2, 4, 6, 6],
   [2, 3, 2, 6, 6],
   [3, 0, 0, 2, 4],
   [1, 5, 0, 0, 0]]

/-- The compositions of `t` into 7 parts. -/
def comps (t : ℕ) : List (List ℕ) :=
  (List.range (t + 1)).flatMap fun a => (List.range (t + 1 - a)).flatMap fun b =>
    (List.range (t + 1 - a - b)).flatMap fun c => (List.range (t + 1 - a - b - c)).flatMap fun d =>
      (List.range (t + 1 - a - b - c - d)).flatMap fun e =>
        (List.range (t + 1 - a - b - c - d - e)).map fun f =>
          [a, b, c, d, e, f, t - a - b - c - d - e - f]

lemma mem_comps (t a b c d e f g : ℕ) (h : a + b + c + d + e + f + g = t) :
    [a, b, c, d, e, f, g] ∈ comps t := by
  simp only [comps, List.mem_flatMap, List.mem_map, List.mem_range, List.cons.injEq]
  exact ⟨a, by omega, b, by omega, c, by omega, d, by omega, e, by omega, f, by omega,
    rfl, rfl, rfl, rfl, rfl, rfl, by omega, trivial⟩

/-- All `h = μ + 7 G` with `μ ≤ 3`, `μ + ∑ G = 4`. -/
def cands : List (List ℕ) :=
  (List.range 4).flatMap fun μ => (comps (4 - μ)).map fun G => G.map fun x => μ + 7 * x

def grp (k : ℤ × ℤ × ℤ) : List (List ℕ) := ((groups.find? fun g => g.1 = k).map Prod.snd).getD []

/-- Every candidate is a translate of a representative in the group of its key. -/
def shiftOK (l : List ℕ) : Bool :=
  (grp (key (tf l))).any fun c => z7l.any fun e => z7l.all fun u => decide (tf l u = tf c (u - e))

set_option maxRecDepth 1000000 in
theorem shift_table : cands.all shiftOK = true := by decide +kernel

/-- The convolution identities for translates with total translation `E`. -/
def chk (c0 c1 c2 c3 : ZMod 7 → ℤ) (E : ZMod 7) : Bool :=
  (z7l.all fun s => decide (cv c0 c1 s = cv c2 c3 (-s - E))) &&
  (z7l.all fun s => decide (cv c0 c2 s = cv c1 c3 (-s - E))) &&
  (z7l.all fun s => decide (cv c0 c3 s = cv c1 c2 (-s - E)))

def lam (r b c : ZMod 7) : ℤ := ((r * (c - b)).val : ℤ)

def m1 (r : ZMod 7) (h : ZMod 7 → ℤ) (b : ZMod 7) : ℤ := S7 fun c => h c * lam r b c

def m2 (r : ZMod 7) (h : ZMod 7 → ℤ) (b : ZMod 7) : ℤ := S7 fun c => h c * lam r b c ^ 2

/-- The largest `v ≡ −r (∑ b + E)` with `28 v ≤ mt`. -/
def vof (r bs : ZMod 7) (mt : ℤ) : ℤ :=
  ((-(r * bs)).val : ℤ) + 7 * ((mt - 28 * ((-(r * bs)).val : ℤ)) / 196)

lemma vof_cong (r bs : ZMod 7) (mt : ℤ) : ((vof r bs mt : ℤ) : ZMod 7) = -(r * bs) := by
  unfold vof
  push_cast
  have h7 : (7 : ZMod 7) = 0 := by decide
  rw [h7, zero_mul, add_zero, ZMod.natCast_zmod_val]

def test (c0 c1 c2 c3 : ZMod 7 → ℤ) (E r b0 b1 b2 b3 : ZMod 7) : Bool :=
  decide (ProjectivePlane.mov 28 7 (m1 r c0 b0) (m1 r c1 b1) (m1 r c2 b2) (m1 r c3 b3)
    (m2 r c0 b0) (m2 r c1 b1) (m2 r c2 b2) (m2 r c3 b3)
    (vof r (b0 + b1 + b2 + b3 + E) (m1 r c0 b0 + m1 r c1 b1 + m1 r c2 b2 + m1 r c3 b3)) < 0)

def kill (c0 c1 c2 c3 : ZMod 7 → ℤ) (E : ZMod 7) : Bool :=
  certs.any fun t => test c0 c1 c2 c3 E (t.getD 0 0) (t.getD 1 0) (t.getD 2 0) (t.getD 3 0)
    (t.getD 4 0)

def isP (l : List ℕ) : Bool := l == [28, 0, 0, 0, 0, 0, 0]

def isT (l : List ℕ) : Bool := l == [10, 3, 3, 3, 3, 3, 3]

def fin4 (q : List ℕ → Bool) (c0 c1 c2 c3 : List ℕ) : Bool := q c0 && q c1 && q c2 && q c3

set_option maxRecDepth 1000000 in
theorem main_table : (groups.all fun g => g.2.all fun c0 => g.2.all fun c1 => g.2.all fun c2 =>
    g.2.all fun c3 => z7l.all fun E => !chk (tf c0) (tf c1) (tf c2) (tf c3) E ||
      (fin4 isP c0 c1 c2 c3 || (fin4 isT c0 c1 c2 c3 || kill (tf c0) (tf c1) (tf c2) (tf c3) E))) =
    true := by
  decide +kernel

/-! ## From the tables to the statement -/

/-- `h = μ + 7 G`, `μ + ∑ G = 4`. -/
def Form (h : ZMod 7 → ℤ) : Prop :=
  ∃ (μ : ℕ) (G : ZMod 7 → ℕ), (∀ u, h u = μ + 7 * G u) ∧ μ + ∑ u, G u = 4

lemma form_rep (h : ZMod 7 → ℤ) (hf : Form h) (nc : ¬ ∀ s, h s = h 0) :
    ∃ c ∈ grp (key h), ∃ e, ∀ u, h u = tf c (u - e) := by
  obtain ⟨μ, G, hG, hs⟩ := hf
  rw [sum_z7] at hs
  have hμ : μ < 4 := by
    by_contra hc
    apply nc
    have : ∀ u, G u = 0 := by
      intro u
      rcases z7_cases u with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    intro s; rw [hG, hG, this, this]
  have hm : [G 0, G 1, G 2, G 3, G 4, G 5, G 6] ∈ comps (4 - μ) := mem_comps _ _ _ _ _ _ _ _ (by omega)
  have hm' : ([G 0, G 1, G 2, G 3, G 4, G 5, G 6].map fun x => μ + 7 * x) ∈ cands :=
    List.mem_flatMap.2 ⟨μ, List.mem_range.2 hμ, List.mem_map.2 ⟨_, hm, rfl⟩⟩
  have ht : tf ([G 0, G 1, G 2, G 3, G 4, G 5, G 6].map fun x => μ + 7 * x) = h := by
    funext u
    have : tf ([G 0, G 1, G 2, G 3, G 4, G 5, G 6].map fun x => μ + 7 * x) u =
        ((μ + 7 * G u : ℕ) : ℤ) := by
      rcases z7_cases u with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [this, hG]; push_cast; rfl
  have := List.all_eq_true.1 shift_table _ hm'
  unfold shiftOK at this
  rw [ht] at this
  simp only [List.any_eq_true, List.all_eq_true, decide_eq_true_eq] at this
  obtain ⟨c, hc, e, -, h'⟩ := this
  exact ⟨c, hc, e, fun u => h' u (mem_z7l u)⟩

lemma conv_shift {x y x' y' : ZMod 7 → ℤ} {e f : ZMod 7} (hx : ∀ u, x u = x' (u - e))
    (hy : ∀ u, y u = y' (u - f)) (s : ZMod 7) : CycP.conv x y s = CycP.conv x' y' (s - e - f) := by
  unfold CycP.conv
  rw [← Equiv.sum_comp (Equiv.subRight e) (fun u => x' u * y' (s - e - f - u))]
  apply Finset.sum_congr rfl
  intro u _
  rw [hx, hy]
  simp only [Equiv.subRight_apply]
  rw [show s - e - f - (u - e) = s - u - f by ring]

lemma mo1_shift {x x' : ZMod 7 → ℤ} {e : ZMod 7} (hx : ∀ u, x u = x' (u - e)) (r b : ZMod 7) :
    ProjectivePlane.mo1 r x (b + e) = m1 r x' b := by
  unfold ProjectivePlane.mo1 m1
  rw [← sum_S7, ← Equiv.sum_comp (Equiv.subRight e) (fun c => x' c * lam r b c)]
  apply Finset.sum_congr rfl
  intro u _
  rw [hx]
  simp only [Equiv.subRight_apply, ProjectivePlane.lamp, lam]
  rw [show u - (b + e) = u - e - b by ring]

lemma mo2_shift {x x' : ZMod 7 → ℤ} {e : ZMod 7} (hx : ∀ u, x u = x' (u - e)) (r b : ZMod 7) :
    ProjectivePlane.mo2 r x (b + e) = m2 r x' b := by
  unfold ProjectivePlane.mo2 m2
  rw [← sum_S7, ← Equiv.sum_comp (Equiv.subRight e) (fun c => x' c * lam r b c ^ 2)]
  apply Finset.sum_congr rfl
  intro u _
  rw [hx]
  simp only [Equiv.subRight_apply, ProjectivePlane.lamp, lam]
  rw [show u - (b + e) = u - e - b by ring]

theorem tab7 (h : Fin 4 → ZMod 7 → ℤ) (hf : ∀ i, Form (h i)) (nc : ∀ i, ¬ ∀ s, h i s = h i 0)
    (hc : ∀ i j k l : Fin 4, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l → ∀ s,
      CycP.conv (h i) (h j) s = CycP.conv (h k) (h l) (-s))
    (hmo : ∀ (r : ZMod 7) (b : Fin 4 → ZMod 7) (v : ℤ), (v : ZMod 7) = -(r * ∑ i, b i) →
      0 ≤ ProjectivePlane.mov 28 7 (ProjectivePlane.mo1 r (h 0) (b 0))
        (ProjectivePlane.mo1 r (h 1) (b 1)) (ProjectivePlane.mo1 r (h 2) (b 2))
        (ProjectivePlane.mo1 r (h 3) (b 3)) (ProjectivePlane.mo2 r (h 0) (b 0))
        (ProjectivePlane.mo2 r (h 1) (b 1)) (ProjectivePlane.mo2 r (h 2) (b 2))
        (ProjectivePlane.mo2 r (h 3) (b 3)) v) :
    (∀ i, ∃ z, h i z = 28) ∨ (∀ i u, ((h i u : ℤ) : ZMod 7) = 3) := by
  have hk : ∀ i, key (h i) = key (h 0) := by
    intro i
    have := CycP.homometric h nc hc i 0
    simp only [co_eq] at this
    simp only [key, this]
  choose c hc' e he using fun i => form_rep (h i) (hf i) (nc i)
  simp only [hk] at hc'
  -- the group
  obtain ⟨g, hg, hgk⟩ : ∃ g ∈ groups, grp (key (h 0)) = g.2 := by
    have h0 := hc' 0
    unfold grp at h0 ⊢
    cases hq : groups.find? fun g => g.1 = key (h 0) with
    | none => rw [hq] at h0; simp at h0
    | some g => exact ⟨g, List.mem_of_find?_eq_some hq, by simp⟩
  rw [hgk] at hc'
  have T := main_table
  rw [List.all_eq_true] at T
  have T := T g hg
  rw [List.all_eq_true] at T
  have T := T _ (hc' 0)
  rw [List.all_eq_true] at T
  have T := T _ (hc' 1)
  rw [List.all_eq_true] at T
  have T := T _ (hc' 2)
  rw [List.all_eq_true] at T
  have T := T _ (hc' 3)
  rw [List.all_eq_true] at T
  have T := T (e 0 + e 1 + e 2 + e 3) (mem_z7l _)
  have hchk : chk (tf (c 0)) (tf (c 1)) (tf (c 2)) (tf (c 3)) (e 0 + e 1 + e 2 + e 3) = true := by
    have P : ∀ i j k l : Fin 4, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
        e 0 + e 1 + e 2 + e 3 = e i + e j + e k + e l → ∀ s,
        cv (tf (c i)) (tf (c j)) s = cv (tf (c k)) (tf (c l)) (-s - (e 0 + e 1 + e 2 + e 3)) := by
      intro i j k l h1 h2 h3 h4 h5 h6 hE s
      have := hc i j k l h1 h2 h3 h4 h5 h6 (s + e i + e j)
      rw [conv_shift (he i) (he j), conv_shift (he k) (he l), cv_eq, cv_eq] at this
      rw [hE]
      convert this using 2 <;> ring
    simp only [chk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    exact ⟨⟨fun s _ => P 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by ring) s,
      fun s _ => P 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by ring) s⟩,
      fun s _ => P 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by ring) s⟩
  rw [hchk, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.or_eq_true] at T
  have four : ∀ q : List ℕ → Bool, fin4 q (c 0) (c 1) (c 2) (c 3) = true → ∀ i, q (c i) = true := by
    intro q hq
    simp only [fin4, Bool.and_eq_true] at hq
    intro i
    fin_cases i
    · exact hq.1.1.1
    · exact hq.1.1.2
    · exact hq.1.2
    · exact hq.2
  rcases T with T | T | T
  · left
    intro i
    have := four _ T i
    simp only [isP, beq_iff_eq] at this
    refine ⟨e i, ?_⟩
    rw [he i, this, sub_self]; rfl
  · right
    intro i u
    have := four _ T i
    simp only [isT, beq_iff_eq] at this
    rw [he i, this]
    generalize u - e i = y
    revert y; decide
  · exfalso
    simp only [kill, List.any_eq_true] at T
    obtain ⟨t, -, T⟩ := T
    simp only [test, decide_eq_true_eq] at T
    refine absurd T (not_lt.2 ?_)
    have := hmo (t.getD 0 0) ![t.getD 1 0 + e 0, t.getD 2 0 + e 1, t.getD 3 0 + e 2,
      t.getD 4 0 + e 3] _ ((vof_cong (t.getD 0 0) (t.getD 1 0 + t.getD 2 0 + t.getD 3 0 +
        t.getD 4 0 + (e 0 + e 1 + e 2 + e 3)) (m1 (t.getD 0 0) (tf (c 0)) (t.getD 1 0) +
        m1 (t.getD 0 0) (tf (c 1)) (t.getD 2 0) + m1 (t.getD 0 0) (tf (c 2)) (t.getD 3 0) +
        m1 (t.getD 0 0) (tf (c 3)) (t.getD 4 0))).trans (by
          rw [Fin.sum_univ_four]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          ring))
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mo1_shift (he 0),
      mo1_shift (he 1), mo1_shift (he 2), mo1_shift (he 3), mo2_shift (he 0), mo2_shift (he 1),
      mo2_shift (he 2), mo2_shift (he 3)] at this
    exact this

end MC.Tab7
