import MC.NetP

/-!
# The word table for a prime `p` (generalizes `Tab7`)

`TabHyp p`: four functions `h_i = μ_i + p G_i` (`μ_i + ∑ G_i = 4`), not constant, with the three
convolution identities and all second-moment inequalities (`moment`), are all concentrated at one
point or all `3 + p δ`. This is a finite statement about `p`.

`tabHyp_of`: `TabHyp p` follows from two Boolean tables (`shiftOK` for every candidate, and
`mainOK`), which `decide +kernel` checks for a given `p`. The data (`groups`, `certs`) come from
`cert4p/genp.py`.
-/

open Finset

namespace MC

/-- **The word table for `p`.** -/
def TabHyp (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ h : Fin 4 → ZMod p → ℤ,
    (∀ i, ∃ (μ : ℕ) (G : ZMod p → ℕ), (∀ u, h i u = μ + p * G u) ∧ μ + ∑ u, G u = 4) →
    (∀ i, ¬ ∀ s, h i s = h i 0) →
    (∀ i j k l : Fin 4, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l → ∀ s,
      CycP.conv (h i) (h j) s = CycP.conv (h k) (h l) (-s)) →
    (∀ (r : ZMod p) (b : Fin 4 → ZMod p) (v : ℤ), (v : ZMod p) = -(r * ∑ i, b i) →
      0 ≤ ProjectivePlane.mov ((4 * p : ℕ) : ℤ) (p : ℤ) (ProjectivePlane.mo1 r (h 0) (b 0))
        (ProjectivePlane.mo1 r (h 1) (b 1)) (ProjectivePlane.mo1 r (h 2) (b 2))
        (ProjectivePlane.mo1 r (h 3) (b 3)) (ProjectivePlane.mo2 r (h 0) (b 0))
        (ProjectivePlane.mo2 r (h 1) (b 1)) (ProjectivePlane.mo2 r (h 2) (b 2))
        (ProjectivePlane.mo2 r (h 3) (b 3)) v) →
    (∀ i, ∃ z, h i z = ((4 * p : ℕ) : ℤ)) ∨ (∀ i u, ((h i u : ℤ) : ZMod p) = 3)

namespace TabP

variable (p : ℕ)

def zl : List (ZMod p) := List.map (fun i : ℕ => ((i : ℕ) : ZMod p)) (List.range p)

lemma mem_zl [NeZero p] (u : ZMod p) : u ∈ zl p := by
  unfold zl
  rw [List.mem_map]
  exact ⟨u.val, List.mem_range.2 (ZMod.val_lt u), ZMod.natCast_zmod_val u⟩

lemma sum_range_univ [NeZero p] {M : Type*} [AddCommMonoid M] (f : ZMod p → M) :
    ∑ u, f u = ∑ i ∈ range p, f (i : ZMod p) := by
  symm
  apply Finset.sum_nbij' (s := range p) (t := univ) (fun i : ℕ => ((i : ℕ) : ZMod p))
    (fun u : ZMod p => u.val)
  · intros; exact mem_univ _
  · intro u _; exact Finset.mem_range.2 (ZMod.val_lt u)
  · intro i hi; exact ZMod.val_cast_of_lt (Finset.mem_range.1 hi)
  · intro u _; exact ZMod.natCast_zmod_val u
  · intro i _; rfl

lemma list_sum_range {M : Type*} [AddCommMonoid M] (g : ℕ → M) :
    ((List.range p).map g).sum = ∑ i ∈ range p, g i := by
  classical
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]

def SL (f : ZMod p → ℤ) : ℤ := ((zl p).map f).sum

lemma sum_SL [NeZero p] (f : ZMod p → ℤ) : ∑ u, f u = SL p f := by
  unfold SL zl
  rw [List.map_map, list_sum_range, sum_range_univ]
  rfl

/-- A list of `p` numbers as a function. -/
def tf (l : List ℕ) (u : ZMod p) : ℤ := ((l.getD u.val 0 : ℕ) : ℤ)

def cv (x y : ZMod p → ℤ) (s : ZMod p) : ℤ := SL p fun u => x u * y (s - u)

def co (x : ZMod p → ℤ) (d : ZMod p) : ℤ := SL p fun c => x c * x (c + d)

lemma cv_eq [Fact p.Prime] (x y : ZMod p → ℤ) (s : ZMod p) : CycP.conv x y s = cv p x y s :=
  sum_SL p _

lemma co_eq [Fact p.Prime] (x : ZMod p → ℤ) (d : ZMod p) : CycP.corr x d = co p x d := sum_SL p _

def key (x : ZMod p → ℤ) : List ℤ :=
  (List.range ((p - 1) / 2)).map fun d => co p x ((d + 1 : ℕ) : ZMod p) - co p x 0

/-- The compositions of `t` into `n` parts. -/
def comps : ℕ → ℕ → List (List ℕ)
  | t, 0 => if t = 0 then [[]] else []
  | t, n + 1 => (List.range (t + 1)).flatMap fun a => (comps (t - a) n).map (a :: ·)

lemma mem_comps : ∀ (n : ℕ) (l : List ℕ) (t : ℕ), l.length = n → l.sum = t → l ∈ comps t n
  | 0, l, t, hl, hs => by
    rw [List.length_eq_zero_iff] at hl
    subst hl
    simp only [List.sum_nil] at hs
    subst hs
    simp [comps]
  | n + 1, l, t, hl, hs => by
    obtain ⟨a, l', rfl⟩ : ∃ a l', l = a :: l' := by
      cases l with
      | nil => simp at hl
      | cons a l' => exact ⟨a, l', rfl⟩
    simp only [List.length_cons, add_left_inj] at hl
    simp only [List.sum_cons] at hs
    simp only [comps, List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨a, by omega, l', mem_comps n l' (t - a) hl (by omega), rfl⟩

/-- All `h = μ + p G` with `μ ≤ 3`, `μ + ∑ G = 4`. -/
def cands : List (List ℕ) :=
  (List.range 4).flatMap fun μ => (comps (4 - μ) p).map fun G => G.map fun x => μ + p * x

def grp (groups : List (List ℤ × List (List ℕ))) (k : List ℤ) : List (List ℕ) :=
  ((groups.find? fun g => g.1 = k).map Prod.snd).getD []

/-- Every candidate is a translate of a representative in the group of its key. -/
def shiftOK (groups : List (List ℤ × List (List ℕ))) (l : List ℕ) : Bool :=
  (grp groups (key p (tf p l))).any fun c => (zl p).any fun e => (zl p).all fun u =>
    decide (tf p l u = tf p c (u - e))

/-- The convolution identities for translates with total translation `E`. -/
def chk (c0 c1 c2 c3 : ZMod p → ℤ) (E : ZMod p) : Bool :=
  ((zl p).all fun s => decide (cv p c0 c1 s = cv p c2 c3 (-s - E))) &&
  ((zl p).all fun s => decide (cv p c0 c2 s = cv p c1 c3 (-s - E))) &&
  ((zl p).all fun s => decide (cv p c0 c3 s = cv p c1 c2 (-s - E)))

def lam (r b c : ZMod p) : ℤ := ((r * (c - b)).val : ℤ)

def m1 (r : ZMod p) (h : ZMod p → ℤ) (b : ZMod p) : ℤ := SL p fun c => h c * lam p r b c

def m2 (r : ZMod p) (h : ZMod p → ℤ) (b : ZMod p) : ℤ := SL p fun c => h c * lam p r b c ^ 2

/-- The largest `v ≡ −r (∑ b + E)` with `4 p v ≤ mt`. -/
def vof (r bs : ZMod p) (mt : ℤ) : ℤ :=
  ((-(r * bs)).val : ℤ) + p * ((mt - (4 * p : ℕ) * ((-(r * bs)).val : ℤ)) / ((4 * p : ℕ) * p))

lemma vof_cong [NeZero p] (r bs : ZMod p) (mt : ℤ) : ((vof p r bs mt : ℤ) : ZMod p) = -(r * bs) := by
  unfold vof
  push_cast
  rw [ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]

def test (c0 c1 c2 c3 : ZMod p → ℤ) (E r b0 b1 b2 b3 : ZMod p) : Bool :=
  decide (ProjectivePlane.mov ((4 * p : ℕ) : ℤ) p (m1 p r c0 b0) (m1 p r c1 b1) (m1 p r c2 b2)
    (m1 p r c3 b3) (m2 p r c0 b0) (m2 p r c1 b1) (m2 p r c2 b2) (m2 p r c3 b3)
    (vof p r (b0 + b1 + b2 + b3 + E) (m1 p r c0 b0 + m1 p r c1 b1 + m1 p r c2 b2 + m1 p r c3 b3))
      < 0)

def gz (t : List ℕ) (i : ℕ) : ZMod p := ((t.getD i 0 : ℕ) : ZMod p)

def kill (certs : List (List ℕ)) (c0 c1 c2 c3 : ZMod p → ℤ) (E : ZMod p) : Bool :=
  certs.any fun t => test p c0 c1 c2 c3 E (gz p t 0) (gz p t 1) (gz p t 2) (gz p t 3) (gz p t 4)

def isP (l : List ℕ) : Bool := l == (4 * p) :: List.replicate (p - 1) 0

def isT (l : List ℕ) : Bool := l == (p + 3) :: List.replicate (p - 1) 3

def fin4 (q : List ℕ → Bool) (c0 c1 c2 c3 : List ℕ) : Bool := q c0 && q c1 && q c2 && q c3

def mainOK (groups : List (List ℤ × List (List ℕ))) (certs : List (List ℕ)) : Bool :=
  groups.all fun g => g.2.all fun c0 => g.2.all fun c1 => g.2.all fun c2 =>
    g.2.all fun c3 => (zl p).all fun E => !chk p (tf p c0) (tf p c1) (tf p c2) (tf p c3) E ||
      (fin4 (isP p) c0 c1 c2 c3 || (fin4 (isT p) c0 c1 c2 c3 ||
        kill p certs (tf p c0) (tf p c1) (tf p c2) (tf p c3) E))

/-! ## From the tables to `TabHyp p` -/

variable {p} [hp : Fact p.Prime]

lemma getD_range_map (g : ℕ → ℕ) {i : ℕ} (hi : i < p) :
    ((List.range p).map g).getD i 0 = g i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

lemma form_rep (groups : List (List ℤ × List (List ℕ)))
    (hS : (cands p).all (shiftOK p groups) = true) (h : ZMod p → ℤ)
    (hf : ∃ (μ : ℕ) (G : ZMod p → ℕ), (∀ u, h u = μ + p * G u) ∧ μ + ∑ u, G u = 4)
    (nc : ¬ ∀ s, h s = h 0) :
    ∃ c ∈ grp groups (key p h), ∃ e, ∀ u, h u = tf p c (u - e) := by
  obtain ⟨μ, G, hG, hs⟩ := hf
  have hμ : μ < 4 := by
    by_contra hc
    apply nc
    have : ∀ u, G u = 0 := fun u =>
      (Finset.sum_eq_zero_iff.1 (by omega : ∑ u, G u = 0)) u (mem_univ u)
    intro s; rw [hG, hG, this, this]
  set l := List.map (fun i : ℕ => G ((i : ℕ) : ZMod p)) (List.range p) with hl
  have hlen : l.length = p := by simp [hl]
  have hsum : l.sum = 4 - μ := by
    rw [hl, list_sum_range, ← sum_range_univ]; omega
  have hm : l ∈ comps (4 - μ) p := mem_comps p l _ hlen hsum
  have hm' : (l.map fun x => μ + p * x) ∈ cands p :=
    List.mem_flatMap.2 ⟨μ, List.mem_range.2 hμ, List.mem_map.2 ⟨_, hm, rfl⟩⟩
  have ht : tf p (l.map fun x => μ + p * x) = h := by
    funext u
    have e1 : (l.map fun x => μ + p * x) =
        List.map (fun i : ℕ => μ + p * G ((i : ℕ) : ZMod p)) (List.range p) := by
      rw [hl, List.map_map]; rfl
    unfold tf
    rw [e1, getD_range_map _ (ZMod.val_lt u), ZMod.natCast_zmod_val, hG]
    push_cast; ring
  have := List.all_eq_true.1 hS _ hm'
  unfold shiftOK at this
  rw [ht] at this
  simp only [List.any_eq_true, List.all_eq_true, decide_eq_true_eq] at this
  obtain ⟨c, hc, e, -, h'⟩ := this
  exact ⟨c, hc, e, fun u => h' u (mem_zl p u)⟩

lemma conv_shift {x y x' y' : ZMod p → ℤ} {e f : ZMod p} (hx : ∀ u, x u = x' (u - e))
    (hy : ∀ u, y u = y' (u - f)) (s : ZMod p) : CycP.conv x y s = CycP.conv x' y' (s - e - f) := by
  unfold CycP.conv
  rw [← Equiv.sum_comp (Equiv.subRight e) (fun u => x' u * y' (s - e - f - u))]
  apply Finset.sum_congr rfl
  intro u _
  rw [hx, hy]
  simp only [Equiv.subRight_apply]
  rw [show s - e - f - (u - e) = s - u - f by ring]

lemma mo1_shift {x x' : ZMod p → ℤ} {e : ZMod p} (hx : ∀ u, x u = x' (u - e)) (r b : ZMod p) :
    ProjectivePlane.mo1 r x (b + e) = m1 p r x' b := by
  unfold ProjectivePlane.mo1 m1
  rw [← sum_SL, ← Equiv.sum_comp (Equiv.subRight e) (fun c => x' c * lam p r b c)]
  apply Finset.sum_congr rfl
  intro u _
  rw [hx]
  simp only [Equiv.subRight_apply, ProjectivePlane.lamp, lam]
  rw [show u - (b + e) = u - e - b by ring]

lemma mo2_shift {x x' : ZMod p → ℤ} {e : ZMod p} (hx : ∀ u, x u = x' (u - e)) (r b : ZMod p) :
    ProjectivePlane.mo2 r x (b + e) = m2 p r x' b := by
  unfold ProjectivePlane.mo2 m2
  rw [← sum_SL, ← Equiv.sum_comp (Equiv.subRight e) (fun c => x' c * lam p r b c ^ 2)]
  apply Finset.sum_congr rfl
  intro u _
  rw [hx]
  simp only [Equiv.subRight_apply, ProjectivePlane.lamp, lam]
  rw [show u - (b + e) = u - e - b by ring]

lemma tfT (y : ZMod p) : ((tf p ((p + 3) :: List.replicate (p - 1) 3) y : ℤ) : ZMod p) = 3 := by
  unfold tf
  have hv := ZMod.val_lt y
  rcases Nat.eq_zero_or_pos y.val with h | h
  · rw [h]; simp
  · obtain ⟨j, hj⟩ : ∃ j, y.val = j + 1 := ⟨y.val - 1, by omega⟩
    rw [hj, List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    rw [if_pos (by omega)]
    simp

theorem tabHyp_of (groups : List (List ℤ × List (List ℕ))) (certs : List (List ℕ))
    (hS : (cands p).all (shiftOK p groups) = true) (hM : mainOK p groups certs = true) :
    TabHyp p := by
  intro h hf nc hc hmo
  have hk : ∀ i, key p (h i) = key p (h 0) := by
    intro i
    have := CycP.homometric h nc hc i 0
    simp only [co_eq] at this
    unfold key
    apply List.map_congr_left
    intro d _
    rw [this]
  choose c hc' e he using fun i => form_rep groups hS (h i) (hf i) (nc i)
  simp only [hk] at hc'
  obtain ⟨g, hg, hgk⟩ : ∃ g ∈ groups, grp groups (key p (h 0)) = g.2 := by
    have h0 := hc' 0
    unfold grp at h0 ⊢
    cases hq : groups.find? fun g => g.1 = key p (h 0) with
    | none => rw [hq] at h0; simp at h0
    | some g => exact ⟨g, List.mem_of_find?_eq_some hq, by simp⟩
  rw [hgk] at hc'
  have T := hM
  unfold mainOK at T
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
  have T := T (e 0 + e 1 + e 2 + e 3) (mem_zl p _)
  have hchk : chk p (tf p (c 0)) (tf p (c 1)) (tf p (c 2)) (tf p (c 3)) (e 0 + e 1 + e 2 + e 3) =
      true := by
    have P : ∀ i j k l : Fin 4, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
        e 0 + e 1 + e 2 + e 3 = e i + e j + e k + e l → ∀ s,
        cv p (tf p (c i)) (tf p (c j)) s =
          cv p (tf p (c k)) (tf p (c l)) (-s - (e 0 + e 1 + e 2 + e 3)) := by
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
    rw [he i, this, sub_self]
    simp [tf]
  · right
    intro i u
    have := four _ T i
    simp only [isT, beq_iff_eq] at this
    rw [he i, this]
    exact tfT _
  · exfalso
    simp only [kill, List.any_eq_true] at T
    obtain ⟨t, -, T⟩ := T
    simp only [test, decide_eq_true_eq] at T
    refine absurd T (not_lt.2 ?_)
    have := hmo (gz p t 0) ![gz p t 1 + e 0, gz p t 2 + e 1, gz p t 3 + e 2, gz p t 4 + e 3] _
      ((vof_cong p (gz p t 0) (gz p t 1 + gz p t 2 + gz p t 3 + gz p t 4 +
        (e 0 + e 1 + e 2 + e 3)) (m1 p (gz p t 0) (tf p (c 0)) (gz p t 1) +
        m1 p (gz p t 0) (tf p (c 1)) (gz p t 2) + m1 p (gz p t 0) (tf p (c 2)) (gz p t 3) +
        m1 p (gz p t 0) (tf p (c 3)) (gz p t 4))).trans (by
          rw [Fin.sum_univ_four]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          ring))
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mo1_shift (he 0),
      mo1_shift (he 1), mo1_shift (he 2), mo1_shift (he 3), mo2_shift (he 0), mo2_shift (he 1),
      mo2_shift (he 2), mo2_shift (he 3)] at this
    exact this

end TabP

end MC
