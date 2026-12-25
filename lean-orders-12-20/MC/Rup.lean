import Mathlib

/-!
# A faster verified RUP checker (bit masks, static clause tree)

Literals are natural numbers: `2 * v` is the variable `v`, `2 * v + 1` its negation. A clause is
the bit mask of its literals. All clauses (axioms first, then lemmas) are stored in a binary tree
`Tr`, in heap order; the lemma `j` may only use clauses with a smaller index, so nothing has to be
inserted. A list of hints is one natural number (digits to the base 4096). All arithmetic is done
by the kernel's `Nat` operations. `check_sound`: if the clauses with index `< A` are satisfied by
`τ`, the check succeeds and the last lemma is empty, there is a contradiction.
-/

namespace MC.Rup

/-- Evaluate `x` to a numeral before continuing. -/
noncomputable def force {α : Type} (x : Nat) (k : Nat → α) : α := Nat.rec (k 0) (fun n _ => k (n + 1)) x

lemma force_eq {α : Type} (x : Nat) (k : Nat → α) : force x k = k x := by cases x <;> rfl

inductive Tr
  | lf
  | nd (c : Nat) (l r : Tr)

/-- Clause number `n`; the tautology `{0, 1}` if there is none. -/
noncomputable def get (t : Tr) : Nat → Nat :=
  Tr.rec (fun _ => 3) (fun c _ _ gl gr n =>
    bif Nat.beq n 0 then c else
      force (n / 2) fun m => bif Nat.beq (n % 2) 1 then gl m else gr (m - 1)) t

def litVal (τ : Nat → Bool) (l : Nat) : Bool := if l % 2 = 0 then τ (l / 2) else !τ (l / 2)

def lneg (l : Nat) : Nat := bif Nat.beq (l % 2) 0 then l + 1 else l - 1

/-- The clause (bit mask) `D` is satisfied by `τ`. -/
def Sat (τ : Nat → Bool) (D : Nat) : Prop := ∃ l, D.testBit l = true ∧ litVal τ l = true

lemma litVal_lneg (τ : Nat → Bool) (l : Nat) : litVal τ (lneg l) = !litVal τ l := by
  unfold litVal lneg
  by_cases h : l % 2 = 0
  · have h1 : (l + 1) % 2 ≠ 0 := by omega
    have h2 : (l + 1) / 2 = l / 2 := by omega
    simp [h, h1, h2]
  · have h1 : (l - 1) % 2 = 0 := by omega
    have h2 : (l - 1) / 2 = l / 2 := by omega
    have h3 : l % 2 = 1 := by omega
    simp [h1, h2, h3]

/-- Unit propagation along the hints `hs` (fuel = number of hints), with the mask `M` of the
literals known to be false. -/
noncomputable def rup (t : Tr) (j : Nat) (fuel : Nat) : Nat → Nat → Bool :=
  Nat.rec (fun _ _ => false) (fun _ ih M hs =>
    force (hs % 4096) fun h =>
      bif Nat.blt h j then
        force (get t h) fun D =>
          force (D ^^^ (D &&& M)) fun r =>
            bif Nat.beq r 0 then true else
              force (Nat.log2 r) fun l =>
                bif Nat.beq r (2 ^ l) then
                  force (M ||| 2 ^ (lneg l)) fun M' => force (hs / 4096) fun hs' => ih M' hs'
                else false
      else false) fuel

/-- Check the lemmas `j, j + 1, …`; the last one must be empty. -/
noncomputable def checkFrom (t : Tr) (prf : List (Nat × Nat)) : Nat → Bool :=
  List.rec (fun j => Nat.beq (get t (j - 1)) 0) (fun p _ ih j =>
    rup t j p.1 (get t j) p.2 && force (j + 1) fun j' => ih j') prf

lemma rup_succ (t : Tr) (j k M hs : Nat) : rup t j (k + 1) M hs =
    (bif Nat.blt (hs % 4096) j then
        bif Nat.beq (get t (hs % 4096) ^^^ (get t (hs % 4096) &&& M)) 0 then true else
          bif Nat.beq (get t (hs % 4096) ^^^ (get t (hs % 4096) &&& M))
              (2 ^ (Nat.log2 (get t (hs % 4096) ^^^ (get t (hs % 4096) &&& M)))) then
            rup t j k (M ||| 2 ^ (lneg (Nat.log2 (get t (hs % 4096) ^^^ (get t (hs % 4096) &&& M)))))
              (hs / 4096)
          else false
      else false) := by
  have e : rup t j (k + 1) M hs = force (hs % 4096) fun h =>
      bif Nat.blt h j then
        force (get t h) fun D =>
          force (D ^^^ (D &&& M)) fun r =>
            bif Nat.beq r 0 then true else
              force (Nat.log2 r) fun l =>
                bif Nat.beq r (2 ^ l) then
                  force (M ||| 2 ^ (lneg l)) fun M' => force (hs / 4096) fun hs' =>
                    rup t j k M' hs'
                else false
      else false := rfl
  rw [e]
  simp only [force_eq]

/-- `τ` makes every literal of the mask `M` false. -/
def Falsifies (τ : Nat → Bool) (M : Nat) : Prop := ∀ l, M.testBit l = true → litVal τ l = false

lemma testBit_rem (D M l : Nat) :
    (D ^^^ (D &&& M)).testBit l = (D.testBit l && !M.testBit l) := by
  rw [Nat.testBit_xor, Nat.testBit_and]
  cases D.testBit l <;> cases M.testBit l <;> rfl

lemma rup_sound {τ : Nat → Bool} {t : Tr} {j : Nat} (ht : ∀ i < j, Sat τ (get t i)) :
    ∀ (k M hs : Nat), Falsifies τ M → rup t j k M hs = true → False := by
  intro k
  induction k with
  | zero => intro M hs _ h; exact absurd h (by simp [rup])
  | succ k ih =>
    intro M hs hM h
    rw [rup_succ] at h
    cases hj : Nat.blt (hs % 4096) j with
    | false => rw [hj] at h; simp at h
    | true =>
      have hj' : hs % 4096 < j := by
        have := hj
        unfold Nat.blt at this
        exact Nat.le_of_ble_eq_true this
      obtain ⟨l, hl, hv⟩ := ht _ hj'
      have hMl : M.testBit l = false := by
        by_contra hc
        have := hM l (by simpa using hc)
        rw [hv] at this; exact absurd this (by simp)
      have hr : (get t (hs % 4096) ^^^ (get t (hs % 4096) &&& M)).testBit l = true := by
        rw [testBit_rem, hl, hMl]; rfl
      rw [hj, Bool.cond_true] at h
      generalize get t (hs % 4096) ^^^ (get t (hs % 4096) &&& M) = r at h hr
      cases h0 : Nat.beq r 0 with
      | true =>
        have := Nat.eq_of_beq_eq_true h0
        rw [this] at hr; simp at hr
      | false =>
        rw [h0, Bool.cond_false] at h
        cases h1 : Nat.beq r (2 ^ Nat.log2 r) with
        | false => rw [h1] at h; simp at h
        | true =>
          rw [h1, Bool.cond_true] at h
          have e := Nat.eq_of_beq_eq_true h1
          have hll : Nat.log2 r = l := by
            rw [e, Nat.testBit_two_pow] at hr
            simpa using hr
          refine ih _ _ ?_ h
          intro m hm
          rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow] at hm
          rcases hm with hm | hm
          · exact hM m hm
          · have : lneg (Nat.log2 r) = m := by simpa using hm
            rw [← this, hll, litVal_lneg, hv]; rfl

lemma checkFrom_sound {τ : Nat → Bool} {t : Tr} : ∀ (prf : List (Nat × Nat)) (j : Nat),
    0 < j → (∀ i < j, Sat τ (get t i)) → checkFrom t prf j = true → False := by
  intro prf
  induction prf with
  | nil =>
    intro j hj ht h
    have h' : Nat.beq (get t (j - 1)) 0 = true := h
    obtain ⟨l, hl, -⟩ := ht (j - 1) (by omega)
    rw [Nat.eq_of_beq_eq_true h'] at hl
    simp at hl
  | cons p prf ih =>
    intro j hj ht h
    have h' : (rup t j p.1 (get t j) p.2 && force (j + 1) fun j' => checkFrom t prf j') = true := h
    rw [force_eq, Bool.and_eq_true] at h'
    refine ih (j + 1) (by omega) ?_ h'.2
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact ht i hi
    · by_contra hc
      refine rup_sound ht _ _ _ ?_ h'.1
      intro l hl
      by_contra hv
      exact hc ⟨l, hl, by simpa using hv⟩

/-- Check that the clauses `j, j + 1, …` are `cl a` for the descriptors `a` of the list, all `ok`. -/
noncomputable def axFrom {α : Type} (ok : α → Bool) (cl : α → Nat) (t : Tr) (axs : List α) : Nat → Bool :=
  List.rec (fun _ => true) (fun a _ ih j =>
    ok a && (Nat.beq (get t j) (cl a) && force (j + 1) fun j' => ih j')) axs

lemma axFrom_sound {α : Type} {ok : α → Bool} {cl : α → Nat} {t : Tr} {τ : Nat → Bool}
    (hs : ∀ a, ok a = true → Sat τ (cl a)) : ∀ (axs : List α) (j : Nat),
    axFrom ok cl t axs j = true → ∀ i, j ≤ i → i < j + axs.length → Sat τ (get t i) := by
  intro axs
  induction axs with
  | nil => intro j _ i h1 h2; simp at h2; omega
  | cons a axs ih =>
    intro j h i h1 h2
    have h' : (ok a && (Nat.beq (get t j) (cl a) && force (j + 1) fun j' => axFrom ok cl t axs j'))
      = true := h
    rw [force_eq, Bool.and_eq_true, Bool.and_eq_true] at h'
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · rw [Nat.eq_of_beq_eq_true h'.2.1]; exact hs a h'.1
    · exact ih (j + 1) h'.2.2 i h1 (by simp at h2; omega)

/-- **Soundness.** -/
theorem check_sound {α : Type} {ok : α → Bool} {cl : α → Nat} {t : Tr} {τ : Nat → Bool}
    (hs : ∀ a, ok a = true → Sat τ (cl a)) (axs : List α) (A : Nat) (hA : axs.length = A)
    (h0 : 0 < A) (prf : List (Nat × Nat)) (h1 : axFrom ok cl t axs 0 = true)
    (h2 : checkFrom t prf A = true) : False :=
  checkFrom_sound prf A h0
    (fun i hi => axFrom_sound hs axs 0 h1 i (Nat.zero_le _) (by omega)) h2

lemma sat_pos {τ : Nat → Bool} {D v : Nat} (h : D.testBit (2 * v) = true) (hv : τ v = true) :
    Sat τ D := ⟨2 * v, h, by
  have h1 : 2 * v % 2 = 0 := by omega
  have h2 : 2 * v / 2 = v := by omega
  simp [litVal, h1, h2, hv]⟩

lemma sat_neg {τ : Nat → Bool} {D v : Nat} (h : D.testBit (2 * v + 1) = true) (hv : τ v = false) :
    Sat τ D := ⟨2 * v + 1, h, by
  have h2 : (2 * v + 1) / 2 = v := by omega
  simp [litVal, h2, hv]⟩

/-- The mask of a list of literals. -/
def mk (c : List Nat) : Nat := c.foldl (fun m l => m ||| 2 ^ l) 0

lemma testBit_mk (c : List Nat) (l : Nat) : (mk c).testBit l = true ↔ l ∈ c := by
  have gen : ∀ (c : List Nat) (m : Nat),
      (c.foldl (fun m l => m ||| 2 ^ l) m).testBit l = true ↔ m.testBit l = true ∨ l ∈ c := by
    intro c
    induction c with
    | nil => intro m; simp
    | cons a c ih =>
      intro m
      rw [List.foldl_cons, ih, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow]
      simp only [decide_eq_true_eq, List.mem_cons]
      constructor
      · rintro ((h | h) | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h.symm)
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h.symm)
        · exact Or.inr h
  unfold mk
  rw [gen]; simp

lemma sat_mk_pos {τ : Nat → Bool} {c : List Nat} {v : Nat} (h : 2 * v ∈ c) (hv : τ v = true) :
    Sat τ (mk c) := sat_pos ((testBit_mk _ _).2 h) hv

lemma sat_mk_neg {τ : Nat → Bool} {c : List Nat} {v : Nat} (h : 2 * v + 1 ∈ c)
    (hv : τ v = false) : Sat τ (mk c) := sat_neg ((testBit_mk _ _).2 h) hv

end MC.Rup
