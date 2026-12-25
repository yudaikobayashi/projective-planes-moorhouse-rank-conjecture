import Mathlib

/-!
# A small verified RUP checker

Literals are natural numbers: `2 * v` is the variable `v`, `2 * v + 1` its negation. A proof is a
list of lemmas, each with hints (positions in the clause database, newest first); a lemma is
accepted if unit propagation along the hints, starting from the negation of the lemma, reaches a
conflict. The set of literals made true is kept as a bit mask. `check_sound`: if the check
succeeds and ends with the empty clause, no assignment satisfies all the initial clauses.

The check is run by the kernel (`decide +kernel`), so nothing outside the three standard axioms is
used.
-/

namespace MC.Sat

abbrev Clause := List Nat

def litVal (τ : Nat → Bool) (l : Nat) : Bool := if l % 2 = 0 then τ (l / 2) else !τ (l / 2)

def lneg (l : Nat) : Nat := if l % 2 = 0 then l + 1 else l - 1

def clauseSat (τ : Nat → Bool) (c : Clause) : Bool := c.any (litVal τ)

lemma litVal_lneg (τ : Nat → Bool) (l : Nat) : litVal τ (lneg l) = !litVal τ l := by
  unfold litVal lneg
  by_cases h : l % 2 = 0
  · have h1 : (l + 1) % 2 ≠ 0 := by omega
    have h2 : (l + 1) / 2 = l / 2 := by omega
    simp [h, h1, h2]
  · have h1 : (l - 1) % 2 = 0 := by omega
    have h2 : (l - 1) / 2 = l / 2 := by omega
    simp [h, h1, h2]

def setBit (T u : Nat) : Nat := T ||| (1 <<< u)

lemma testBit_setBit (T u l : Nat) : (setBit T u).testBit l = (T.testBit l || decide (u = l)) := by
  unfold setBit
  rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]

/-- Literals of `D` that are not made false by `T`. -/
def remaining (T : Nat) (D : Clause) : Clause := D.filter (fun l => !T.testBit (lneg l))

def rup (db : List Clause) : Nat → List Nat → Bool
  | _, [] => false
  | T, h :: hs =>
    match db[h]? with
    | none => false
    | some D =>
      match remaining T D with
      | [] => true
      | [u] => rup db (setBit T u) hs
      | _ => false

def initT (C : Clause) : Nat := C.foldl (fun T l => setBit T (lneg l)) 0

def checkProof (db : List Clause) : List (Clause × List Nat) → Bool
  | [] => (match db with | [] :: _ => true | _ => false)
  | (C, hs) :: rest => rup db (initT C) hs && checkProof (C :: db) rest

/-- `τ` makes every literal of the mask `T` true. -/
def Models (τ : Nat → Bool) (T : Nat) : Prop := ∀ l, T.testBit l = true → litVal τ l = true

lemma models_setBit {τ : Nat → Bool} {T u : Nat} (h : Models τ T) (hu : litVal τ u = true) :
    Models τ (setBit T u) := by
  intro l hl
  rw [testBit_setBit] at hl
  rcases Bool.or_eq_true _ _ ▸ hl with h1 | h1
  · exact h l h1
  · have : u = l := by simpa using h1
    exact this ▸ hu

lemma exists_remaining {τ : Nat → Bool} {T : Nat} (h : Models τ T) {D : Clause}
    (hD : clauseSat τ D = true) : ∃ l ∈ remaining T D, litVal τ l = true := by
  obtain ⟨l, hl, hv⟩ := List.any_eq_true.1 hD
  refine ⟨l, ?_, hv⟩
  simp only [remaining, List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true]
  refine ⟨hl, ?_⟩
  by_contra hc
  have ht : T.testBit (lneg l) = true := by simpa using hc
  have := h _ ht
  rw [litVal_lneg, hv] at this
  simp at this

lemma rup_sound {τ : Nat → Bool} {db : List Clause} (hdb : ∀ c ∈ db, clauseSat τ c = true) :
    ∀ (hs : List Nat) (T : Nat), Models τ T → rup db T hs = true → False := by
  intro hs
  induction hs with
  | nil => intro T _ h; simp [rup] at h
  | cons h hs ih =>
    intro T hT hr
    unfold rup at hr
    cases hD : db[h]? with
    | none => simp [hD] at hr
    | some D =>
      simp only [hD] at hr
      have hmem : D ∈ db := List.mem_of_getElem? hD
      obtain ⟨l, hl, hv⟩ := exists_remaining hT (hdb D hmem)
      cases hrem : remaining T D with
      | nil => rw [hrem] at hl; simp at hl
      | cons u t =>
        cases t with
        | nil =>
          rw [hrem] at hl hr
          have : l = u := by simpa using hl
          subst this
          exact ih _ (models_setBit hT hv) hr
        | cons _ _ => rw [hrem] at hr; simp at hr

lemma models_initT {τ : Nat → Bool} (C : Clause) (hC : clauseSat τ C = false) :
    Models τ (initT C) := by
  have gen : ∀ (C : Clause) (T : Nat), Models τ T → (∀ l ∈ C, litVal τ l = false) →
      Models τ (C.foldl (fun T l => setBit T (lneg l)) T) := by
    intro C
    induction C with
    | nil => intro T hT _; exact hT
    | cons l C ih =>
      intro T hT hl
      simp only [List.foldl_cons]
      apply ih
      · apply models_setBit hT
        rw [litVal_lneg, hl l (by simp)]; rfl
      · intro l' hl'; exact hl l' (by simp [hl'])
  apply gen C 0
  · intro l hl; simp at hl
  · intro l hl
    by_contra hc
    have : clauseSat τ C = true := List.any_eq_true.2 ⟨l, hl, by simpa using hc⟩
    rw [hC] at this; exact absurd this (by simp)

theorem check_sound {τ : Nat → Bool} : ∀ (prf : List (Clause × List Nat)) (db : List Clause),
    (∀ c ∈ db, clauseSat τ c = true) → checkProof db prf = true → False := by
  intro prf
  induction prf with
  | nil =>
    intro db hdb h
    match db, hdb, h with
    | [] :: _, hdb, _ =>
      have := hdb [] (by simp)
      simp [clauseSat] at this
  | cons s rest ih =>
    obtain ⟨C, hs⟩ := s
    intro db hdb h
    simp only [checkProof, Bool.and_eq_true] at h
    apply ih (C :: db) _ h.2
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · by_contra hC
      have hC' : clauseSat τ c = false := by simpa using hC
      exact rup_sound hdb hs _ (models_initT c hC') h.1
    · exact hdb c hc

end MC.Sat
