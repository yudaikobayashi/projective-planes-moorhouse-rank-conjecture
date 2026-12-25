import MC.Pat5Cert

/-!
# The support patterns for `p = 5` (Prop. 6.2), proved from a checked certificate

`pattern`: if `NB` satisfies the rules (F1), (F2), (R), there is a line `Λ = ⟨d, e⟩` of the
coefficient space such that `NB i a` holds exactly for the `a` in the plane `⟨Λ, e_i⟩`.
-/

open scoped Classical

namespace MC.Pat5

open Rup

lemma idx_spec' : ∀ (i : Fin 4) (a b c d : ZMod 5), nz i (v4 a b c d) = true →
    idx i (v4 a b c d) < 31 ∧ ∃ s : ZMod 5, s ≠ 0 ∧ ∀ j : Fin 4, j ≠ i →
      v4 a b c d j = s * vec i (idx i (v4 a b c d)) j := by
  decide +kernel

lemma idx_spec (i : Fin 4) (a : V) (h : nz i a = true) :
    idx i a < 31 ∧ ∃ s : ZMod 5, s ≠ 0 ∧ ∀ j : Fin 4, j ≠ i → a j = s * vec i (idx i a) j := by
  have := idx_spec' i (a 0) (a 1) (a 2) (a 3)
  rw [v4_eta] at this
  exact this h

lemma nz_false (i : Fin 4) (a : V) (h : ¬ nz i a = true) : ∀ j, j ≠ i → a j = 0 := by
  intro j hj
  fin_cases i <;> fin_cases j <;> simp_all [nz]

set_option maxRecDepth 100000 in
theorem axs_len : axs.length = 1330 := by decide +kernel

set_option maxRecDepth 100000 in
theorem axs_ok : axFrom Ax.ok Ax.clause tr axs 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem prf_ok : checkFrom tr prf 1330 = true := by decide +kernel

/-- The assignment. -/
noncomputable def tau (NB : Fin 4 → V → Prop) (v : Nat) : Bool :=
  decide (NB ⟨v / 31 % 4, Nat.mod_lt _ (by norm_num)⟩
    (vec ⟨v / 31 % 4, Nat.mod_lt _ (by norm_num)⟩ (v % 31)))

lemma tau_var (NB : Fin 4 → V → Prop) (i : Fin 4) (k : Nat) (hk : k < 31) :
    tau NB (var i k) = decide (NB i (vec i k)) := by
  have hi := i.2
  have e1 : (⟨var i k / 31 % 4, Nat.mod_lt _ (by norm_num)⟩ : Fin 4) = i := by
    apply Fin.ext; show var i k / 31 % 4 = i.val; unfold var; omega
  have e2 : var i k % 31 = k := by unfold var; omega
  unfold tau
  rw [e1, e2]

lemma lin_apply (f h : V) (s : ZMod 5) (j : Fin 4) : lin f h s j = f j + s * h j := by
  fin_cases j <;> rfl

lemma dot_congr {n a b : V} {i : Fin 4} {c : ZMod 5} (hn : n i = 0)
    (h : ∀ j, j ≠ i → a j = c * b j) : dot n a = c * dot n b := by
  have e : ∀ x : V, dot n x = ∑ j, n j * x j := fun x => by rw [Fin.sum_univ_four]; rfl
  rw [e, e, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j = i
  · subst hj; rw [hn]; ring
  · rw [h j hj]; ring

structure Lam.Good (L : Lam) : Prop where
  nd : ∀ i, dot (L.n i) L.d = 0
  ne : ∀ i, dot (L.n i) L.e = 0
  nz : ∀ i, L.n i i = 0
  nn : ∀ i j, i ≠ j → L.n i j ≠ 0
  minor : ∀ i j, i ≠ j → L.d i * L.e j - L.d j * L.e i ≠ 0

lemma mem4 (i : Fin 4) : i ∈ ([0, 1, 2, 3] : List (Fin 4)) := by revert i; decide

lemma good_spec (L : Lam) (h : L.good = true) : L.Good := by
  simp only [Lam.good, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
  refine ⟨fun i => (h.1 i (mem4 i)).1.1, fun i => (h.1 i (mem4 i)).1.2, fun i => ?_,
    fun i j hij => ?_, fun i j hij => ?_⟩
  · have := (h.1 i (mem4 i)).2 i (mem4 i)
    simpa using this
  · have := (h.1 i (mem4 i)).2 j (mem4 j)
    simpa [hij] using this
  · have := h.2 i (mem4 i) j (mem4 j)
    simpa [hij] using this

/-- **Proposition 6.2 for `p = 5`.** -/
theorem pattern (NB : Fin 4 → V → Prop)
    (hs : ∀ (i : Fin 4) (a b : V) (c : ZMod 5), c ≠ 0 → (∀ j, j ≠ i → a j = c * b j) →
      (NB i a ↔ NB i b))
    (f1 : ∀ i j, i ≠ j → ¬ NB i (unit j))
    (f2 : ∀ (i : Fin 4) (f h : V), NB i h ∨ ∃ s, NB i (lin f h s))
    (r : ∀ (a : V) (i j : Fin 4), i ≠ j → NB i a → NB j a → ∀ k, NB k a) :
    ∃ L : Lam, L.Good ∧ ∀ i a, NB i a ↔ dot (L.n i) a = 0 := by
  by_contra hno
  have hidx : ∀ i a, nz i a = true → (tau NB (var i (idx i a)) = true ↔ NB i a) := by
    intro i a h
    obtain ⟨h1, s, hs0, h2⟩ := idx_spec i a h
    rw [tau_var NB i _ h1, decide_eq_true_eq]
    exact (hs i a _ s hs0 h2).symm
  have hidx' : ∀ i a, nz i a = true → (tau NB (var i (idx i a)) = false ↔ ¬ NB i a) := by
    intro i a h
    rw [← hidx i a h]; simp
  have NB0 : ∀ i a, nz i a = false → NB i a := by
    intro i a h
    have h0 := nz_false i a (by simp [h])
    rcases f2 i (fun _ => 0) (fun _ => 0) with h | ⟨s, h⟩
    · exact (hs i a _ 1 one_ne_zero (fun j hj => by simp [h0 j hj])).2 h
    · exact (hs i a _ 1 one_ne_zero (fun j hj => by simp [h0 j hj, lin_apply])).2 h
  refine Rup.check_sound (τ := tau NB) ?_ axs 1330 axs_len (by norm_num) prf axs_ok prf_ok
  intro ax hok
  cases ax with
  | f1 i j =>
    simp only [Ax.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
    exact sat_mk_neg (v := var i (idx i (unit j))) (by simp [Ax.lits])
      ((hidx' i _ hok.2).2 (f1 i j hok.1))
  | f2 i p q =>
    simp only [Ax.ok, Bool.and_eq_true] at hok
    obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := hok
    rcases f2 i (vec i p) (vec i q) with h | ⟨s, h⟩
    · exact sat_mk_pos (v := var i (idx i (vec i q))) (by simp [Ax.lits]) ((hidx i _ h0).2 h)
    · rcases z5_cases s with rfl | rfl | rfl | rfl | rfl
      · exact sat_mk_pos (v := var i (idx i (lin (vec i p) (vec i q) 0))) (by simp [Ax.lits])
          ((hidx i _ h1).2 h)
      · exact sat_mk_pos (v := var i (idx i (lin (vec i p) (vec i q) 1))) (by simp [Ax.lits])
          ((hidx i _ h2).2 h)
      · exact sat_mk_pos (v := var i (idx i (lin (vec i p) (vec i q) 2))) (by simp [Ax.lits])
          ((hidx i _ h3).2 h)
      · exact sat_mk_pos (v := var i (idx i (lin (vec i p) (vec i q) 3))) (by simp [Ax.lits])
          ((hidx i _ h4).2 h)
      · exact sat_mk_pos (v := var i (idx i (lin (vec i p) (vec i q) 4))) (by simp [Ax.lits])
          ((hidx i _ h5).2 h)
  | r a b c d i j k =>
    simp only [Ax.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨hij, hi⟩, hj⟩, hk⟩ := hok
    by_cases h1 : NB i (v4 a b c d)
    · by_cases h2 : NB j (v4 a b c d)
      · exact sat_mk_pos (v := var k (idx k (v4 a b c d))) (by simp [Ax.lits])
          ((hidx k _ hk).2 (r _ i j hij h1 h2 k))
      · exact sat_mk_neg (v := var j (idx j (v4 a b c d))) (by simp [Ax.lits])
          ((hidx' j _ hj).2 h2)
    · exact sat_mk_neg (v := var i (idx i (v4 a b c d))) (by simp [Ax.lits])
        ((hidx' i _ hi).2 h1)
  | blk L =>
    have hg := good_spec L hok
    by_contra hc
    apply hno
    refine ⟨L, hg, ?_⟩
    have key : ∀ (i : Fin 4) (k : Nat), k < 31 → (NB i (vec i k) ↔ dot (L.n i) (vec i k) = 0) := by
      intro i k hk
      have hm : (if dot (L.n i) (vec i k) = 0 then 2 * var i k + 1 else 2 * var i k) ∈
          (Ax.blk L).lits := by
        simp only [Ax.lits, List.mem_flatMap, List.mem_map]
        exact ⟨i, mem4 i, k, List.mem_range.2 hk, rfl⟩
      constructor
      · intro h
        by_contra h0
        rw [if_neg h0] at hm
        exact hc (sat_mk_pos hm (by rw [tau_var NB i k hk]; simpa using h))
      · intro h0
        by_contra h
        rw [if_pos h0] at hm
        exact hc (sat_mk_neg hm (by rw [tau_var NB i k hk]; simpa using h))
    intro i a
    cases hz : nz i a with
    | false =>
      have h0 := nz_false i a (by simp [hz])
      refine ⟨fun _ => ?_, fun _ => NB0 i a hz⟩
      rw [dot_congr (b := a) (c := 0) (hg.nz i) (fun j hj => by simp [h0 j hj]), zero_mul]
    | true =>
      obtain ⟨h1, s, hs0, h2⟩ := idx_spec i a hz
      rw [hs i a _ s hs0 h2, key i _ h1, dot_congr (hg.nz i) h2]
      simp [hs0]

end MC.Pat5
