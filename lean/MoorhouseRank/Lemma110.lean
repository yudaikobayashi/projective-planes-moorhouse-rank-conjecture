import MoorhouseRank.Net

/-!
# Lemma 11.0: the relation space of a 3-net of order `n` has dimension `≤ 3` if `p² ∤ n`

The notes prove `dim R = 2 + dim Hom(L, F_p)` for a coordinatising loop `L` and then bound
`dim Hom(L, F_p) ≤ 1`. Here we argue directly on the net, without coordinatising: the relations
vanishing at the two lines through a base point `x₀` form a subspace of codimension `≤ 2`, and two
independent such relations `r, s` would give a map `F = (r, s)` from the lines to `F_p²` whose
fibre sizes are invariant under a subgroup `Per` of `F_p²` equal to the support of the fibre-size
function. Then `n = |Per| · c`; `p² ∤ n` forces `Per ≠ F_p²`, so a nonzero functional kills `F` on
family `0`, which makes a nontrivial combination of `r` and `s` zero.
-/

open Finset Module
open scoped Classical

namespace MoorhouseRank

/-- The periods of a function `f : W → ℕ` on a `ZMod p`-module. -/
noncomputable def periods (p : ℕ) [Fact p.Prime] {W : Type*} [AddCommGroup W] [Module (ZMod p) W]
    (f : W → ℕ) : Submodule (ZMod p) W where
  carrier := {g | ∀ t, f (t + g) = f t}
  add_mem' := by
    intro g g' hg hg' t
    have h1 : ∀ t, f (t + g) = f t := hg
    have h2 : ∀ t, f (t + g') = f t := hg'
    rw [← add_assoc, h2, h1]
  zero_mem' := by intro t; simp
  smul_mem' := by
    intro c g hg
    have h1 : ∀ t, f (t + g) = f t := hg
    have key : ∀ k : ℕ, ∀ t, f (t + k • g) = f t := by
      intro k
      induction k with
      | zero => intro t; simp
      | succ k ih => intro t; rw [succ_nsmul, ← add_assoc, h1, ih]
    intro t
    have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    have : c • g = c.val • g := by
      rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
    show f (t + c • g) = f t
    rw [this]
    exact key _ t

lemma mem_periods {p : ℕ} [Fact p.Prime] {W : Type*} [AddCommGroup W] [Module (ZMod p) W]
    {f : W → ℕ} {g : W} : g ∈ periods p f ↔ ∀ t, f (t + g) = f t := Iff.rfl

namespace ThreeNet

variable {X : Type*} {Y : Fin 3 → Type*} (N : ThreeNet X Y)
variable [Fintype X] [∀ i, Fintype (Y i)]

/-- Number of lines of family `i` on which `F` takes the value `v`. -/
noncomputable def cnt {W : Type*} [DecidableEq W] (F : (i : Fin 3) → Y i → W) (i : Fin 3) (v : W) : ℕ :=
  (univ.filter fun ℓ : Y i => F i ℓ = v).card

/-- The core counting argument. -/
theorem core {p : ℕ} [Fact p.Prime] (x₀ : X) {n : ℕ} (hn : Fintype.card (Y 2) = n)
    (hp2 : ¬ p ^ 2 ∣ n)
    (r s : (i : Fin 3) → Y i → ZMod p) (hr : r ∈ N.relations p) (hs : s ∈ N.relations p)
    (hr0 : r 0 (N.cls 0 x₀) = 0) (hr1 : r 1 (N.cls 1 x₀) = 0)
    (hs0 : s 0 (N.cls 0 x₀) = 0) (hs1 : s 1 (N.cls 1 x₀) = 0) :
    ∃ α β : ZMod p, (α ≠ 0 ∨ β ≠ 0) ∧ ∀ ℓ, α * r 0 ℓ + β * s 0 ℓ = 0 := by
  let F : (i : Fin 3) → Y i → ZMod p × ZMod p := fun i ℓ => (r i ℓ, s i ℓ)
  have hrel : ∀ x, F 0 (N.cls 0 x) + F 1 (N.cls 1 x) + F 2 (N.cls 2 x) = 0 := fun x =>
    Prod.ext (N.rel3 hr x) (N.rel3 hs x)
  have hA : ∀ (ℓ : Y 0) w, cnt F 1 w = cnt F 2 (-F 0 ℓ - w) := by
    intro ℓ w
    have e1 := N.card_on_line (i := 0) (j := 1) (by decide) ℓ (fun m => F 1 m = w)
    have e2 := N.card_on_line (i := 0) (j := 2) (by decide) ℓ (fun m => F 2 m = -F 0 ℓ - w)
    have e : (univ.filter fun x => N.cls 0 x = ℓ ∧ F 1 (N.cls 1 x) = w)
        = (univ.filter fun x => N.cls 0 x = ℓ ∧ F 2 (N.cls 2 x) = -F 0 ℓ - w) := by
      apply Finset.filter_congr
      intro x _
      have h := hrel x
      constructor
      · rintro ⟨h0, h1⟩
        refine ⟨h0, ?_⟩
        rw [h0, h1] at h
        linear_combination h
      · rintro ⟨h0, h2⟩
        refine ⟨h0, ?_⟩
        rw [h0, h2] at h
        linear_combination h
    unfold cnt
    rw [← e1, e, e2]
  have hB : ∀ (m : Y 1) u, cnt F 0 u = cnt F 2 (-u - F 1 m) := by
    intro m u
    have e1 := N.card_on_line (i := 1) (j := 0) (by decide) m (fun ℓ => F 0 ℓ = u)
    have e2 := N.card_on_line (i := 1) (j := 2) (by decide) m (fun k => F 2 k = -u - F 1 m)
    have e : (univ.filter fun x => N.cls 1 x = m ∧ F 0 (N.cls 0 x) = u)
        = (univ.filter fun x => N.cls 1 x = m ∧ F 2 (N.cls 2 x) = -u - F 1 m) := by
      apply Finset.filter_congr
      intro x _
      have h := hrel x
      constructor
      · rintro ⟨h1, h0⟩
        refine ⟨h1, ?_⟩
        rw [h1, h0] at h
        linear_combination h
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        rw [h1, h2] at h
        linear_combination h
    unfold cnt
    rw [← e1, e, e2]
  have hF0 : F 0 (N.cls 0 x₀) = 0 := Prod.ext hr0 hs0
  have hF1 : F 1 (N.cls 1 x₀) = 0 := Prod.ext hr1 hs1
  have hF2 : F 2 (N.cls 2 x₀) = 0 := by
    have := hrel x₀
    rw [hF0, hF1, zero_add, zero_add] at this
    exact this
  have hA0 : ∀ w, cnt F 1 w = cnt F 2 (-w) := by
    intro w; rw [hA (N.cls 0 x₀) w, hF0]; congr 1; abel
  have hB0 : ∀ u, cnt F 0 u = cnt F 2 (-u) := by
    intro u; rw [hB (N.cls 1 x₀) u, hF1]; congr 1; abel
  let a2 := cnt F 2
  let Per := periods p a2
  have hS0 : ∀ ℓ : Y 0, F 0 ℓ ∈ Per := by
    intro ℓ
    have : -F 0 ℓ ∈ Per := by
      intro t
      calc a2 (t + -F 0 ℓ) = cnt F 2 (-F 0 ℓ - -t) := by
              show cnt F 2 _ = _; congr 1; abel
        _ = cnt F 1 (-t) := (hA ℓ (-t)).symm
        _ = a2 t := by rw [hA0, neg_neg]
    simpa using Per.neg_mem this
  have hsupp : ∀ t, a2 t ≠ 0 → t ∈ Per := by
    intro t ht
    have h0 : cnt F 0 (-t) ≠ 0 := by rw [hB0, neg_neg]; exact ht
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, F 0 ℓ = -t := by
      by_contra hc
      push Not at hc
      apply h0
      unfold cnt
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro ℓ _
      exact hc ℓ
    have := Per.neg_mem (hS0 ℓ)
    rw [hℓ, neg_neg] at this
    exact this
  have hconst : ∀ g ∈ Per, a2 g = a2 0 := by
    intro g hg
    have := (mem_periods.1 hg) 0
    rwa [zero_add] at this
  have hpos : a2 0 ≠ 0 := by
    show (univ.filter fun ℓ : Y 2 => F 2 ℓ = 0).card ≠ 0
    rw [Finset.card_ne_zero]
    exact ⟨N.cls 2 x₀, by simp [hF2]⟩
  have hsum : n = Fintype.card Per * a2 0 := by
    rw [← hn, ← Finset.card_univ (α := Y 2),
      Finset.card_eq_sum_card_fiberwise (f := F 2) (t := univ) (by intro x _; simp)]
    have : ∀ v, (univ.filter fun ℓ : Y 2 => F 2 ℓ = v).card = if v ∈ Per then a2 0 else 0 := by
      intro v
      split_ifs with hv
      · exact hconst v hv
      · by_contra hc
        exact hv (hsupp v hc)
    simp only [this]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
      Fintype.card_subtype]
  have hcardPer : Fintype.card Per = p ^ finrank (ZMod p) Per := by
    rw [Module.card_eq_pow_finrank (K := ZMod p) (V := Per), ZMod.card]
  have hlt : finrank (ZMod p) Per < 2 := by
    by_contra hc
    push Not at hc
    apply hp2
    rw [hsum, hcardPer]
    exact Dvd.dvd.mul_right (pow_dvd_pow p hc) _
  have hne : Per < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    have h := congrArg (fun S : Submodule (ZMod p) (ZMod p × ZMod p) => finrank (ZMod p) S) htop
    simp only [finrank_top, Module.finrank_prod, Module.finrank_self] at h
    omega
  obtain ⟨φ, hφ0, hφker⟩ := Submodule.exists_le_ker_of_lt_top Per hne
  refine ⟨φ (1, 0), φ (0, 1), ?_, ?_⟩
  · by_contra hc
    push Not at hc
    apply hφ0
    apply LinearMap.ext
    intro v
    have hv : v = v.1 • ((1 : ZMod p), (0 : ZMod p)) + v.2 • ((0 : ZMod p), (1 : ZMod p)) := by
      ext <;> simp
    rw [hv, map_add, map_smul, map_smul, hc.1, hc.2]
    simp
  · intro ℓ
    have h := hφker (hS0 ℓ)
    rw [LinearMap.mem_ker] at h
    have hv : F 0 ℓ = r 0 ℓ • ((1 : ZMod p), (0 : ZMod p)) + s 0 ℓ • ((0 : ZMod p), (1 : ZMod p)) := by
      ext <;> simp [F]
    rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h
    linear_combination h

/-- **Lemma 11.0.** The `F_p`-relation space of a 3-net of order `n` has dimension at most `3`
when `p² ∤ n` (in particular when `p ∥ n`). -/
theorem finrank_relations_le_three {p : ℕ} [Fact p.Prime] {n : ℕ}
    (hcard : ∀ i, Fintype.card (Y i) = n) (hp2 : ¬ p ^ 2 ∣ n) :
    finrank (ZMod p) (N.relations p) ≤ 3 := by
  have hn0 : n ≠ 0 := by rintro rfl; exact hp2 (dvd_zero _)
  have hY : ∀ i, Nonempty (Y i) := fun i => by
    rw [← Fintype.card_pos_iff, hcard i]; exact Nat.pos_of_ne_zero hn0
  obtain ⟨x₀, -⟩ := (N.bij 0 1 (by decide)).2 (Classical.choice (hY 0), Classical.choice (hY 1))
  let ev : N.relations p →ₗ[ZMod p] ZMod p × ZMod p :=
    { toFun := fun r => (r.1 0 (N.cls 0 x₀), r.1 1 (N.cls 1 x₀))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h1 := LinearMap.finrank_range_add_finrank_ker ev
  have h2 : finrank (ZMod p) (LinearMap.range ev) ≤ 2 := by
    have := Submodule.finrank_le (LinearMap.range ev)
    simpa [Module.finrank_prod, Module.finrank_self] using this
  have h3 : finrank (ZMod p) (LinearMap.ker ev) ≤ 1 := by
    by_contra hc
    push Not at hc
    obtain ⟨r, hr⟩ : ∃ r : LinearMap.ker ev, r ≠ 0 :=
      Module.finrank_pos_iff_exists_ne_zero.1 (lt_trans Nat.zero_lt_one hc)
    obtain ⟨s, hs⟩ := exists_linearIndependent_pair_of_one_lt_finrank hc hr
    have hr' : ev r.1 = 0 := LinearMap.mem_ker.1 r.2
    have hs' : ev s.1 = 0 := LinearMap.mem_ker.1 s.2
    obtain ⟨α, β, hαβ, h⟩ := N.core x₀ (hcard 2) hp2 r.1.1 s.1.1 r.1.2 s.1.2
      (congrArg Prod.fst hr') (congrArg Prod.snd hr') (congrArg Prod.fst hs')
      (congrArg Prod.snd hs')
    have hmem : α • r.1.1 + β • s.1.1 ∈ N.relations p :=
      add_mem (Submodule.smul_mem _ _ r.1.2) (Submodule.smul_mem _ _ s.1.2)
    have hz := N.eq_zero_of_vanish hmem x₀ (fun ℓ => by simpa using h ℓ) (by
      have a1 : r.1.1 1 (N.cls 1 x₀) = 0 := congrArg Prod.snd hr'
      have a2 : s.1.1 1 (N.cls 1 x₀) = 0 := congrArg Prod.snd hs'
      simp [a1, a2])
    have := LinearIndependent.pair_iff.1 hs α β (by
      apply Subtype.ext; apply Subtype.ext
      simpa using hz)
    rcases hαβ with h | h
    · exact h this.1
    · exact h this.2
  omega

end ThreeNet

end MoorhouseRank
