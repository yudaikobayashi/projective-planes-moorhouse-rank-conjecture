import MC.Theorems

/-!
# The rank form of Hypothesis M, and Theorems A and C as stated in the README

`incMap K` is the point–line incidence map of the net `K` (lines of `K` → affine points; the other
lines and the points of `a` give zero columns and rows), and `netRank K` its rank, i.e. the
`F`-rank of the incidence matrix of the net. `rank_add_finrank_rel`:
`netRank K + dim rel K = n |K|`.

* `HypM`: Hypothesis M(n, p) for `Π ∖ a`: for `2 ≤ |K| ≤ n`, `i ∈ K`,
  `rank K − rank (K ∖ i) ≥ n − |K| + 1`.
* `HypMn1`: its case `|K| = n − 1`: `rank K − rank (K ∖ i) ≥ 2`.
* `theoremA`, `theoremC` (any `n = p m`, `p ∤ m`, `m ≥ 2`), `theoremA_12`, `theoremC_12`.
-/

open Finset Module
open scoped Classical

namespace MC

variable {P L : Type*} [Fintype P] [Fintype L] {n : ℕ}

namespace ProjectivePlane

variable (pl : ProjectivePlane P L n) (a : L) (F : Type*) [Field F]

/-- The incidence map of the net `K`. -/
noncomputable def incMap (K : Finset P) : (L → F) →ₗ[F] (P → F) where
  toFun g x := if pl.inc x a then 0 else
    ∑ ℓ ∈ univ.filter (fun ℓ => pl.inc x ℓ ∧ pl.InK a K ℓ), g ℓ
  map_add' g h := by
    funext x; simp only [Pi.add_apply]; split_ifs <;> simp [Finset.sum_add_distrib]
  map_smul' c g := by
    funext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp [Finset.mul_sum]

/-- The `F`-rank of the net `K` (rank of its point–line incidence matrix). -/
noncomputable def netRank (K : Finset P) : ℕ := finrank F (LinearMap.range (pl.incMap a F K))

/-- **Hypothesis M(n, p)** for `Π ∖ a` (rank form). -/
def HypM : Prop :=
  ∀ K : Finset P, (∀ k ∈ K, pl.inc k a) → 2 ≤ K.card → K.card ≤ n → ∀ i ∈ K,
    (pl.netRank a F K : ℤ) - pl.netRank a F (K.erase i) ≥ (n : ℤ) - K.card + 1

/-- **The case `|K| = n − 1` of Hypothesis M(n, p)** for `Π ∖ a` (rank form). -/
def HypMn1 : Prop :=
  ∀ K : Finset P, (∀ k ∈ K, pl.inc k a) → K.card = n - 1 → ∀ i ∈ K,
    (pl.netRank a F K : ℤ) - pl.netRank a F (K.erase i) ≥ 2

variable {pl a F}

lemma card_lines_of (K : Finset P) (hK : ∀ k ∈ K, pl.inc k a) :
    (univ.filter fun ℓ => pl.InK a K ℓ).card = n * K.card := by
  have e : (univ.filter fun ℓ => pl.InK a K ℓ) =
      K.biUnion (fun i => (univ.filter fun ℓ => pl.inc i ℓ).erase a) := by
    ext ℓ
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_erase]
    constructor
    · rintro ⟨h1, i, hi, h2⟩; exact ⟨i, hi, h1, h2⟩
    · rintro ⟨i, hi, h1, h2⟩; exact ⟨h1, i, hi, h2⟩
  rw [e, Finset.card_biUnion]
  · rw [Finset.sum_congr rfl (g := fun _ => n), Finset.sum_const, smul_eq_mul, mul_comm]
    intro i hi
    rw [Finset.card_erase_of_mem (by simp [hK i hi]), pl.card_through]
    rfl
  · intro i hi j hj hij
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro ℓ h1 h2
    simp only [mem_erase, mem_filter, mem_univ, true_and] at h1 h2
    exact hij (eq_of_cls (hK j hj) (hK i hi) ⟨h2.1, h2.2⟩ h1.2)

lemma rank_add_finrank_rel {K : Finset P} (hK : ∀ k ∈ K, pl.inc k a) :
    pl.netRank a F K + finrank F (pl.rel a F K) = n * K.card := by
  let S := {ℓ : L // pl.InK a K ℓ}
  let res : (L → F) →ₗ[F] (S → F) := LinearMap.funLeft F F (Subtype.val : S → L)
  set Off := LinearMap.ker res with hOff
  have memOff : ∀ f, f ∈ Off ↔ ∀ ℓ, pl.InK a K ℓ → f ℓ = 0 := by
    intro f
    rw [hOff, LinearMap.mem_ker]
    constructor
    · intro h ℓ hℓ; exact congrFun h ⟨ℓ, hℓ⟩
    · intro h; funext s; exact h s.1 s.2
  -- (1) dim Off + |S| = |L|
  have h1 : finrank F Off + Fintype.card S = Fintype.card L := by
    have h := LinearMap.finrank_range_add_finrank_ker res
    have hs : LinearMap.range res = ⊤ :=
      LinearMap.range_eq_top.2 (LinearMap.funLeft_surjective_of_injective _ _ _ Subtype.val_injective)
    rw [hs, finrank_top, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at h
    have : finrank F Off = finrank F (LinearMap.ker res) := rfl
    omega
  -- (2) |S| = n |K|
  have h2 : Fintype.card S = n * K.card := by
    rw [Fintype.card_subtype]; exact card_lines_of K hK
  -- (3) ker = rel ⊔ Off, rel ⊓ Off = ⊥
  have hfilt : ∀ (g : L → F) (x : P), ∑ ℓ ∈ univ.filter (fun ℓ => pl.inc x ℓ ∧ pl.InK a K ℓ), g ℓ
      = pl.psum F (fun ℓ => if pl.InK a K ℓ then g ℓ else 0) x := by
    intro g x
    simp only [psum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro ℓ _
    by_cases h1 : pl.inc x ℓ <;> by_cases h2 : pl.InK a K ℓ <;> simp [h1, h2]
  have hker : LinearMap.ker (pl.incMap a F K) = pl.rel a F K ⊔ Off := by
    apply le_antisymm
    · intro g hg
      rw [LinearMap.mem_ker] at hg
      rw [Submodule.mem_sup]
      refine ⟨fun ℓ => if pl.InK a K ℓ then g ℓ else 0, ⟨fun ℓ hℓ => by simp [hℓ], fun x hx => ?_⟩,
        g - fun ℓ => if pl.InK a K ℓ then g ℓ else 0, (memOff _).2 fun ℓ hℓ => by simp [hℓ], ?_⟩
      · have := congrFun hg x
        simp only [incMap, LinearMap.coe_mk, AddHom.coe_mk, hx, ite_false, Pi.zero_apply] at this
        rw [← hfilt]; exact this
      · simp
    · rw [sup_le_iff]
      constructor
      · intro g hg
        rw [LinearMap.mem_ker]
        funext x
        simp only [incMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
        split_ifs with hx
        · rfl
        · rw [hfilt]
          have e : (fun ℓ => if pl.InK a K ℓ then g ℓ else 0) = g := by
            funext ℓ; split_ifs with h
            · rfl
            · exact (hg.1 ℓ h).symm
          rw [e]; exact hg.2 x hx
      · intro g hg
        rw [LinearMap.mem_ker]
        funext x
        simp only [incMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
        split_ifs with hx
        · rfl
        · apply Finset.sum_eq_zero
          intro ℓ hℓ
          simp only [mem_filter, mem_univ, true_and] at hℓ
          exact (memOff g).1 hg ℓ hℓ.2
  have hinf : pl.rel a F K ⊓ Off = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro g hg
    rw [Submodule.mem_inf] at hg
    funext ℓ
    by_cases h : pl.InK a K ℓ
    · exact (memOff g).1 hg.2 ℓ h
    · exact hg.1.1 ℓ h
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq (pl.rel a F K) Off
  rw [hinf, finrank_bot, ← hker] at h3
  -- (4) rank–nullity
  have h4 := LinearMap.finrank_range_add_finrank_ker (pl.incMap a F K)
  rw [Module.finrank_fintype_fun_eq_card] at h4
  have : pl.netRank a F K = finrank F (LinearMap.range (pl.incMap a F K)) := rfl
  omega

lemma hypMdim_of_hypM (hM : pl.HypM a F) : pl.HypMdim a F := by
  intro K hK h2 hn i hi
  have h := hM K hK h2 hn i hi
  have r1 := rank_add_finrank_rel (F := F) hK
  have r2 := rank_add_finrank_rel (F := F) (K := K.erase i)
    (fun k hk => hK k (Finset.mem_of_mem_erase hk))
  rw [Finset.card_erase_of_mem hi] at r2
  have e : n * (K.card - 1) + n = n * K.card := by
    rw [← Nat.mul_succ]; congr 1; omega
  omega

lemma hypMn1dim_of_hypMn1 (hM : pl.HypMn1 a F) : pl.HypMn1dim a F := by
  intro K hK hc i hi
  have h := hM K hK hc i hi
  have r1 := rank_add_finrank_rel (F := F) hK
  have r2 := rank_add_finrank_rel (F := F) (K := K.erase i)
    (fun k hk => hK k (Finset.mem_of_mem_erase hk))
  rw [Finset.card_erase_of_mem hi] at r2
  have hK1 : 1 ≤ K.card := Finset.card_pos.2 ⟨i, hi⟩
  have e : n * (K.card - 1) + n = n * K.card := by
    rw [← Nat.mul_succ]; congr 1; omega
  omega

/-- **Theorem A** (for `Π ∖ a`; `n = p m`, `p` prime, `p ∤ m`, `m ≥ 2`). Hypothesis M(n, p) and
Lemma X for the 4-subnets of `Π ∖ a` are contradictory. -/
theorem theoremA {p m : ℕ} [Fact p.Prime] (hnm : n = p * m) (hm : 2 ≤ m) (hpm : ¬ p ∣ m)
    (hM : pl.HypM a (ZMod p)) (hX : pl.LemmaXHyp a (ZMod p)) : False :=
  theoremA_dim hnm hm hpm (hypMdim_of_hypM hM) hX

/-- **Theorem C** (for `Π ∖ a`; `n = p m`, `p` prime, `p ∤ m`, `m ≥ 2`). The case `|K| = n − 1`
of Hypothesis M(n, p) and Theorem U for the 4-subnets of `Π ∖ a` are contradictory. -/
theorem theoremC {p m : ℕ} [Fact p.Prime] (hnm : n = p * m) (hm : 2 ≤ m) (hpm : ¬ p ∣ m)
    (hM : pl.HypMn1 a (ZMod p)) (hU : pl.TheoremUHyp a (ZMod p)) : False :=
  theoremC_dim hnm hm hpm (hypMn1dim_of_hypMn1 hM) hU

instance fact_prime_three : Fact (Nat.Prime 3) := ⟨by norm_num⟩

/-- **Theorem A for order 12** (`p = 3`). -/
theorem theoremA_12 {pl : ProjectivePlane P L 12} {a : L} (hM : pl.HypM a (ZMod 3))
    (hX : pl.LemmaXHyp a (ZMod 3)) : False :=
  theoremA (m := 4) (by norm_num) (by norm_num) (by norm_num) hM hX

/-- **Theorem C for order 12** (`p = 3`). -/
theorem theoremC_12 {pl : ProjectivePlane P L 12} {a : L} (hM : pl.HypMn1 a (ZMod 3))
    (hU : pl.TheoremUHyp a (ZMod 3)) : False :=
  theoremC (m := 4) (by norm_num) (by norm_num) (by norm_num) hM hU

end ProjectivePlane

end MC
