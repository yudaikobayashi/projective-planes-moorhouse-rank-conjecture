import MC.Code
import MC.Main

/-!
# The duality inequality, (E), Prop. 6.7, and Theorems A and C (dimension form of the hypotheses)

* `duality_ineq` (one half of Theorem 1.3): `dim W + d(Kᶜ) ≤ d(K) + n |Kᶜ|`.
* `HypMdim`: Hypothesis M(n, p) for `Π ∖ a`, written with relation spaces:
  `d(K) ≤ d(K ∖ i) + (|K| − 1)` for `2 ≤ |K| ≤ n`, `i ∈ K`.
  (`Rank.lean` shows that this is the rank form `rank K − rank (K ∖ i) ≥ n − |K| + 1`.)
* `HypMn1dim`: its case `|K| = n − 1`.
* `theoremA_dim`, `theoremC_dim`.
-/

open Finset Module
open scoped Classical

namespace MC

variable {P L : Type*} [Fintype P] [Fintype L] {n : ℕ}

namespace ProjectivePlane

variable (pl : ProjectivePlane P L n) (a : L) (F : Type*) [Field F]

/-- Hypothesis M(n, p) for `Π ∖ a`, dimension form. -/
def HypMdim : Prop :=
  ∀ K : Finset P, (∀ k ∈ K, pl.inc k a) → 2 ≤ K.card → K.card ≤ n → ∀ i ∈ K,
    finrank F (pl.rel a F K) ≤ finrank F (pl.rel a F (K.erase i)) + (K.card - 1)

/-- The case `|K| = n − 1` of Hypothesis M(n, p) for `Π ∖ a`, dimension form. -/
def HypMn1dim : Prop :=
  ∀ K : Finset P, (∀ k ∈ K, pl.inc k a) → K.card = n - 1 → ∀ i ∈ K,
    finrank F (pl.rel a F K) ≤ finrank F (pl.rel a F (K.erase i)) + (n - 2)

variable {pl a F}

/-- **Duality inequality** (one half of Theorem 1.3). -/
theorem duality_ineq (hn1 : 1 ≤ n) (hF : (n : F) = 0) {K Kc : Finset P}
    (hK : ∀ k ∈ K, pl.inc k a) (hKc : ∀ k ∈ Kc, pl.inc k a) (hdisj : ∀ k ∈ K, k ∉ Kc)
    (hcover : ∀ i, pl.inc i a → i ∈ K ∨ i ∈ Kc) (hKne : K.Nonempty) (hKcne : Kc.Nonempty)
    (W : Submodule F (L → F)) (hW1 : W ≤ LinearMap.range (pl.TL F))
    (hW2 : ∀ w ∈ W, ∀ Q, pl.Pm w Q = 0) :
    finrank F W + finrank F (pl.rel a F Kc) ≤ finrank F (pl.rel a F K) + n * Kc.card := by
  -- U: functions vanishing on the lines of `Kc`
  let S := {ℓ : L // pl.InK a Kc ℓ}
  let res : (L → F) →ₗ[F] (S → F) := LinearMap.funLeft F F (Subtype.val : S → L)
  set U := LinearMap.ker res with hUdef
  have memU : ∀ f, f ∈ U ↔ ∀ ℓ, pl.InK a Kc ℓ → f ℓ = 0 := by
    intro f
    rw [hUdef, LinearMap.mem_ker]
    constructor
    · intro h ℓ hℓ
      exact congrFun h ⟨ℓ, hℓ⟩
    · intro h; funext s; exact h s.1 s.2
  -- size of S
  have hS : Fintype.card S ≤ n * Kc.card := by
    rw [Fintype.card_subtype]
    calc (univ.filter fun ℓ => pl.InK a Kc ℓ).card
        ≤ (Kc.biUnion fun i => (univ.filter fun ℓ => pl.inc i ℓ).erase a).card := by
          apply Finset.card_le_card
          intro ℓ hℓ
          simp only [mem_filter, mem_univ, true_and] at hℓ
          obtain ⟨hℓa, i, hi, hiℓ⟩ := hℓ
          exact Finset.mem_biUnion.2 ⟨i, hi, by simp [hℓa, hiℓ]⟩
      _ ≤ ∑ i ∈ Kc, ((univ.filter fun ℓ => pl.inc i ℓ).erase a).card := Finset.card_biUnion_le
      _ = ∑ i ∈ Kc, n := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.card_erase_of_mem (by simp [hKc i hi]), pl.card_through]
          rfl
      _ = n * Kc.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hU : finrank F (L → F) ≤ finrank F U + n * Kc.card := by
    have h := LinearMap.finrank_range_add_finrank_ker res
    have h2 : finrank F (LinearMap.range res) ≤ Fintype.card S := by
      have := Submodule.finrank_le (LinearMap.range res)
      rwa [Module.finrank_fintype_fun_eq_card] at this
    have hUe : finrank F U = finrank F (LinearMap.ker res) := rfl
    omega
  -- W ⊓ U ≤ rel K
  have hj : ∃ j, j ∈ Kc := hKcne
  obtain ⟨j, hjKc⟩ := hj
  have hinf : W ⊓ U ≤ pl.rel a F K := by
    intro w hw
    rw [Submodule.mem_inf] at hw
    obtain ⟨hwW, hwU⟩ := hw
    rw [memU] at hwU
    refine ⟨fun ℓ hℓ => ?_, fun x _ => hW2 w hwW x⟩
    by_cases hℓa : ℓ = a
    · subst hℓa
      have h0 := hW2 w hwW j
      rw [Pm, Finset.sum_eq_single ℓ] at h0
      · exact h0
      · intro ℓ' hℓ' hne
        simp only [mem_filter, mem_univ, true_and] at hℓ'
        exact hwU ℓ' ⟨hne, j, hjKc, hℓ'⟩
      · intro h; simp [hKc j hjKc] at h
    · obtain ⟨i, hi, hiℓ⟩ := exists_cls_of_ne (pl := pl) hℓa
      rcases hcover i hi with h | h
      · exact absurd (inK_of_cls h hiℓ) hℓ
      · exact hwU ℓ (inK_of_cls h hiℓ)
  -- W ⊔ U is orthogonal to rel Kc
  obtain ⟨k0, hk0⟩ := hKne
  have horth : ∀ v ∈ W ⊔ U, ∀ u ∈ pl.rel a F Kc, ∑ ℓ, v ℓ * u ℓ = 0 := by
    intro v hv u hu
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hv
    have e1 : ∑ ℓ, y ℓ * u ℓ = 0 := by
      obtain ⟨x, rfl⟩ := hW1 hy
      have := pl.dot_Tm u x
      have hz' : ∀ Q, pl.Pm u Q = 0 := fun Q =>
        psum_zero_of_rel hn1 hF (hK k0 hk0) (hdisj k0 hk0) hKc hu Q
      simp only [hz', mul_zero, Finset.sum_const_zero] at this
      rw [← this]
      apply Finset.sum_congr rfl
      intro ℓ _
      simp [mul_comm]
    have e2 : ∑ ℓ, z ℓ * u ℓ = 0 := by
      apply Finset.sum_eq_zero
      intro ℓ _
      by_cases h : pl.InK a Kc ℓ
      · rw [(memU z).1 hz ℓ h, zero_mul]
      · rw [hu.1 ℓ h, mul_zero]
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, e1, e2, add_zero]
  have h1 := finrank_add_le_of_orth (W ⊔ U) (pl.rel a F Kc) horth
  rw [← Module.finrank_fintype_fun_eq_card (R := F)] at h1
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq W U
  have h3 := Submodule.finrank_mono hinf
  omega

/-- The points of `a`. -/
noncomputable abbrev Apts (pl : ProjectivePlane P L n) (a : L) : Finset P := univ.filter fun x => pl.inc x a

lemma mem_Apts {x : P} : x ∈ pl.Apts a ↔ pl.inc x a := by simp [Apts]

lemma card_Apts : (pl.Apts a).card = n + 1 := pl.card_on_line a

/-- Duality with the complement in the points of `a`. -/
lemma duality_sdiff (hn1 : 1 ≤ n) (hF : (n : F) = 0) {K : Finset P} (hKA : K ⊆ pl.Apts a)
    (hKne : K.Nonempty) (hKcne : (pl.Apts a \ K).Nonempty)
    (W : Submodule F (L → F)) (hW1 : W ≤ LinearMap.range (pl.TL F))
    (hW2 : ∀ w ∈ W, ∀ Q, pl.Pm w Q = 0) :
    finrank F W + finrank F (pl.rel a F (pl.Apts a \ K)) ≤
      finrank F (pl.rel a F K) + n * (pl.Apts a \ K).card := by
  apply duality_ineq hn1 hF (fun k hk => mem_Apts.1 (hKA hk))
    (fun k hk => mem_Apts.1 (Finset.mem_sdiff.1 hk).1)
    (fun k hk h => (Finset.mem_sdiff.1 h).2 hk)
    (fun i hi => by
      by_cases h : i ∈ K
      · exact Or.inl h
      · exact Or.inr (Finset.mem_sdiff.2 ⟨mem_Apts.2 hi, h⟩))
    hKne hKcne W hW1 hW2

/-- A single class has no relation. -/
lemma finrank_rel_single (hn1 : 1 ≤ n) {i : P} (hi : pl.inc i a) :
    finrank F (pl.rel a F {i}) = 0 := by
  rw [Submodule.finrank_eq_zero, Submodule.eq_bot_iff]
  intro g hg
  funext ℓ
  by_cases h : pl.InK a {i} ℓ
  · obtain ⟨hℓa, k, hk, hkℓ⟩ := h
    rw [Finset.mem_singleton] at hk
    subst hk
    -- an affine point on ℓ
    obtain ⟨z, hz1, hz2⟩ := (pl.point_on ℓ a hℓa).exists
    obtain ⟨x, hxℓ, hxz⟩ := pl.exists_on_line_notMem ℓ {z} (by simp; omega)
    rw [Finset.mem_singleton] at hxz
    have hxa : ¬ pl.inc x a := fun hxa => hxz (pl.point_eq hℓa hxℓ hxa hz1 hz2)
    have := rel_sum (fun k hk => by rw [Finset.mem_singleton] at hk; subst hk; exact hi) hg hxa
    rw [Finset.sum_singleton, jn_eq_of_cls hxa hi ⟨hℓa, hkℓ⟩ hxℓ] at this
    exact this
  · exact hg.1 ℓ h

/-- Two classes have the constant relation `1` on one class, `−1` on the other. -/
lemma one_le_finrank_rel_pair (hn1 : 1 ≤ n) {i j : P} (hi : pl.inc i a) (hj : pl.inc j a)
    (hij : i ≠ j) : 1 ≤ finrank F (pl.rel a F {i, j}) := by
  let g : L → F := fun ℓ => if pl.IsCls a i ℓ then 1 else if pl.IsCls a j ℓ then -1 else 0
  have hg : g ∈ pl.rel a F {i, j} := by
    refine ⟨fun ℓ hℓ => ?_, fun x hx => ?_⟩
    · have h1 : ¬ pl.IsCls a i ℓ := fun h => hℓ (inK_of_cls (by simp) h)
      have h2 : ¬ pl.IsCls a j ℓ := fun h => hℓ (inK_of_cls (by simp) h)
      simp [g, h1, h2]
    · have hK : ∀ k ∈ ({i, j} : Finset P), pl.inc k a := by
        intro k hk; simp only [mem_insert, mem_singleton] at hk
        rcases hk with rfl | rfl <;> assumption
      rw [psum_eq hK (fun ℓ hℓ => ?_) hx, Finset.sum_pair hij]
      · have c1 := isCls_jn hx hi
        have c2 := isCls_jn hx hj
        have n12 : ¬ pl.IsCls a i (pl.jn a x j) := fun h =>
          hij (eq_of_cls hj hi c2 h.2)
        simp [g, c1, c2, n12]
      · have h1 : ¬ pl.IsCls a i ℓ := fun h => hℓ (inK_of_cls (by simp) h)
        have h2 : ¬ pl.IsCls a j ℓ := fun h => hℓ (inK_of_cls (by simp) h)
        simp [g, h1, h2]
  have hg0 : g ≠ 0 := by
    obtain ⟨ℓ, hℓ⟩ := exists_cls (pl := pl) (a := a) hn1 i
    intro h
    have := congrFun h ℓ
    simp [g, hℓ] at this
  have hspan : (F ∙ g) ≤ pl.rel a F {i, j} := (Submodule.span_singleton_le_iff_mem _ _).2 hg
  have := Submodule.finrank_mono hspan
  rwa [finrank_span_singleton hg0] at this

/-- If all relations of `K` are constant relations, then `dim rel K ≤ |K| − 1`. -/
lemma finrank_lt_of_le_CC (hn1 : 1 ≤ n) {K : Finset P} (hK : ∀ k ∈ K, pl.inc k a)
    (hKne : K.Nonempty) (h : pl.rel a F K ≤ pl.CC a F) :
    finrank F (pl.rel a F K) < K.card := by
  -- a line of each class
  have hl : ∀ k : K, ∃ ℓ, pl.IsCls a k.1 ℓ := fun k => exists_cls (pl := pl) (a := a) hn1 k.1
  choose ℓ hℓ using hl
  -- an affine point
  obtain ⟨k0, hk0⟩ := hKne
  obtain ⟨z, hz1, hz2⟩ := (pl.point_on (ℓ ⟨k0, hk0⟩) a (hℓ ⟨k0, hk0⟩).1).exists
  obtain ⟨x, hxℓ, hxz⟩ := pl.exists_on_line_notMem (ℓ ⟨k0, hk0⟩) {z} (by simp; omega)
  rw [Finset.mem_singleton] at hxz
  have hxa : ¬ pl.inc x a := fun hxa =>
    hxz (pl.point_eq (hℓ ⟨k0, hk0⟩).1 hxℓ hxa hz1 hz2)
  let ψ : (L → F) →ₗ[F] (K → F) := LinearMap.funLeft F F ℓ
  let σ : (K → F) →ₗ[F] F :=
    { toFun := fun c => ∑ k, c k
      map_add' := fun c d => by simp [Finset.sum_add_distrib]
      map_smul' := fun r c => by simp [Finset.mul_sum] }
  have hinj : Function.Injective (ψ.domRestrict (pl.rel a F K)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨g, hg⟩ h0
    have h0' : ∀ k : K, g (ℓ k) = 0 := fun k => congrFun h0 k
    apply Subtype.ext
    funext m
    show g m = 0
    by_cases hm : pl.InK a K m
    · obtain ⟨hma, k, hk, hkm⟩ := hm
      rw [h hg k m (ℓ ⟨k, hk⟩) (hK k hk) ⟨hma, hkm⟩ (hℓ ⟨k, hk⟩)]
      exact h0' ⟨k, hk⟩
    · exact hg.1 m hm
  have hmap : LinearMap.range (ψ.domRestrict (pl.rel a F K)) ≤ LinearMap.ker σ := by
    rintro _ ⟨⟨g, hg⟩, rfl⟩
    rw [LinearMap.mem_ker]
    show ∑ k : K, g (ℓ k) = 0
    have hs := rel_sum hK hg hxa
    rw [← hs, ← Finset.sum_coe_sort K]
    apply Finset.sum_congr rfl
    intro k _
    have := h hg k.1 (ℓ k) (pl.jn a x k.1) (hK k.1 k.2) (hℓ k) (isCls_jn hxa (hK k.1 k.2))
    exact this
  have hlt : LinearMap.ker σ < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    have : (Pi.single (⟨k0, hk0⟩ : K) (1 : F)) ∈ LinearMap.ker σ := by rw [htop]; trivial
    rw [LinearMap.mem_ker] at this
    simp [σ] at this
  have h1 := LinearMap.finrank_range_of_inj hinj
  have h2 := Submodule.finrank_mono hmap
  have h3 := Submodule.finrank_lt hlt.ne
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h3
  omega

/-- A 3-subnet with `d ≥ 3` is special. -/
lemma special_of_three_le (hn1 : 1 ≤ n) {K : Finset P} (hK : ∀ k ∈ K, pl.inc k a)
    (hKc : K.card = 3) (h3 : 3 ≤ finrank F (pl.rel a F K)) : pl.Special a F K := by
  by_contra hns
  have hle : pl.rel a F K ≤ pl.CC a F := by
    intro g hg
    by_contra hgc
    exact hns ⟨g, hg, hgc⟩
  have := finrank_lt_of_le_CC hn1 hK (by rw [← Finset.card_pos]; omega) hle
  omega

/-! ## Theorem C -/

/-- **Prop. 6.7 (one direction).** The case `|K| = n − 1` of Hypothesis M makes every 3-subnet
special. -/
theorem special_of_HypMn1 {p : ℕ} [Fact p.Prime] (hpn : p ∣ n) (hpn2 : ¬ p ^ 2 ∣ n)
    (hn3 : 3 ≤ n) (hM : pl.HypMn1dim a (ZMod p)) {u v w : P} (hu : pl.inc u a)
    (hv : pl.inc v a) (hw : pl.inc w a) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    pl.Special a (ZMod p) {u, v, w} := by
  have hn1 : 1 ≤ n := by omega
  have hF : (n : ZMod p) = 0 := by
    obtain ⟨c, hc⟩ := hpn; rw [hc]; push_cast; simp
  obtain ⟨W, hW1, hW2, hW3⟩ := pl.exists_W hpn hpn2
  set A := pl.Apts a with hA
  have hAc : A.card = n + 1 := card_Apts
  have hK3 : ({u, v, w} : Finset P) ⊆ A := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simpa [hA]
  have hK2 : ({v, w} : Finset P) ⊆ A := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> simpa [hA]
  have c3 : ({u, v, w} : Finset P).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [huv, huw]), Finset.card_pair hvw]
  have c2 : ({v, w} : Finset P).card = 2 := Finset.card_pair hvw
  have cKc : (A \ {u, v, w}).card = n - 2 := by
    rw [Finset.card_sdiff_of_subset hK3, hAc, c3]; omega
  have cK' : (A \ {v, w}).card = n - 1 := by
    rw [Finset.card_sdiff_of_subset hK2, hAc, c2]; omega
  -- d(A \ {v, w}) from the duality with {v, w}
  have eK' : A \ (A \ {v, w}) = {v, w} := by
    ext x; simp only [mem_sdiff]
    constructor
    · rintro ⟨_, h⟩; by_contra h'; exact h ⟨‹_›, h'⟩
    · intro h; exact ⟨hK2 h, fun h' => h'.2 h⟩
  have dK' := duality_sdiff (pl := pl) (a := a) hn1 hF (K := A \ {v, w}) Finset.sdiff_subset
    (by rw [← Finset.card_pos, cK']; omega) (by rw [eK']; simp) W hW1 hW2
  rw [eK', c2] at dK'
  have d2 := one_le_finrank_rel_pair (F := ZMod p) hn1 hv hw hvw
  -- the hypothesis, K' = A \ {v, w}, i = u
  have huK' : u ∈ A \ {v, w} := by simp [hA, hu, huv, huw]
  have hM' := hM (A \ {v, w}) (fun k hk => mem_Apts.1 (Finset.mem_sdiff.1 hk).1) cK' u huK'
  have eerase : (A \ {v, w}).erase u = A \ {u, v, w} := by
    ext x; simp only [mem_erase, mem_sdiff, mem_insert, mem_singleton]; tauto
  rw [eerase] at hM'
  -- duality for {u, v, w}
  have dK := duality_sdiff (pl := pl) (a := a) hn1 hF (K := {u, v, w}) hK3 (by simp)
    (by rw [← Finset.card_pos, cKc]; omega) W hW1 hW2
  rw [cKc] at dK
  rw [← hA] at dK
  apply special_of_three_le hn1 (fun k hk => mem_Apts.1 (hK3 hk)) c3
  -- arithmetic: n = c + 2
  obtain ⟨c, hc⟩ : ∃ c, n = c + 2 := ⟨n - 2, by omega⟩
  have e1 : n - 2 = c := by omega
  rw [e1] at hM' dK
  have e2 : n * c = c * c + 2 * c := by rw [hc]; ring
  have e3 : n ^ 2 = c * c + 4 * c + 4 := by rw [hc]; ring
  nlinarith

/-- **Theorem C** (dimension form of the hypothesis). Let `n = p m` with `p` prime, `m ≥ 2`,
`p ∤ m`. If the case `|K| = n − 1` of Hypothesis M holds for `Π ∖ a` and Theorem U holds for the
4-subnets of `Π ∖ a`, we have a contradiction. -/
theorem theoremC_dim {p m : ℕ} [Fact p.Prime] (hnm : n = p * m) (hm : 2 ≤ m) (hpm : ¬ p ∣ m)
    (hM : pl.HypMn1dim a (ZMod p)) (hU : pl.TheoremUHyp a (ZMod p)) : False := by
  have hp := (Fact.out : p.Prime).two_le
  have hpn : p ∣ n := ⟨m, hnm⟩
  have hpn2 : ¬ p ^ 2 ∣ n := by
    rintro ⟨c, hc⟩
    apply hpm
    refine ⟨c, ?_⟩
    have : p * m = p * (p * c) := by rw [← hnm, hc]; ring
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  have hn3 : 3 ≤ n := by rw [hnm]; nlinarith
  exact no_plane_of_special_zmod hnm hm
    (fun u v w hu hv hw huv huw hvw => special_of_HypMn1 hpn hpn2 hn3 hM hu hv hw huv huw hvw) hU

/-! ## Theorem A -/

/-- Telescoping Hypothesis M along a chain `K ⊆ L'`. -/
lemma tele (hM : pl.HypMdim a F) {K : Finset P} (hKne : K.Nonempty) :
    ∀ (d : ℕ) (L' : Finset P), L'.card - K.card = d → K ⊆ L' → (∀ k ∈ L', pl.inc k a) →
      L'.card ≤ n →
      2 * finrank F (pl.rel a F L') + K.card ^ 2 + L'.card ≤
        2 * finrank F (pl.rel a F K) + L'.card ^ 2 + K.card := by
  intro d
  induction d with
  | zero =>
    intro L' hd hKL _ _
    have : L' = K := (Finset.eq_of_subset_of_card_le hKL (by omega)).symm
    subst this; omega
  | succ d ih =>
    intro L' hd hKL hL hLn
    have hlt : K.card < L'.card := by omega
    obtain ⟨i, hiL, hiK⟩ := Finset.exists_of_ssubset
      (Finset.ssubset_iff_subset_ne.2 ⟨hKL, by rintro rfl; omega⟩)
    have hK1 := Finset.card_pos.2 hKne
    have hcL : (L'.erase i).card + 1 = L'.card := Finset.card_erase_add_one hiL
    have h1 := ih (L'.erase i) (by omega) (fun x hx => Finset.mem_erase.2 ⟨fun e => hiK (e ▸ hx), hKL hx⟩)
      (fun k hk => hL k (Finset.mem_of_mem_erase hk)) (by omega)
    have h2 := hM L' hL (by omega) hLn i hiL
    rw [← hcL] at h2 ⊢
    rw [Nat.add_sub_cancel] at h2
    nlinarith

/-- **(E)** for 3 and 4 classes: under Hypothesis M, `d = 3` for 3 classes (at least) and `d = 6`
for 4 classes. -/
lemma E_bounds {p : ℕ} [Fact p.Prime] (hpn : p ∣ n) (hpn2 : ¬ p ^ 2 ∣ n) (hn4 : 4 ≤ n)
    (hM : pl.HypMdim a (ZMod p)) {K : Finset P} (hKA : K ⊆ pl.Apts a) (hKne : K.Nonempty)
    (hKn : K.card ≤ n) :
    K.card ^ 2 ≤ 2 * finrank (ZMod p) (pl.rel a (ZMod p) K) + K.card ∧
      2 * finrank (ZMod p) (pl.rel a (ZMod p) K) + K.card ≤ K.card ^ 2 := by
  have hn1 : 1 ≤ n := by omega
  have hF : (n : ZMod p) = 0 := by
    obtain ⟨c, hc⟩ := hpn; rw [hc]; push_cast; simp
  have hKa : ∀ k ∈ K, pl.inc k a := fun k hk => mem_Apts.1 (hKA hk)
  constructor
  · -- lower bound: extend to all classes but one
    obtain ⟨W, hW1, hW2, hW3⟩ := pl.exists_W hpn hpn2
    have hex : (pl.Apts a \ K).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hKA, card_Apts]; omega
    obtain ⟨j, hj⟩ := hex
    set J := (pl.Apts a).erase j
    have hJc : J.card = n := by
      rw [Finset.card_erase_of_mem (Finset.mem_sdiff.1 hj).1, card_Apts]; rfl
    have hKJ : K ⊆ J := by
      intro x hx
      exact Finset.mem_erase.2 ⟨fun e => (Finset.mem_sdiff.1 hj).2 (e ▸ hx), hKA hx⟩
    have hJA : J ⊆ pl.Apts a := Finset.erase_subset _ _
    have eJ : pl.Apts a \ J = {j} := by
      ext x; simp only [mem_sdiff, mem_erase, mem_singleton, J]
      constructor
      · rintro ⟨h1, h2⟩; by_contra h; exact h2 ⟨h, h1⟩
      · rintro rfl; exact ⟨(Finset.mem_sdiff.1 hj).1, fun h => h.1 rfl⟩
    have dJ := duality_sdiff (pl := pl) (a := a) hn1 hF hJA
      (by rw [← Finset.card_pos, hJc]; omega) (by rw [eJ]; simp) W hW1 hW2
    rw [eJ, Finset.card_singleton,
      finrank_rel_single hn1 (mem_Apts.1 (Finset.mem_sdiff.1 hj).1)] at dJ
    have ht := tele hM hKne _ J rfl hKJ (fun k hk => mem_Apts.1 (hJA hk)) (by omega)
    rw [hJc] at ht
    nlinarith
  · -- upper bound: from a single class
    obtain ⟨i, hi⟩ := hKne
    have ht := tele hM ⟨i, Finset.mem_singleton_self i⟩ _ K rfl
      (Finset.singleton_subset_iff.2 hi) hKa hKn
    rw [Finset.card_singleton, finrank_rel_single hn1 (hKa i hi)] at ht
    nlinarith

/-- **Theorem A** (dimension form of the hypothesis). Let `n = p m` with `p` prime, `m ≥ 2`,
`p ∤ m`. If Hypothesis M holds for `Π ∖ a` and Lemma X holds for the 4-subnets of `Π ∖ a`, we have
a contradiction. -/
theorem theoremA_dim {p m : ℕ} [Fact p.Prime] (hnm : n = p * m) (hm : 2 ≤ m) (hpm : ¬ p ∣ m)
    (hM : pl.HypMdim a (ZMod p)) (hX : pl.LemmaXHyp a (ZMod p)) : False := by
  have hp := (Fact.out : p.Prime).two_le
  have hpn : p ∣ n := ⟨m, hnm⟩
  have hpn2 : ¬ p ^ 2 ∣ n := by
    rintro ⟨c, hc⟩
    apply hpm
    refine ⟨c, ?_⟩
    have : p * m = p * (p * c) := by rw [← hnm, hc]; ring
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  have hn4 : 4 ≤ n := by rw [hnm]; nlinarith
  have hn1 : 1 ≤ n := by omega
  refine no_plane_of_special_zmod (pl := pl) (a := a) hnm hm ?_ ?_
  · intro u v w hu hv hw huv huw hvw
    have hK3 : ({u, v, w} : Finset P) ⊆ pl.Apts a := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> simpa
    have c3 : ({u, v, w} : Finset P).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [huv, huw]), Finset.card_pair hvw]
    have hb := E_bounds hpn hpn2 hn4 hM hK3 (by simp) (by omega)
    rw [c3] at hb
    exact special_of_three_le hn1 (fun k hk => mem_Apts.1 (hK3 hk)) c3 (by omega)
  · intro κ hκ ha t ht
    apply hX κ hκ ha _ t ht
    have hK4 : ({κ 0, κ 1, κ 2, κ 3} : Finset P) ⊆ pl.Apts a := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simpa using ha _
    have c4 : ({κ 0, κ 1, κ 2, κ 3} : Finset P).card = 4 := by
      have : ({κ 0, κ 1, κ 2, κ 3} : Finset P) = univ.image κ := by
        ext x; simp [Fin.exists_fin_succ]; tauto
      rw [this, Finset.card_image_of_injective _ hκ]; simp
    have hb := E_bounds hpn hpn2 hn4 hM hK4 (by simp) (by omega)
    rw [c4] at hb
    omega

end ProjectivePlane

end MC
