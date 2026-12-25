import MC.Assembly

/-!
# The assembly (Lemma 2.3(i) and Theorem 4.1, step 3–4)

`no_plane_of_special`: if every 3-subnet of `Π ∖ a` is special over `F` and Theorem U holds for
the 4-subnets, then `n ≤ |F| + 1`.

Only part (i) of Lemma 2.3 is used: for fixed classes `i1, i2`, the classes `j ≠ i1, i2` that are
pairwise coherent have distinct ratios `μ_j / λ_j ∈ F`. That needs neither the balancedness of the
components nor the box argument of part (ii).
-/

open Finset Module
open scoped Classical

namespace MC

variable {P L : Type*} [Fintype P] [Fintype L] {n : ℕ}

namespace ProjectivePlane

variable {pl : ProjectivePlane P L n} {a : L} {F : Type*} [Field F] [Fintype F]

theorem no_plane_of_special (hn : Fintype.card F + 1 < n)
    (hspec : ∀ u v w : P, pl.inc u a → pl.inc v a → pl.inc w a → u ≠ v → u ≠ w → v ≠ w →
      pl.Special a F {u, v, w})
    (hU : pl.TheoremUHyp a F) : False := by
  have hn1 : 1 ≤ n := by omega
  set S := univ.filter (fun x => pl.inc x a) with hS
  have hSc : S.card = n + 1 := pl.card_on_line a
  obtain ⟨i1, h1, i2, h2, j0, h3, d12, d13, d23⟩ := Finset.two_lt_card.1 (by omega : 2 < S.card)
  simp only [hS, mem_filter, mem_univ, true_and] at h1 h2 h3
  have hg : ∀ j, ∃ g : L → F, (pl.inc j a → j ≠ i1 → j ≠ i2 →
      g ∈ pl.rel a F {i1, i2, j} ∧ g ∉ pl.CC a F) := by
    intro j
    by_cases h : pl.inc j a ∧ j ≠ i1 ∧ j ≠ i2
    · obtain ⟨g, hg1, hg2⟩ := hspec i1 i2 j h1 h2 h.1 d12 h.2.1.symm h.2.2.symm
      exact ⟨g, fun _ _ _ => ⟨hg1, hg2⟩⟩
    · exact ⟨0, fun ha h1' h2' => absurd ⟨ha, h1', h2'⟩ h⟩
  choose g hg using hg
  set J := (S.erase i1).erase i2 with hJdef
  have hJ : ∀ j ∈ J, pl.inc j a ∧ j ≠ i1 ∧ j ≠ i2 := by
    intro j hj
    simp only [hJdef, hS, mem_erase, mem_filter, mem_univ, true_and] at hj
    exact ⟨hj.2.2, hj.2.1, hj.1⟩
  have hJc : J.card = n - 1 := by
    have m1 : i1 ∈ S := by simp [hS, h1]
    have m2 : i2 ∈ S.erase i1 := by simp [hS, h2, d12.symm]
    rw [hJdef, Finset.card_erase_of_mem m2, Finset.card_erase_of_mem m1, hSc]
    omega
  have g0 := hg j0 h3 d13.symm d23.symm
  have coh : ∀ j ∈ J, ∃ lam mu c c' : F, lam ≠ 0 ∧
      (∀ ℓ, pl.IsCls a i1 ℓ → g j ℓ = lam * g j0 ℓ + c) ∧
      (∀ ℓ, pl.IsCls a i2 ℓ → g j ℓ = mu * g j0 ℓ + c') := by
    intro j hj
    obtain ⟨hja, hj1, hj2⟩ := hJ j hj
    by_cases hj0 : j = j0
    · subst hj0
      exact ⟨1, 1, 0, 0, one_ne_zero, fun ℓ _ => by ring, fun ℓ _ => by ring⟩
    · obtain ⟨t0, ht0, nt0⟩ := hspec i2 j0 j h2 h3 hja d23 (Ne.symm hj2) (Ne.symm hj0)
      obtain ⟨t1, ht1, nt1⟩ := hspec i1 j0 j h1 h3 hja d13 (Ne.symm hj1) (Ne.symm hj0)
      have gj := hg j hja hj1 hj2
      let κ : Fin 4 → P := ![i1, i2, j0, j]
      have hκ : Function.Injective κ := by
        intro x y hxy
        fin_cases x <;> fin_cases y
        all_goals first | rfl | (exfalso; revert hxy; simp [κ]; first | exact d12 | exact d12.symm | exact d13 | exact d13.symm | exact d23 | exact d23.symm | exact hj1 | exact hj1.symm | exact hj2 | exact hj2.symm | exact hj0 | exact Ne.symm hj0)
      have ha : ∀ i, pl.inc (κ i) a := by
        intro i; fin_cases i <;> simpa [κ]
      let t : Fin 4 → L → F := ![t0, t1, g j, g j0]
      have ht : ∀ i, t i ∈ pl.rel a F (sub3 κ i) ∧ t i ∉ pl.CC a F := by
        intro i
        fin_cases i
        · exact ⟨by simpa [sub3, κ, t] using ht0, by simpa [t] using nt0⟩
        · exact ⟨by simpa [sub3, κ, t] using ht1, by simpa [t] using nt1⟩
        · exact ⟨by simpa [sub3, κ, t] using gj.1, by simpa [t] using gj.2⟩
        · exact ⟨by simpa [sub3, κ, t] using g0.1, by simpa [t] using g0.2⟩
      obtain ⟨⟨lam, c, hl, hc⟩, ⟨mu, c', -, hc'⟩⟩ :=
        coherent_of_type hn1 hκ ha ht (hU κ hκ ha t ht)
      exact ⟨lam, mu, c, c', hl, by simpa [κ, t] using hc, by simpa [κ, t] using hc'⟩
  choose! lam mu c c' hl hc hc' using coh
  have hinj : Set.InjOn (fun j => mu j / lam j) J := by
    intro j hj j' hj' hr
    simp only at hr
    by_contra hne
    obtain ⟨hja, hj1, hj2⟩ := hJ j hj
    obtain ⟨hja', hj1', hj2'⟩ := hJ j' hj'
    have gj := hg j hja hj1 hj2
    have gj' := hg j' hja' hj1' hj2'
    have hK4 : ∀ k ∈ ({i1, i2, j, j'} : Finset P), pl.inc k a := by
      intro k hk
      simp only [mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl | rfl | rfl <;> assumption
    have hmem : lam j' • g j - lam j • g j' ∈ pl.rel a F {i1, i2, j, j'} :=
      Submodule.sub_mem _
        (Submodule.smul_mem _ _ (rel_mono (by intro x; simp only [mem_insert, mem_singleton]; tauto) gj.1))
        (Submodule.smul_mem _ _ (rel_mono (by intro x; simp only [mem_insert, mem_singleton]; tauto) gj'.1))
    have hlj := hl j hj
    have hlj' := hl j' hj'
    have hrr : lam j' * mu j = lam j * mu j' := by
      field_simp at hr
      linear_combination hr
    have c1 : pl.ConstOn a F (lam j' • g j - lam j • g j') i1 :=
      ⟨lam j' * c j - lam j * c j', fun ℓ hℓ => by
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hc j hj ℓ hℓ, hc j' hj' ℓ hℓ]
        ring⟩
    have c2 : pl.ConstOn a F (lam j' • g j - lam j • g j') i2 :=
      ⟨lam j' * c' j - lam j * c' j', fun ℓ hℓ => by
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hc' j hj ℓ hℓ, hc' j' hj' ℓ hℓ]
        linear_combination (g j0 ℓ) * hrr⟩
    obtain ⟨d, hd⟩ := constOn_of_but_two hn1 hK4 (u := j) (v := j') (by simp) (by simp) hne hmem
      (fun k hk hk1 hk2 => by
        simp only [mem_insert, mem_singleton] at hk
        rcases hk with rfl | rfl | rfl | rfl
        · exact c1
        · exact c2
        · exact absurd rfl hk1
        · exact absurd rfl hk2)
    apply gj.2
    apply three_mem_CC hn1 h1 h2 hja d12 hj1.symm hj2.symm gj.1 (Or.inr (Or.inr rfl))
    refine ⟨d / lam j', fun ℓ hℓ => ?_⟩
    have e1 := hd ℓ hℓ
    have hK3 : ∀ k ∈ ({i1, i2, j'} : Finset P), pl.inc k a := by
      intro k hk
      simp only [mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl | rfl <;> assumption
    have e2 : g j' ℓ = 0 := constOn_zero_of_not_mem hK3 gj'.1 hja
      (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨hj1, hj2, hne⟩) hℓ
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, e2, mul_zero, sub_zero] at e1
    field_simp
    linear_combination e1
  have hcard := Finset.card_le_card_of_injOn (fun j => mu j / lam j) (t := univ)
    (by intro x _; simp) hinj
  rw [hJc, Finset.card_univ] at hcard
  omega

/-- The form used for `F = ZMod p` and `n = p m`, `m ≥ 2`. -/
theorem no_plane_of_special_zmod {p m : ℕ} [Fact p.Prime] (hnm : n = p * m) (hm : 2 ≤ m)
    (hspec : ∀ u v w : P, pl.inc u a → pl.inc v a → pl.inc w a → u ≠ v → u ≠ w → v ≠ w →
      pl.Special a (ZMod p) {u, v, w})
    (hU : pl.TheoremUHyp a (ZMod p)) : False := by
  have hp := (Fact.out : p.Prime).two_le
  refine no_plane_of_special (F := ZMod p) ?_ hspec hU
  rw [ZMod.card, hnm]
  nlinarith

end ProjectivePlane

end MC
