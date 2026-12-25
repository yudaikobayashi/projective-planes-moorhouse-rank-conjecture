import MC.Order4pFinal

/-!
# Theorem V (Theorem 12.7) for `p ≥ 7`

`const_word`, `const_word_all`, `const_word_f` use only the three relations of the 3-subnets that
contain the class `κ l`; the relation of the fourth 3-subnet is replaced by `0`.
-/

open Finset
open scoped Classical

namespace MC

namespace ProjectivePlane

variable {P L : Type*} [Fintype P] [Fintype L] {p : ℕ} [hpf : Fact p.Prime]

/-- **Theorem V for 4-nets of `Π ∖ a`**, order `4p`, every prime `p ≥ 7`. `κ` are four points of the line `a`
(four classes); the three 3-subnets that contain the class `κ l` are special, with non-constant
relations `t i`, `t j`, `t k`. Then a combination `t i + s t j + u t k` with `s, u ≠ 0` is constant on every class.
Nothing is assumed about the 3-subnet without `κ l`. -/
theorem theoremV_4p_ge7 (hp : 7 ≤ p) {pl : ProjectivePlane P L (4 * p)} {a : L} {κ : Fin 4 → P}
    (hκ : Function.Injective κ) (ha : ∀ q, pl.inc (κ q) a) {t : Fin 4 → L → ZMod p} {i j k l : Fin 4}
    (D : Dist i j k l)
    (ht : ∀ q, q ≠ l → t q ∈ pl.rel a (ZMod p) (sub3 κ q) ∧ t q ∉ pl.CC a (ZMod p)) :
    ∃ s u : ZMod p, s ≠ 0 ∧ u ≠ 0 ∧ pl.AllConstp a κ (w3 t i j k s u) := by
  have N : pl.Net4p a κ (Function.update t l 0) l :=
    net4p_of (by omega) hκ ha
    (fun q => by
      by_cases hq : q = l
      · subst hq; rw [Function.update_self]; exact Submodule.zero_mem _
      · rw [Function.update_of_ne hq]; exact (ht q hq).1)
    (fun q hq => by rw [Function.update_of_ne hq]; exact (ht q hq).2)
  have e : ∀ s u, w3 (Function.update t l 0) i j k s u = w3 t i j k s u := by
    intro s u
    funext ℓ
    simp only [w3, Function.update_of_ne D.il, Function.update_of_ne D.jl, Function.update_of_ne D.kl]
  have key : ∃ s u : ZMod p, s ≠ 0 ∧ u ≠ 0 ∧ pl.AllConstp a κ (w3 (Function.update t l 0) i j k s u) := by
    by_cases h17 : 17 ≤ p
    · exact const_word_f N h17 D
    · have hpr := hpf.out
      have hp' : p = 7 ∨ p = 11 ∨ p = 13 := by
        interval_cases p <;> first | (norm_num at hpr; done) | decide
      rcases hp' with rfl | rfl | rfl
      · exact const_word (pl := pl) N D
      · exact const_word_all N (by norm_num) Tab11.tabHyp D
      · exact const_word_all N (by norm_num) Tab13.tabHyp D
  obtain ⟨s, u, hs, hu, h⟩ := key
  exact ⟨s, u, hs, hu, e s u ▸ h⟩

end ProjectivePlane

end MC
