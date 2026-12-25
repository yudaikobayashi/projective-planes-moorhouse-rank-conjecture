import MC.LemmaX
import MC.TheoremU
import MC.TheoremU20
import MC.TheoremU28
import MC.Order44
import MC.Order52
import MC.TabGen

/-!
# Theorems A and C for every order `4p`, `p` an odd prime

`p = 3, 5, 7, 11, 13` are unconditional (`n = 12, 20, 28, 44, 52`). For `p ≥ 17` the word table
`TabHyp p` is reduced (`TabGen.tabHyp_of_nu`) to the cases `ν = 3` (`TabKill p 3`) and `ν = 4`
(`TabConc p`); the case `ν = 2` is proved for every `p > 10` (`TabGen.tabKill2`).

The final theorems, without these two assumptions, are in `Order4pFinal`; they use this file for
`p ≤ 13`.
-/

namespace MC.ProjectivePlane

variable {P L : Type*} [Fintype P] [Fintype L]

/-- `TabHyp p` for `p ≥ 17`, from the two remaining cases. -/
theorem tabHyp_ge17 {p : ℕ} [Fact p.Prime] (hp : 17 ≤ p) (h3 : TabKill p 3) (h4 : TabConc p) :
    TabHyp p :=
  TabGen.tabHyp_of_nu (by omega) (TabGen.tabKill2 (by omega)) h3 h4

/-- **Theorem A for every order `4p`** (`p` an odd prime). For `p ≥ 17` it assumes the two
finite statements `TabKill p 3` and `TabConc p`. -/
theorem theoremA_4p {p : ℕ} [hpf : Fact p.Prime] (hp : p ≠ 2)
    (h3 : 17 ≤ p → TabKill p 3) (h4 : 17 ≤ p → TabConc p)
    {pl : ProjectivePlane P L (4 * p)} {a : L} (hM : pl.HypM a (ZMod p)) : False := by
  have hpr := hpf.out
  by_cases hs : p ≤ 16
  · interval_cases p
    all_goals first
      | (norm_num at hpr; done)
      | exact absurd rfl hp
      | exact theoremA_12_final (pl := pl) hM
      | exact theoremA_20_final (pl := pl) hM
      | exact theoremA_28_final (pl := pl) hM
      | exact theoremA_44_final (pl := pl) hM
      | exact theoremA_52_final (pl := pl) hM
  · exact theoremA_4p_all (by omega) (tabHyp_ge17 (by omega) (h3 (by omega)) (h4 (by omega))) hM

/-- **Theorem C for every order `4p`** (`p` an odd prime). For `p ≥ 17` it assumes the two
finite statements `TabKill p 3` and `TabConc p`. -/
theorem theoremC_4p {p : ℕ} [hpf : Fact p.Prime] (hp : p ≠ 2)
    (h3 : 17 ≤ p → TabKill p 3) (h4 : 17 ≤ p → TabConc p)
    {pl : ProjectivePlane P L (4 * p)} {a : L} (hM : pl.HypMn1 a (ZMod p)) : False := by
  have hpr := hpf.out
  by_cases hs : p ≤ 16
  · interval_cases p
    all_goals first
      | (norm_num at hpr; done)
      | exact absurd rfl hp
      | exact theoremC_12_final (pl := pl) hM
      | exact theoremC_20_final (pl := pl) hM
      | exact theoremC_28_final (pl := pl) hM
      | exact theoremC_44_final (pl := pl) hM
      | exact theoremC_52_final (pl := pl) hM
  · exact theoremC_4p_all (by omega) (tabHyp_ge17 (by omega) (h3 (by omega)) (h4 (by omega))) hM

end MC.ProjectivePlane
