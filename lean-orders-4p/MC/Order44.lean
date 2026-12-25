import MC.TheoremU4p
import MC.Tab11

/-! # Order 44 (`p = 11`): Theorem U, Lemma X, Theorems A and C without further hypotheses -/

namespace MC.ProjectivePlane

variable {P L : Type*} [Fintype P] [Fintype L] {pl : ProjectivePlane P L 44} {a : L}

theorem theoremU_44 : pl.TheoremUHyp a (ZMod 11) :=
  theoremU_4p (p := 11) (pl := pl) (by norm_num) Tab11.tabHyp (by norm_num)

theorem lemmaX_44 : pl.LemmaXHyp a (ZMod 11) :=
  lemmaX_4p (p := 11) (pl := pl) (by norm_num) Tab11.tabHyp (by norm_num)

/-- **Theorem A for order 44.** -/
theorem theoremA_44_final (hM : pl.HypM a (ZMod 11)) : False :=
  theoremA_4p3 (p := 11) (pl := pl) (by norm_num) Tab11.tabHyp (by norm_num) hM

/-- **Theorem C for order 44.** -/
theorem theoremC_44_final (hM : pl.HypMn1 a (ZMod 11)) : False :=
  theoremC_4p3 (p := 11) (pl := pl) (by norm_num) Tab11.tabHyp (by norm_num) hM

end MC.ProjectivePlane
