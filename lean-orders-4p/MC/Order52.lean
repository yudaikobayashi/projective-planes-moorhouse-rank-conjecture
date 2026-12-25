import MC.ShapeIV
import MC.Tab13

/-! # Order 52 (`p = 13`): Theorem U, Lemma X, Theorems A and C without further hypotheses -/

namespace MC.ProjectivePlane

variable {P L : Type*} [Fintype P] [Fintype L] {pl : ProjectivePlane P L 52} {a : L}

theorem theoremU_52 : pl.TheoremUHyp a (ZMod 13) :=
  theoremU_4p_all (p := 13) (pl := pl) (by norm_num) Tab13.tabHyp

theorem lemmaX_52 : pl.LemmaXHyp a (ZMod 13) :=
  lemmaX_4p_all (p := 13) (pl := pl) (by norm_num) Tab13.tabHyp

/-- **Theorem A for order 52.** -/
theorem theoremA_52_final (hM : pl.HypM a (ZMod 13)) : False :=
  theoremA_4p_all (p := 13) (pl := pl) (by norm_num) Tab13.tabHyp hM

/-- **Theorem C for order 52.** -/
theorem theoremC_52_final (hM : pl.HypMn1 a (ZMod 13)) : False :=
  theoremC_4p_all (p := 13) (pl := pl) (by norm_num) Tab13.tabHyp hM

end MC.ProjectivePlane
