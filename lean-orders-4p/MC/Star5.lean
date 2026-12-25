import MC.Star5CertA
import MC.Star5CertB

/-! # Proposition 3.5 (order 20) -/

namespace MC.Star5

/-- **Proposition 3.5.** -/
theorem prop35 (ρ σ : ZMod 5) (hρ : ρ ≠ 0) (hσ : σ ≠ 0) (f : Pt → ZMod 5) (h : Star ρ σ f) :
    False := by
  rcases z5_cases ρ with rfl | rfl | rfl | rfl | rfl <;> rcases z5_cases σ with rfl | rfl | rfl | rfl | rfl
  · exact hρ rfl
  · exact hρ rfl
  · exact hρ rfl
  · exact hρ rfl
  · exact hρ rfl
  · exact hσ rfl
  · exact C11.no f h
  · exact C12.no f h
  · exact C13.no f h
  · exact C14.no f h
  · exact hσ rfl
  · exact C21.no f h
  · exact C22.no f h
  · exact C23.no f h
  · exact C24.no f h
  · exact hσ rfl
  · exact C31.no f h
  · exact C32.no f h
  · exact C33.no f h
  · exact C34.no f h
  · exact hσ rfl
  · exact C41.no f h
  · exact C42.no f h
  · exact C43.no f h
  · exact C44.no f h

end MC.Star5
