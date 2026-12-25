import MC.Net20
import MC.Star5

/-!
# From the labelled 4-net to Prop. 3.5 (§3.4, Prop. 3.4, order 20)

`struct5_false`: a 4-net of `Π ∖ a` whose lines carry labels `(A_q, ψ_q)`, bijections of each class
onto `F_5 × F_5^*`, with the three pointwise relations of §3.4, does not exist.
-/

open Finset
open scoped Classical

namespace MC

namespace ProjectivePlane

variable {P L : Type*} [Fintype P] [Fintype L] {pl : ProjectivePlane P L 20} {a : L}

theorem struct5_false {ρ σ : ZMod 5} (hρ : ρ ≠ 0) (hσ : σ ≠ 0) {κ : Fin 4 → P}
    (hκ : Function.Injective κ) (ha : ∀ i, pl.inc (κ i) a) (A ψ : Fin 4 → L → ZMod 5)
    (hc : ∀ q s u, pl.cnt2 a (κ q) (A q) (ψ q) s u = if u = 0 then 0 else 1)
    (r1 : ∀ x, ¬ pl.inc x a → A 0 (pl.jn a x (κ 0)) + A 1 (pl.jn a x (κ 1)) +
      A 2 (pl.jn a x (κ 2)) = 0)
    (r2 : ∀ x, ¬ pl.inc x a → A 3 (pl.jn a x (κ 3)) = -(A 0 (pl.jn a x (κ 0)) +
      ψ 0 (pl.jn a x (κ 0)) + ρ * A 1 (pl.jn a x (κ 1)) + σ * ψ 1 (pl.jn a x (κ 1))))
    (r3 : ∀ x, ¬ pl.inc x a → ψ 0 (pl.jn a x (κ 0)) + ψ 1 (pl.jn a x (κ 1)) +
      ψ 2 (pl.jn a x (κ 2)) + ψ 3 (pl.jn a x (κ 3)) = 0) : False := by
  have ex : ∀ q s u, u ≠ 0 → ∃ ℓ, pl.IsCls a (κ q) ℓ ∧ A q ℓ = s ∧ ψ q ℓ = u := by
    intro q s u hu
    have h := hc q s u
    rw [if_neg hu] at h
    obtain ⟨ℓ, hℓ⟩ := Finset.card_pos.1 (lt_of_lt_of_eq Nat.zero_lt_one h.symm)
    simp only [mem_filter, mem_cls] at hℓ
    exact ⟨ℓ, hℓ⟩
  have nz : ∀ q ℓ, pl.IsCls a (κ q) ℓ → ψ q ℓ ≠ 0 := by
    intro q ℓ hℓ h0
    have h := hc q (A q ℓ) 0
    rw [if_pos rfl] at h
    have := Finset.card_eq_zero.1 h
    have hm : ℓ ∈ (pl.cls a (κ q)).filter (fun m => A q m = A q ℓ ∧ ψ q m = 0) :=
      Finset.mem_filter.2 ⟨mem_cls.2 hℓ, rfl, h0⟩
    rw [this] at hm
    exact absurd hm (by simp)
  have uniq : ∀ q ℓ m, pl.IsCls a (κ q) ℓ → pl.IsCls a (κ q) m → A q ℓ = A q m → ψ q ℓ = ψ q m →
      ℓ = m := by
    intro q ℓ m hℓ hm e1 e2
    have h := hc q (A q m) (ψ q m)
    rw [if_neg (nz q m hm)] at h
    exact Finset.card_le_one.1 (le_of_eq h) ℓ (Finset.mem_filter.2 ⟨mem_cls.2 hℓ, e1, e2⟩) m
      (Finset.mem_filter.2 ⟨mem_cls.2 hm, rfl, rfl⟩)
  have hpt : ∀ X : Star5.Pt, X.ok → ∃ x, ¬ pl.inc x a ∧ A 0 (pl.jn a x (κ 0)) = X.a1 ∧
      ψ 0 (pl.jn a x (κ 0)) = X.c1 ∧ A 1 (pl.jn a x (κ 1)) = X.a2 ∧
      ψ 1 (pl.jn a x (κ 1)) = X.c2 := by
    intro X hX
    obtain ⟨ℓ, hℓ, h1, h2⟩ := ex 0 X.a1 X.c1 hX.1
    obtain ⟨m, hm, h3, h4⟩ := ex 1 X.a2 X.c2 hX.2
    obtain ⟨x, hx, hxℓ, hxm⟩ := meet_aff (ha 0) (ha 1) (hκ.ne (by decide)) hℓ hm
    refine ⟨x, hx, ?_⟩
    rw [jn_eq_of_cls hx (ha 0) hℓ hxℓ, jn_eq_of_cls hx (ha 1) hm hxm]
    exact ⟨h1, h2, h3, h4⟩
  choose pt hp using hpt
  obtain ⟨f, hf⟩ : ∃ f : Star5.Pt → ZMod 5, ∀ (X : Star5.Pt) (h : X.ok),
      f X = ψ 2 (pl.jn a (pt X h) (κ 2)) :=
    ⟨fun X => if h : X.ok then ψ 2 (pl.jn a (pt X h) (κ 2)) else 0, fun X h => by simp [h]⟩
  refine Star5.prop35 ρ σ hρ hσ f ⟨?_, ?_, ?_⟩
  · intro X hX
    rw [hf X hX]
    exact nz 2 _ (isCls_jn (hp X hX).1 (ha 2))
  · intro X hX h0
    obtain ⟨p0, -, p2, -, p4⟩ := hp X hX
    apply nz 3 _ (isCls_jn p0 (ha 3))
    have := r3 _ p0
    rw [p2, p4, ← hf X hX] at this
    linear_combination this - h0
  · intro X Y hX hY i j hij l1 l2
    obtain ⟨p0, p1, p2, p3, p4⟩ := hp X hX
    obtain ⟨q0, q1, q2, q3, q4⟩ := hp Y hY
    have a1 := r1 _ p0; have a2 := r2 _ p0; have a3 := r3 _ p0
    have b1 := r1 _ q0; have b2 := r2 _ q0; have b3 := r3 _ q0
    rw [p1, p3] at a1
    rw [p1, p2, p3, p4] at a2
    rw [p2, p4, ← hf X hX] at a3
    rw [q1, q3] at b1
    rw [q1, q2, q3, q4] at b2
    rw [q2, q4, ← hf Y hY] at b3
    have same : ∀ k : Fin 4, Star5.lab ρ σ k X (f X) = Star5.lab ρ σ k Y (f Y) →
        pl.jn a (pt X hX) (κ k) = pl.jn a (pt Y hY) (κ k) := by
      intro k hk
      apply uniq k _ _ (isCls_jn p0 (ha k)) (isCls_jn q0 (ha k))
      · fin_cases k
        · have := congrArg Prod.fst hk
          simp only [Star5.lab] at this
          exact p1.trans (this.trans q1.symm)
        · have := congrArg Prod.fst hk
          simp only [Star5.lab] at this
          exact p3.trans (this.trans q3.symm)
        · have := congrArg Prod.fst hk
          simp only [Star5.lab] at this
          show A 2 (pl.jn a (pt X hX) (κ 2)) = A 2 (pl.jn a (pt Y hY) (κ 2))
          linear_combination a1 - b1 - this
        · have := congrArg Prod.fst hk
          simp only [Star5.lab] at this
          show A 3 (pl.jn a (pt X hX) (κ 3)) = A 3 (pl.jn a (pt Y hY) (κ 3))
          linear_combination a2 - b2 - this
      · fin_cases k
        · have := congrArg Prod.snd hk
          simp only [Star5.lab] at this
          exact p2.trans (this.trans q2.symm)
        · have := congrArg Prod.snd hk
          simp only [Star5.lab] at this
          exact p4.trans (this.trans q4.symm)
        · have := congrArg Prod.snd hk
          simp only [Star5.lab] at this
          show ψ 2 (pl.jn a (pt X hX) (κ 2)) = ψ 2 (pl.jn a (pt Y hY) (κ 2))
          rw [← hf X hX, ← hf Y hY]; exact this
        · have := congrArg Prod.snd hk
          simp only [Star5.lab] at this
          show ψ 3 (pl.jn a (pt X hX) (κ 3)) = ψ 3 (pl.jn a (pt Y hY) (κ 3))
          linear_combination a3 - b3 - this
    have e : pt X hX = pt Y hY :=
      aff_ext (ha i) (ha j) (hκ.ne hij) p0 q0 (same i l1) (same j l2)
    rw [e] at p1 p2 p3 p4
    have e1 := p1.symm.trans q1
    have e2 := p2.symm.trans q2
    have e3 := p3.symm.trans q3
    have e4 := p4.symm.trans q4
    cases X; cases Y
    simp only at e1 e2 e3 e4
    subst e1; subst e2; subst e3; subst e4; rfl

end ProjectivePlane

end MC
