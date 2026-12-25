import MC.Net4
import MC.Prop36Def

/-!
# From the labelled 4-net to `Prop36` (§3.4, Prop. 3.4)

`struct_false`: a 4-net of `Π ∖ a` whose lines carry labels `(α_i, ψ_i) ∈ F_3 × F_3` with the
multiplicities `2` (for `ψ = 0`) and `1` (for `ψ ≠ 0`) and with the three pointwise relations of
§3.4 gives functions `F, G` as in `Prop36`.
-/

open Finset
open scoped Classical

namespace MC

lemma card_lab (s c : ZMod 3) :
    Fintype.card {k : Fin 12 // (al k, ps k) = (s, c)} = if c = 0 then 2 else 1 := by
  rcases z3_cases s with rfl | rfl | rfl <;> rcases z3_cases c with rfl | rfl | rfl <;>
    decide +kernel

namespace ProjectivePlane

variable {P L : Type*} [Fintype P] [Fintype L] {pl : ProjectivePlane P L 12} {a : L}

/-- A numbering of the lines of a class that carries the given labels to the standard ones. -/
lemma exists_label_equiv {i : P} (α ψ : L → ZMod 3)
    (hc : ∀ s c, ((pl.cls a i).filter (fun ℓ => α ℓ = s ∧ ψ ℓ = c)).card = if c = 0 then 2 else 1) :
    ∃ e : {ℓ : L // pl.IsCls a i ℓ} ≃ Fin 12, ∀ ℓ, al (e ℓ) = α ℓ.1 ∧ ps (e ℓ) = ψ ℓ.1 := by
  have hcard : ∀ z : ZMod 3 × ZMod 3,
      Fintype.card {ℓ : {ℓ : L // pl.IsCls a i ℓ} // (α ℓ.1, ψ ℓ.1) = z} =
        Fintype.card {k : Fin 12 // (al k, ps k) = z} := by
    rintro ⟨s, c⟩
    rw [card_lab, ← hc s c]
    refine (Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun ℓ : L => pl.IsCls a i ℓ) (fun ℓ : L => (α ℓ, ψ ℓ) = (s, c)))).trans ?_
    apply Fintype.card_of_subtype
    intro ℓ
    simp [Prod.ext_iff]
  let f : {ℓ : L // pl.IsCls a i ℓ} → ZMod 3 × ZMod 3 := fun ℓ => (α ℓ.1, ψ ℓ.1)
  let g : Fin 12 → ZMod 3 × ZMod 3 := fun k => (al k, ps k)
  let E : ∀ z, {ℓ // f ℓ = z} ≃ {k // g k = z} := fun z => Fintype.equivOfCardEq (hcard z)
  refine ⟨Equiv.ofFiberEquiv E, fun ℓ => ?_⟩
  have := Equiv.ofFiberEquiv_map E ℓ
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

theorem struct_false (h36 : Prop36) {c0 c1 c2 c3 : P} (h0 : pl.inc c0 a) (h1 : pl.inc c1 a)
    (h2 : pl.inc c2 a) (h3 : pl.inc c3 a) (d01 : c0 ≠ c1) (d02 : c0 ≠ c2) (d03 : c0 ≠ c3)
    (d12 : c1 ≠ c2) (d13 : c1 ≠ c3) (d23 : c2 ≠ c3)
    (α0 α1 α2 α3 ψ0 ψ1 ψ2 ψ3 : L → ZMod 3)
    (hc0 : ∀ s c, ((pl.cls a c0).filter (fun ℓ => α0 ℓ = s ∧ ψ0 ℓ = c)).card = if c = 0 then 2 else 1)
    (hc1 : ∀ s c, ((pl.cls a c1).filter (fun ℓ => α1 ℓ = s ∧ ψ1 ℓ = c)).card = if c = 0 then 2 else 1)
    (hc2 : ∀ s c, ((pl.cls a c2).filter (fun ℓ => α2 ℓ = s ∧ ψ2 ℓ = c)).card = if c = 0 then 2 else 1)
    (hc3 : ∀ s c, ((pl.cls a c3).filter (fun ℓ => α3 ℓ = s ∧ ψ3 ℓ = c)).card = if c = 0 then 2 else 1)
    (r1 : ∀ x, ¬ pl.inc x a →
      α0 (pl.jn a x c0) + α1 (pl.jn a x c1) + α2 (pl.jn a x c2) = 0)
    (r2 : ∀ x, ¬ pl.inc x a → α3 (pl.jn a x c3) =
      α0 (pl.jn a x c0) - α1 (pl.jn a x c1) - ψ0 (pl.jn a x c0) + ψ1 (pl.jn a x c1))
    (r3 : ∀ x, ¬ pl.inc x a →
      ψ0 (pl.jn a x c0) + ψ1 (pl.jn a x c1) + ψ2 (pl.jn a x c2) + ψ3 (pl.jn a x c3) = 0) :
    False := by
  obtain ⟨e0, he0⟩ := exists_label_equiv (pl := pl) (a := a) (i := c0) α0 ψ0 hc0
  obtain ⟨e1, he1⟩ := exists_label_equiv (pl := pl) (a := a) (i := c1) α1 ψ1 hc1
  obtain ⟨e2, he2⟩ := exists_label_equiv (pl := pl) (a := a) (i := c2) α2 ψ2 hc2
  obtain ⟨e3, he3⟩ := exists_label_equiv (pl := pl) (a := a) (i := c3) α3 ψ3 hc3
  have hpt : ∀ (ℓ0 : {ℓ : L // pl.IsCls a c0 ℓ}) (ℓ1 : {ℓ : L // pl.IsCls a c1 ℓ}),
      ∃ x, ¬ pl.inc x a ∧ pl.inc x ℓ0.1 ∧ pl.inc x ℓ1.1 :=
    fun ℓ0 ℓ1 => meet_aff h0 h1 d01 ℓ0.2 ℓ1.2
  choose pt hpt using hpt
  obtain ⟨pp, hpp⟩ : ∃ pp : Fin 12 → Fin 12 → P, ∀ x y, pp x y = pt (e0.symm x) (e1.symm y) :=
    ⟨_, fun _ _ => rfl⟩
  have A : ∀ x y, ¬ pl.inc (pp x y) a := fun x y => by rw [hpp]; exact (hpt _ _).1
  have B0 : ∀ x y, pl.jn a (pp x y) c0 = (e0.symm x).1 := fun x y =>
    jn_eq_of_cls (A x y) h0 (e0.symm x).2 (by rw [hpp]; exact (hpt _ _).2.1)
  have B1 : ∀ x y, pl.jn a (pp x y) c1 = (e1.symm y).1 := fun x y =>
    jn_eq_of_cls (A x y) h1 (e1.symm y).2 (by rw [hpp]; exact (hpt _ _).2.2)
  have ppinj : ∀ x y x' y', pp x y = pp x' y' → x = x' ∧ y = y' := by
    intro x y x' y' h
    have q0 := B0 x y
    have q1 := B1 x y
    rw [h] at q0 q1
    exact ⟨e0.symm.injective (Subtype.ext (q0.symm.trans (B0 x' y'))).symm.symm,
      e1.symm.injective (Subtype.ext (q1.symm.trans (B1 x' y'))).symm.symm⟩
  have lab0 : ∀ x y, α0 (pl.jn a (pp x y) c0) = al x ∧ ψ0 (pl.jn a (pp x y) c0) = ps x := by
    intro x y
    have := he0 (e0.symm x)
    rw [Equiv.apply_symm_apply] at this
    rw [B0]
    exact ⟨this.1.symm, this.2.symm⟩
  have lab1 : ∀ x y, α1 (pl.jn a (pp x y) c1) = al y ∧ ψ1 (pl.jn a (pp x y) c1) = ps y := by
    intro x y
    have := he1 (e1.symm y)
    rw [Equiv.apply_symm_apply] at this
    rw [B1]
    exact ⟨this.1.symm, this.2.symm⟩
  obtain ⟨F, hF⟩ : ∃ F : Fin 12 → Fin 12 → Fin 12,
      ∀ x y, F x y = e2 ⟨pl.jn a (pp x y) c2, isCls_jn (A x y) h2⟩ := ⟨_, fun _ _ => rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : Fin 12 → Fin 12 → Fin 12,
      ∀ x y, G x y = e3 ⟨pl.jn a (pp x y) c3, isCls_jn (A x y) h3⟩ := ⟨_, fun _ _ => rfl⟩
  have Fl : ∀ x y, al (F x y) = α2 (pl.jn a (pp x y) c2) ∧ ps (F x y) = ψ2 (pl.jn a (pp x y) c2) :=
    fun x y => by rw [hF]; exact he2 _
  have Gl : ∀ x y, al (G x y) = α3 (pl.jn a (pp x y) c3) ∧ ps (G x y) = ψ3 (pl.jn a (pp x y) c3) :=
    fun x y => by rw [hG]; exact he3 _
  have Fj : ∀ x y x' y', F x y = F x' y' → pl.jn a (pp x y) c2 = pl.jn a (pp x' y') c2 := by
    intro x y x' y' h
    rw [hF, hF] at h
    exact congrArg Subtype.val (e2.injective h)
  have Gj : ∀ x y x' y', G x y = G x' y' → pl.jn a (pp x y) c3 = pl.jn a (pp x' y') c3 := by
    intro x y x' y' h
    rw [hG, hG] at h
    exact congrArg Subtype.val (e3.injective h)
  apply h36
  refine ⟨F, G, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    have := r1 _ (A x y)
    rw [(lab0 x y).1, (lab1 x y).1] at this
    rw [(Fl x y).1]
    linear_combination this
  · intro x y
    have := r2 _ (A x y)
    rw [(lab0 x y).1, (lab1 x y).1, (lab0 x y).2, (lab1 x y).2] at this
    rw [(Gl x y).1]
    exact this
  · intro x y
    have := r3 _ (A x y)
    rw [(lab0 x y).2, (lab1 x y).2] at this
    rw [(Fl x y).2, (Gl x y).2]
    linear_combination this
  · intro x y y' h
    exact (ppinj _ _ _ _ (aff_ext h0 h2 d02 (A x y) (A x y') ((B0 x y).trans (B0 x y').symm)
      (Fj _ _ _ _ h))).2
  · intro x x' y h
    exact (ppinj _ _ _ _ (aff_ext h1 h2 d12 (A x y) (A x' y) ((B1 x y).trans (B1 x' y).symm)
      (Fj _ _ _ _ h))).1
  · intro x y y' h
    exact (ppinj _ _ _ _ (aff_ext h0 h3 d03 (A x y) (A x y') ((B0 x y).trans (B0 x y').symm)
      (Gj _ _ _ _ h))).2
  · intro x x' y h
    exact (ppinj _ _ _ _ (aff_ext h1 h3 d13 (A x y) (A x' y) ((B1 x y).trans (B1 x' y).symm)
      (Gj _ _ _ _ h))).1
  · intro x y x' y' hF' hG'
    exact ppinj _ _ _ _ (aff_ext h2 h3 d23 (A x y) (A x' y') (Fj _ _ _ _ hF') (Gj _ _ _ _ hG'))

end ProjectivePlane

end MC
