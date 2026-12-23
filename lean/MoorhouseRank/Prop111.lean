import MoorhouseRank.Lemma110
import MoorhouseRank.LinAlg
import MoorhouseRank.PlaneNet

/-!
# Proposition 11.1

Let `Π` be a projective plane of order `n > 2`, `p` a prime with `p ∥ n`, and `H` a group of
homologies with centre `C` and axis `a`, `|H| = n - 1`, such that every homomorphism
`H → (ZMod p)ˣ` is trivial. Then for any three distinct points `y 0, y 1, y 2` of `a`, every
`F_p`-relation of the 3-net of `Π ∖ a` with these parallel classes is constant on each class.

(For `n = 2` the statement is false: in `PG(2, 2)` with `H = 1`, the affine plane of order 2 has
the non-constant relation `x + y + (x + y) = 0` over `F_2`.)
-/

open Finset Module
open scoped Classical

namespace MoorhouseRank

/-- The constant value assignments (constant on each family). -/
def constants {Y : Fin 3 → Type*} (p : ℕ) : Submodule (ZMod p) ((i : Fin 3) → Y i → ZMod p) where
  carrier := {g | ∀ i ℓ ℓ', g i ℓ = g i ℓ'}
  add_mem' := by
    intro f g hf hg i ℓ ℓ'
    show f i ℓ + g i ℓ = f i ℓ' + g i ℓ'
    rw [hf i ℓ ℓ', hg i ℓ ℓ']
  zero_mem' := by intro i ℓ ℓ'; rfl
  smul_mem' := by
    intro c f hf i ℓ ℓ'
    show c * f i ℓ = c * f i ℓ'
    rw [hf i ℓ ℓ']

/-- The constant relations have dimension at least `2`. -/
lemma two_le_finrank_constRel {X : Type*} {Y : Fin 3 → Type*} [∀ i, Fintype (Y i)]
    (N : ThreeNet X Y) (p : ℕ) [Fact p.Prime] (ℓ0 : Y 0) (ℓ2 : Y 2) :
    2 ≤ finrank (ZMod p) ↥(N.relations p ⊓ constants p) := by
  let t1 : (i : Fin 3) → Y i → ZMod p := fun i _ => ![1, -1, 0] i
  let t2 : (i : Fin 3) → Y i → ZMod p := fun i _ => ![0, 1, -1] i
  have m1 : t1 ∈ N.relations p ⊓ constants p :=
    Submodule.mem_inf.2 ⟨N.mem_relations.2 fun x => by simp [t1, Fin.sum_univ_three],
      by intro i ℓ ℓ'; rfl⟩
  have m2 : t2 ∈ N.relations p ⊓ constants p :=
    Submodule.mem_inf.2 ⟨N.mem_relations.2 fun x => by simp [t2, Fin.sum_univ_three],
      by intro i ℓ ℓ'; rfl⟩
  have hli : LinearIndependent (ZMod p)
      ![(⟨t1, m1⟩ : ↥(N.relations p ⊓ constants p)), ⟨t2, m2⟩] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h := congrArg Subtype.val hst
    have h0 := congrFun (congrFun h 0) ℓ0
    have h2 := congrFun (congrFun h 2) ℓ2
    simp [t1, t2] at h0 h2
    exact ⟨h0, h2⟩
  simpa using hli.fintype_card_le_finrank

variable {P L : Type*} [Fintype P] [Fintype L] {n : ℕ}

namespace ProjectivePlane

variable {pl : ProjectivePlane P L n} {a : L} {y : Fin 3 → P}
  (hy : Function.Injective y) (hya : ∀ i, pl.inc (y i) a)
  {H : Type*} [Group H] [MulAction H P] [MulAction H L] {C : P}
  (hH : IsHomologyGroup pl H C a)

include hy hya hH in
lemma axis_fixed (h : H) : h • a = a :=
  hH.fix_axis_line (hya 0) (hya 1) (hy.ne (by decide)) h

/-- `H` permutes each parallel class. -/
noncomputable def smulPar (h : H) {i : Fin 3} (ℓ : pl.ParLine a y i) : pl.ParLine a y i :=
  ⟨h • ℓ.1, hH.inc_smul_of_fix (hH.fix_axis h _ (hya i)) ℓ.2.1,
    fun e => ℓ.2.2 (MulAction.injective h (e.trans (axis_fixed hy hya hH h).symm))⟩

/-- The (right) action of `H` on value assignments. -/
noncomputable def rho (p : ℕ) (h : H) :
    ((i : Fin 3) → pl.ParLine a y i → ZMod p) →ₗ[ZMod p] ((i : Fin 3) → pl.ParLine a y i → ZMod p) where
  toFun f := fun i ℓ => f i (smulPar hy hya hH h ℓ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Representation step: `H` fixes every relation. -/
theorem relation_invariant [Fintype H] {p : ℕ} [Fact p.Prime] (hpn : p ∣ n) (hp2 : ¬ p ^ 2 ∣ n)
    (hcard : Fintype.card H = n - 1) (hchar : ∀ χ : H →* (ZMod p)ˣ, χ = 1)
    {f : (i : Fin 3) → pl.ParLine a y i → ZMod p} (hf : f ∈ (planeNet hy hya).relations p)
    (h : H) {i : Fin 3} (ℓ : pl.ParLine a y i) : f i (smulPar hy hya hH h ℓ) = f i ℓ := by
  have hn0 : n ≠ 0 := by rintro rfl; exact hp2 (dvd_zero _)
  have hC := hH.centre_not_on_axis
  let N := planeNet hy hya
  have hcardY : ∀ i, Fintype.card (pl.ParLine a y i) = n := card_parLine hya
  -- a line of family `i`: `y i C`
  have hyC : ∀ i, y i ≠ C := fun i e => hC (e ▸ hya i)
  let c : (i : Fin 3) → pl.ParLine a y i := fun i =>
    ⟨pl.join (y i) C (hyC i), pl.inc_join_left (hyC i), fun e => hC (by
      have h := pl.inc_join_right (hyC i)
      rw [e] at h
      exact h)⟩
  have hT2 := two_le_finrank_constRel N p (c 0) (c 2)
  have hR3 := N.finrank_relations_le_three hcardY hp2
  have hcardH : (Fintype.card H : ZMod p) ≠ 0 := by
    rw [hcard]
    intro hd
    have h1 : ((n : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).2 hpn
    have e : ((n : ℕ) : ZMod p) = ((n - 1 : ℕ) : ZMod p) + 1 := by
      rw [← Nat.cast_succ]; congr 1; omega
    rw [h1, hd, zero_add] at e
    exact zero_ne_one e
  have hone : ∀ v, rho hy hya hH p 1 v = v := by
    intro v; funext i ℓ
    show v i (smulPar hy hya hH 1 ℓ) = v i ℓ
    congr 1
    exact Subtype.ext (one_smul H ℓ.1)
  have hmul : ∀ g k v, rho hy hya hH p (g * k) v = rho hy hya hH p k (rho hy hya hH p g v) := by
    intro g k v; funext i ℓ
    show v i (smulPar hy hya hH (g * k) ℓ) = v i (smulPar hy hya hH g (smulPar hy hya hH k ℓ))
    congr 1
    exact Subtype.ext (mul_smul g k ℓ.1)
  have hR : ∀ k, ∀ v ∈ N.relations p, rho hy hya hH p k v ∈ N.relations p := by
    intro k v hv x
    have hx' : ¬ pl.inc (k • x.1) a := fun hh =>
      x.2 ((hH.inc_smul k x.1 a).1 (by rw [axis_fixed hy hya hH k]; exact hh))
    have e : ∀ i, smulPar hy hya hH k (N.cls i x) = N.cls i ⟨k • x.1, hx'⟩ := fun i =>
      (netCls_eq hya (x := ⟨k • x.1, hx'⟩) (ℓ := smulPar hy hya hH k (N.cls i x)) ((hH.inc_smul k x.1 _).2 (inc_netCls hya i x))).symm
    show ∑ i, v i (smulPar hy hya hH k (N.cls i x)) = 0
    simp only [e]
    exact hv _
  have hT : ∀ k, ∀ v ∈ N.relations p ⊓ constants p, rho hy hya hH p k v = v := by
    intro k v hv
    funext i ℓ
    exact (Submodule.mem_inf.1 hv).2 i _ _
  have := fixed_of_finrank_le_succ (rho hy hya hH p) hone hmul (N.relations p)
    (N.relations p ⊓ constants p) inf_le_left (by omega) hR hT hchar hcardH h f hf
  exact congrFun (congrFun this i) ℓ

/-- Orbit step: an `H`-invariant relation is constant on each class (needs `n > 2`). -/
theorem const_of_invariant [Fintype H] {p : ℕ} (hn : 2 < n) (hcard : Fintype.card H = n - 1)
    {f : (i : Fin 3) → pl.ParLine a y i → ZMod p} (hf : f ∈ (planeNet hy hya).relations p)
    (hinv : ∀ (h : H) (i : Fin 3) (ℓ : pl.ParLine a y i), f i (smulPar hy hya hH h ℓ) = f i ℓ) :
    ∀ i (ℓ ℓ' : pl.ParLine a y i), f i ℓ = f i ℓ' := by
  have hn2 : 2 ≤ n := hn.le
  have hC := hH.centre_not_on_axis
  let N := planeNet hy hya
  have hyC : ∀ i, y i ≠ C := fun i e => hC (e ▸ hya i)
  let c : (i : Fin 3) → pl.ParLine a y i := fun i =>
    ⟨pl.join (y i) C (hyC i), pl.inc_join_left (hyC i), fun e => hC (by
      have h := pl.inc_join_right (hyC i)
      rw [e] at h
      exact h)⟩
  have hCc : ∀ i, pl.inc C (c i).1 := fun i => pl.inc_join_right (hyC i)
  -- transitivity on the class minus `c i`
  have htrans : ∀ i (ℓ ℓ' : pl.ParLine a y i), ℓ ≠ c i → ℓ' ≠ c i → f i ℓ = f i ℓ' := by
    intro i ℓ ℓ' h1 h2
    obtain ⟨g, hg⟩ := hH.exists_smul_eq hn2 hcard (hya i) (hCc i) (c i).2.1 ℓ.2.1 ℓ.2.2
      (fun e => h1 (Subtype.ext e)) ℓ'.2.1 ℓ'.2.2 (fun e => h2 (Subtype.ext e))
    have : smulPar hy hya hH g ℓ = ℓ' := Subtype.ext hg
    rw [← this, hinv]
  -- the point `Q`, on a line `Cq` with `q ∈ a` not one of the `y i`
  obtain ⟨q, hqa, hqy⟩ := pl.exists_on_line_notMem a (univ.image y)
    (lt_of_le_of_lt Finset.card_image_le (by simp only [Finset.card_univ, Fintype.card_fin]; omega))
  have hqy' : ∀ i, q ≠ y i := fun i e => hqy (e ▸ Finset.mem_image_of_mem y (mem_univ i))
  have hCq : C ≠ q := fun e => hC (e ▸ hqa)
  obtain ⟨k, hCk, hqk⟩ := (pl.line_through C q hCq).exists
  obtain ⟨Q, hQk, hQC, hQq⟩ := pl.exists_on_line_ne hn2 k C q
  have hka : k ≠ a := fun e => hC (e ▸ hCk)
  have hQa : ¬ pl.inc Q a := fun h => hQq (pl.point_eq hka hQk h hqk hqa)
  let xQ : pl.AffPt a := ⟨Q, hQa⟩
  have hQc : ∀ i, N.cls i xQ ≠ c i := by
    intro i e
    have hQci : pl.inc Q (c i).1 := by rw [← e]; exact inc_netCls hya i xQ
    have hck : (c i).1 = k := pl.line_eq hQC hQci (hCc i) hQk hCk
    have hqci : pl.inc q (c i).1 := hck ▸ hqk
    exact hqy' i (pl.point_eq (c i).2.2 hqci hqa (c i).2.1 (hya i))
  have hrelQ : ∑ i, f i (N.cls i xQ) = 0 := hf xQ
  -- the points `P_j ≠ C` on `c j`
  have key : ∀ j, f j (c j) = f j (N.cls j xQ) := by
    intro j
    obtain ⟨P', hPc, hPC, hPy⟩ := pl.exists_on_line_ne hn2 (c j).1 C (y j)
    have hPa : ¬ pl.inc P' a := fun h => hPy (pl.point_eq (c j).2.2 hPc h (c j).2.1 (hya j))
    let xP : pl.AffPt a := ⟨P', hPa⟩
    have hPj : N.cls j xP = c j := netCls_eq hya (x := xP) hPc
    have hPi : ∀ i, i ≠ j → N.cls i xP ≠ c i := by
      intro i hij e
      have hPci : pl.inc P' (c i).1 := by rw [← e]; exact inc_netCls hya i xP
      exact hPC (pl.point_eq (parLine_ne hy hya hij (c i) (c j)) hPci hPc (hCc i) (hCc j))
    have hrelP : ∑ i, f i (N.cls i xP) = 0 := hf xP
    have eP : f j (N.cls j xP) + ∑ i ∈ univ.erase j, f i (N.cls i xP) = 0 := by
      rw [Finset.add_sum_erase _ (fun i => f i (N.cls i xP)) (mem_univ j)]; exact hrelP
    have eQ : f j (N.cls j xQ) + ∑ i ∈ univ.erase j, f i (N.cls i xQ) = 0 := by
      rw [Finset.add_sum_erase _ (fun i => f i (N.cls i xQ)) (mem_univ j)]; exact hrelQ
    have hsum : ∑ i ∈ univ.erase j, f i (N.cls i xP) = ∑ i ∈ univ.erase j, f i (N.cls i xQ) :=
      Finset.sum_congr rfl fun i hi => htrans i _ _ (hPi i (Finset.ne_of_mem_erase hi)) (hQc i)
    rw [hsum, hPj] at eP
    exact add_right_cancel (eP.trans eQ.symm)
  have hall : ∀ j (ℓ : pl.ParLine a y j), f j ℓ = f j (N.cls j xQ) := by
    intro j ℓ
    by_cases hℓ : ℓ = c j
    · rw [hℓ]; exact key j
    · exact htrans j _ _ hℓ (hQc j)
  intro j ℓ ℓ'
  rw [hall j ℓ, hall j ℓ']

end ProjectivePlane

/-- **Proposition 11.1.** Let `Π` be a projective plane of order `n > 2`, `p` a prime with
`p ∥ n`, and `H` a group of homologies of `Π` with centre `C` and axis `a`, `|H| = n - 1`, such that
every homomorphism `H → (ZMod p)ˣ` is trivial. Let `y 0, y 1, y 2` be distinct points of `a`.
Then every `F_p`-relation of the 3-net of `Π ∖ a` with the parallel classes `y 0, y 1, y 2`
(a value `f i ℓ` on each line `ℓ ≠ a` through `y i`, such that the three values at every point off
`a` add up to `0`) is constant on each class. -/
theorem prop_11_1 {P L : Type*} [Fintype P] [Fintype L] {n p : ℕ} [Fact p.Prime]
    (pl : ProjectivePlane P L n) (hpn : p ∣ n) (hp2 : ¬ p ^ 2 ∣ n) (hn : 2 < n)
    {H : Type*} [Group H] [Fintype H] [MulAction H P] [MulAction H L] {C : P} {a : L}
    (hH : IsHomologyGroup pl H C a) (hcard : Fintype.card H = n - 1)
    (hchar : ∀ χ : H →* (ZMod p)ˣ, χ = 1)
    (y : Fin 3 → P) (hy : Function.Injective y) (hya : ∀ i, pl.inc (y i) a)
    (f : (i : Fin 3) → {ℓ : L // pl.inc (y i) ℓ ∧ ℓ ≠ a} → ZMod p)
    (hf : ∀ x : P, ¬ pl.inc x a → ∀ ℓ : (i : Fin 3) → {ℓ : L // pl.inc (y i) ℓ ∧ ℓ ≠ a},
      (∀ i, pl.inc x (ℓ i).1) → ∑ i, f i (ℓ i) = 0) :
    ∀ i ℓ ℓ', f i ℓ = f i ℓ' := by
  have hfR : f ∈ (ProjectivePlane.planeNet hy hya).relations p :=
    (ProjectivePlane.planeNet hy hya).mem_relations.2 fun x =>
      hf x.1 x.2 (fun i => ProjectivePlane.netCls hya i x) fun i => ProjectivePlane.inc_netCls hya i x
  exact ProjectivePlane.const_of_invariant hy hya hH hn hcard hfR
    (fun h i ℓ => ProjectivePlane.relation_invariant hy hya hH hpn hp2 hcard hchar hfR h ℓ)

end MoorhouseRank
