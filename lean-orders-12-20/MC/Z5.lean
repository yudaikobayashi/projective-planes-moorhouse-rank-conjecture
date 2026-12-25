import MC.Z5Attr

/-!
# Arithmetic of `ZMod 5`

The simp set `z5` evaluates sums, differences, products and negatives of the numerals `0, …, 4` of
`ZMod 5` and decides equalities between them. (The lemmas are generated; each is `by decide`.)
-/

namespace MC

@[z5] lemma z5_sub_0_1 : (0 : ZMod 5) - 1 = 4 := by decide
@[z5] lemma z5_ne_0_1 : ((0 : ZMod 5) = 1) = False := eq_false (by decide)
@[z5] lemma z5_sub_0_2 : (0 : ZMod 5) - 2 = 3 := by decide
@[z5] lemma z5_ne_0_2 : ((0 : ZMod 5) = 2) = False := eq_false (by decide)
@[z5] lemma z5_sub_0_3 : (0 : ZMod 5) - 3 = 2 := by decide
@[z5] lemma z5_ne_0_3 : ((0 : ZMod 5) = 3) = False := eq_false (by decide)
@[z5] lemma z5_sub_0_4 : (0 : ZMod 5) - 4 = 1 := by decide
@[z5] lemma z5_ne_0_4 : ((0 : ZMod 5) = 4) = False := eq_false (by decide)
@[z5] lemma z5_ne_1_0 : ((1 : ZMod 5) = 0) = False := eq_false (by decide)
@[z5] lemma z5_add_1_1 : (1 : ZMod 5) + 1 = 2 := by decide
@[z5] lemma z5_add_1_2 : (1 : ZMod 5) + 2 = 3 := by decide
@[z5] lemma z5_sub_1_2 : (1 : ZMod 5) - 2 = 4 := by decide
@[z5] lemma z5_ne_1_2 : ((1 : ZMod 5) = 2) = False := eq_false (by decide)
@[z5] lemma z5_add_1_3 : (1 : ZMod 5) + 3 = 4 := by decide
@[z5] lemma z5_sub_1_3 : (1 : ZMod 5) - 3 = 3 := by decide
@[z5] lemma z5_ne_1_3 : ((1 : ZMod 5) = 3) = False := eq_false (by decide)
@[z5] lemma z5_add_1_4 : (1 : ZMod 5) + 4 = 0 := by decide
@[z5] lemma z5_sub_1_4 : (1 : ZMod 5) - 4 = 2 := by decide
@[z5] lemma z5_ne_1_4 : ((1 : ZMod 5) = 4) = False := eq_false (by decide)
@[z5] lemma z5_ne_2_0 : ((2 : ZMod 5) = 0) = False := eq_false (by decide)
@[z5] lemma z5_add_2_1 : (2 : ZMod 5) + 1 = 3 := by decide
@[z5] lemma z5_sub_2_1 : (2 : ZMod 5) - 1 = 1 := by decide
@[z5] lemma z5_ne_2_1 : ((2 : ZMod 5) = 1) = False := eq_false (by decide)
@[z5] lemma z5_add_2_2 : (2 : ZMod 5) + 2 = 4 := by decide
@[z5] lemma z5_mul_2_2 : (2 : ZMod 5) * 2 = 4 := by decide
@[z5] lemma z5_add_2_3 : (2 : ZMod 5) + 3 = 0 := by decide
@[z5] lemma z5_sub_2_3 : (2 : ZMod 5) - 3 = 4 := by decide
@[z5] lemma z5_mul_2_3 : (2 : ZMod 5) * 3 = 1 := by decide
@[z5] lemma z5_ne_2_3 : ((2 : ZMod 5) = 3) = False := eq_false (by decide)
@[z5] lemma z5_add_2_4 : (2 : ZMod 5) + 4 = 1 := by decide
@[z5] lemma z5_sub_2_4 : (2 : ZMod 5) - 4 = 3 := by decide
@[z5] lemma z5_mul_2_4 : (2 : ZMod 5) * 4 = 3 := by decide
@[z5] lemma z5_ne_2_4 : ((2 : ZMod 5) = 4) = False := eq_false (by decide)
@[z5] lemma z5_ne_3_0 : ((3 : ZMod 5) = 0) = False := eq_false (by decide)
@[z5] lemma z5_add_3_1 : (3 : ZMod 5) + 1 = 4 := by decide
@[z5] lemma z5_sub_3_1 : (3 : ZMod 5) - 1 = 2 := by decide
@[z5] lemma z5_ne_3_1 : ((3 : ZMod 5) = 1) = False := eq_false (by decide)
@[z5] lemma z5_add_3_2 : (3 : ZMod 5) + 2 = 0 := by decide
@[z5] lemma z5_sub_3_2 : (3 : ZMod 5) - 2 = 1 := by decide
@[z5] lemma z5_mul_3_2 : (3 : ZMod 5) * 2 = 1 := by decide
@[z5] lemma z5_ne_3_2 : ((3 : ZMod 5) = 2) = False := eq_false (by decide)
@[z5] lemma z5_add_3_3 : (3 : ZMod 5) + 3 = 1 := by decide
@[z5] lemma z5_mul_3_3 : (3 : ZMod 5) * 3 = 4 := by decide
@[z5] lemma z5_add_3_4 : (3 : ZMod 5) + 4 = 2 := by decide
@[z5] lemma z5_sub_3_4 : (3 : ZMod 5) - 4 = 4 := by decide
@[z5] lemma z5_mul_3_4 : (3 : ZMod 5) * 4 = 2 := by decide
@[z5] lemma z5_ne_3_4 : ((3 : ZMod 5) = 4) = False := eq_false (by decide)
@[z5] lemma z5_ne_4_0 : ((4 : ZMod 5) = 0) = False := eq_false (by decide)
@[z5] lemma z5_add_4_1 : (4 : ZMod 5) + 1 = 0 := by decide
@[z5] lemma z5_sub_4_1 : (4 : ZMod 5) - 1 = 3 := by decide
@[z5] lemma z5_ne_4_1 : ((4 : ZMod 5) = 1) = False := eq_false (by decide)
@[z5] lemma z5_add_4_2 : (4 : ZMod 5) + 2 = 1 := by decide
@[z5] lemma z5_sub_4_2 : (4 : ZMod 5) - 2 = 2 := by decide
@[z5] lemma z5_mul_4_2 : (4 : ZMod 5) * 2 = 3 := by decide
@[z5] lemma z5_ne_4_2 : ((4 : ZMod 5) = 2) = False := eq_false (by decide)
@[z5] lemma z5_add_4_3 : (4 : ZMod 5) + 3 = 2 := by decide
@[z5] lemma z5_sub_4_3 : (4 : ZMod 5) - 3 = 1 := by decide
@[z5] lemma z5_mul_4_3 : (4 : ZMod 5) * 3 = 2 := by decide
@[z5] lemma z5_ne_4_3 : ((4 : ZMod 5) = 3) = False := eq_false (by decide)
@[z5] lemma z5_add_4_4 : (4 : ZMod 5) + 4 = 3 := by decide
@[z5] lemma z5_mul_4_4 : (4 : ZMod 5) * 4 = 1 := by decide
@[z5] lemma z5_neg_1 : (-1 : ZMod 5) = 4 := by decide
@[z5] lemma z5_neg_2 : (-2 : ZMod 5) = 3 := by decide
@[z5] lemma z5_neg_3 : (-3 : ZMod 5) = 2 := by decide
@[z5] lemma z5_neg_4 : (-4 : ZMod 5) = 1 := by decide
attribute [z5] zero_add add_zero sub_zero sub_self neg_zero mul_one one_mul mul_zero zero_mul
  ite_true ite_false eq_self_iff_true

lemma z5_cases (u : ZMod 5) : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 := by revert u; decide

lemma forall_z5 {p : ZMod 5 → Prop} : (∀ u, p u) ↔ p 0 ∧ p 1 ∧ p 2 ∧ p 3 ∧ p 4 :=
  ⟨fun h => ⟨h 0, h 1, h 2, h 3, h 4⟩, fun ⟨h0, h1, h2, h3, h4⟩ u => by
    rcases z5_cases u with rfl | rfl | rfl | rfl | rfl <;> assumption⟩

lemma sum_z5 {M : Type*} [AddCommMonoid M] (f : ZMod 5 → M) : ∑ u, f u = f 0 + f 1 + f 2 + f 3 + f 4 :=
  Fin.sum_univ_five f

instance fact_prime_five : Fact (Nat.Prime 5) := ⟨by norm_num⟩

end MC
