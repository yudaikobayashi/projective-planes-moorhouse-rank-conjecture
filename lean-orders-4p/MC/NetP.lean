import MC.CycP
import MC.Net20

/-!
# Counting in the nets of `Π ∖ a`, for every prime `p` and every order `n = p m`

* `cntp i f u`: the number of lines `ℓ` of the class `i` with `f ℓ = u`; `Balp i f`: it does not
  depend on `u`.
* `ridge`: the sum over the `p + 1` lines through a point of `F_p²` of the counts of `(f, g)`.
* `balp_of_rel` (Lemma 2.1), `pairingp`, `rule_Rp` (Lemma 3.1), `rule_F2p`.
* `homo_word`: homometry of the four components of a word.
* `fourth_const`: if three components of a word have multiplicities constant mod `p`, so has the
  fourth (`F_p[C_p]` is local and the counts divided by `p` have sum prime to `p`).
* `moment`: the second-moment inequality `∑ (S − v)(S − v − p) ≥ 0`.
-/

open Finset
open scoped Classical

namespace MC

lemma const_of_period {p : ℕ} [Fact p.Prime] {M : Type*} {h : ZMod p → M} {d : ZMod p} (hd : d ≠ 0)
    (H : ∀ y, h (y + d) = h y) (u : ZMod p) : h u = h 0 := by
  have : ∀ k : ℕ, h (k * d) = h 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [← ih, ← H (k * d)]; congr 1; push_cast; ring
  have e := this (u * d⁻¹).val
  rwa [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hd, mul_one] at e

namespace ProjectivePlane

variable {P L : Type*} [Fintype P] [Fintype L] {p : ℕ} [Fact p.Prime] {n : ℕ}

variable (pl : ProjectivePlane P L n) (a : L)

/-- The number of lines `ℓ` of the class `i` with `f ℓ = u`. -/
noncomputable def cntp (i : P) (f : L → ZMod p) (u : ZMod p) : ℕ :=
  ((pl.cls a i).filter (fun ℓ => f ℓ = u)).card

/-- `f` is balanced on the class `i`. -/
def Balp (i : P) (f : L → ZMod p) : Prop := ∀ u, pl.cntp a i f u = pl.cntp a i f 0

/-- The number of lines of the class `i` with `f = x` and `g = y`. -/
noncomputable def cntp2 (i : P) (f g : L → ZMod p) (x y : ZMod p) : ℕ :=
  ((pl.cls a i).filter (fun ℓ => f ℓ = x ∧ g ℓ = y)).card

variable {pl a}

/-- Sums over a class through the multiplicities. -/
lemma sum_clsp (i : P) (f : L → ZMod p) (φ : ZMod p → ℤ) :
    ∑ ℓ ∈ pl.cls a i, φ (f ℓ) = ∑ u, (pl.cntp a i f u : ℤ) * φ u := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := pl.cls a i) (t := univ) (g := f)
    (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_congr rfl (g := fun _ => φ u) (fun ℓ hℓ => by rw [(Finset.mem_filter.1 hℓ).2]),
    Finset.sum_const, nsmul_eq_mul]
  rfl

lemma cntp_sum {i : P} (hi : pl.inc i a) (f : L → ZMod p) : ∑ u, pl.cntp a i f u = n := by
  have := sum_clsp (pl := pl) (a := a) i f (fun _ => 1)
  rw [Finset.sum_const, card_cls hi] at this
  simp only [nsmul_eq_mul, mul_one] at this
  exact_mod_cast this.symm

lemma balp_cnt {m : ℕ} (hn : n = p * m) {i : P} (hi : pl.inc i a) {f : L → ZMod p}
    (h : pl.Balp a i f) (u : ZMod p) : pl.cntp a i f u = m := by
  have := cntp_sum hi f
  rw [Finset.sum_congr rfl (fun u _ => h u), Finset.sum_const, Finset.card_univ, ZMod.card,
    smul_eq_mul] at this
  rw [h u]
  exact Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos (this.trans hn)

lemma cntp_congr {i : P} {f g : L → ZMod p} (h : ∀ ℓ, pl.IsCls a i ℓ → g ℓ = f ℓ) (u : ZMod p) :
    pl.cntp a i g u = pl.cntp a i f u := by
  unfold cntp
  congr 1
  apply Finset.filter_congr
  intro ℓ hℓ
  rw [h ℓ (mem_cls.1 hℓ)]

lemma cntp_smul {i : P} {f g : L → ZMod p} {c : ZMod p} (hc : c ≠ 0)
    (h : ∀ ℓ, pl.IsCls a i ℓ → g ℓ = c * f ℓ) (u : ZMod p) :
    pl.cntp a i g u = pl.cntp a i f (c⁻¹ * u) := by
  unfold cntp
  congr 1
  apply Finset.filter_congr
  intro ℓ hℓ
  rw [h ℓ (mem_cls.1 hℓ)]
  constructor
  · rintro rfl; rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  · intro e; rw [e, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]

lemma balp_smul {i : P} {f g : L → ZMod p} {c : ZMod p} (hc : c ≠ 0)
    (h : ∀ ℓ, pl.IsCls a i ℓ → g ℓ = c * f ℓ) (hb : pl.Balp a i f) : pl.Balp a i g := by
  intro u
  rw [cntp_smul hc h, cntp_smul hc h, hb, hb (c⁻¹ * 0)]

lemma balp_smul_iff {i : P} {f g : L → ZMod p} {c : ZMod p} (hc : c ≠ 0)
    (h : ∀ ℓ, pl.IsCls a i ℓ → g ℓ = c * f ℓ) : pl.Balp a i g ↔ pl.Balp a i f :=
  ⟨balp_smul (inv_ne_zero hc) (fun ℓ hℓ => by
    rw [h ℓ hℓ, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]), balp_smul hc h⟩

lemma balp_congr {i : P} {f g : L → ZMod p} (h : ∀ ℓ, pl.IsCls a i ℓ → g ℓ = f ℓ) :
    pl.Balp a i g ↔ pl.Balp a i f :=
  balp_smul_iff one_ne_zero (fun ℓ hℓ => by rw [h ℓ hℓ, one_mul])

lemma balp_zero {i : P} {f : L → ZMod p} {m : ℕ} (hn : n = p * m) (hi : pl.inc i a)
    (hm : m ≠ 0) (h : ∀ ℓ, pl.IsCls a i ℓ → f ℓ = 0) : ¬ pl.Balp a i f := by
  intro hb
  have h1 := balp_cnt hn hi hb 1
  apply hm
  rw [← h1]
  unfold cntp
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro ℓ hℓ e
  rw [h ℓ (mem_cls.1 hℓ)] at e
  exact zero_ne_one e

/-! ## The `p + 1` lines through a point -/

lemma ptp (X Y x y : ZMod p) : (∑ s : ZMod p, if X + s * Y = x + s * y then 1 else 0) +
    (if Y = y then 1 else 0) = 1 + p * (if X = x ∧ Y = y then 1 else 0) := by
  by_cases hY : Y = y
  · subst hY
    by_cases hX : X = x
    · subst hX
      simp only [and_self, if_true, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
      omega
    · simp [hX]
  · have h1 : Y - y ≠ 0 := sub_ne_zero.2 hY
    have : ∀ s : ZMod p, (X + s * Y = x + s * y) ↔ s = (x - X) * (Y - y)⁻¹ := by
      intro s
      rw [eq_mul_inv_iff_mul_eq₀ h1]
      constructor <;> intro h <;> linear_combination h
    simp only [this, hY, and_false, if_false, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    omega

lemma ridge {i : P} (hi : pl.inc i a) (f g : L → ZMod p) (x y : ZMod p) :
    ∑ s : ZMod p, pl.cntp a i (fun ℓ => f ℓ + s * g ℓ) (x + s * y) + pl.cntp a i g y =
      n + p * pl.cntp2 a i f g x y := by
  have e := Finset.sum_congr (rfl : pl.cls a i = pl.cls a i) (fun ℓ _ => ptp (f ℓ) (g ℓ) x y)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_const,
    ← Finset.mul_sum, card_cls hi] at e
  simp only [← Finset.card_filter, smul_eq_mul, mul_one] at e
  exact e

/-- If `g` and `f + s g` for `s ∉ A` are balanced, the other counts add up to
`p N(x, y) + (|A| − 1) m`. -/
lemma ridge_bal {m : ℕ} (hn : n = p * m) {i : P} (hi : pl.inc i a) {f g : L → ZMod p}
    (hg : pl.Balp a i g) (A : Finset (ZMod p))
    (hA : ∀ s, s ∉ A → pl.Balp a i (fun ℓ => f ℓ + s * g ℓ)) (x y : ZMod p) :
    ∑ s ∈ A, pl.cntp a i (fun ℓ => f ℓ + s * g ℓ) (x + s * y) + m =
      A.card * m + p * pl.cntp2 a i f g x y := by
  have e := ridge hi f g x y
  rw [balp_cnt hn hi hg, ← Finset.sum_add_sum_compl A,
    Finset.sum_congr rfl (fun s hs => balp_cnt hn hi (hA s (Finset.mem_compl.1 hs)) (x + s * y)),
    Finset.sum_const, Finset.card_compl, ZMod.card, smul_eq_mul] at e
  have hc : A.card ≤ p := by simpa [ZMod.card] using Finset.card_le_univ A
  have : (p - A.card) * m + A.card * m = p * m := by rw [← add_mul]; congr 1; omega
  omega

/-- (F2): on a class, `g` or one of the `f + s g` is not balanced. -/
lemma rule_F2p {m : ℕ} (hn : n = p * m) (hpm : ¬ p ∣ m) {i : P} (hi : pl.inc i a)
    {f g : L → ZMod p} (hg : pl.Balp a i g) :
    ∃ s : ZMod p, ¬ pl.Balp a i (fun ℓ => f ℓ + s * g ℓ) := by
  by_contra hc
  push_neg at hc
  have := ridge_bal hn hi hg ∅ (fun s _ => hc s) 0 0
  simp only [Finset.sum_empty, Finset.card_empty, zero_mul, zero_add] at this
  exact hpm ⟨_, this⟩

/-! ## Lemma 2.1 -/

lemma cntp_mul_eq {u v w : P} (hu : pl.inc u a) (hv : pl.inc v a) (hw : pl.inc w a) (huv : u ≠ v)
    (huw : u ≠ w) {g : L → ZMod p}
    (hrel : ∀ x, ¬ pl.inc x a → g (pl.jn a x u) + g (pl.jn a x v) + g (pl.jn a x w) = 0)
    (s r : ZMod p) :
    pl.cntp a u g s * pl.cntp a v g r = pl.cntp a u g s * pl.cntp a w g (-s - r) := by
  have e1 := card_aff_pair hu hv huv (fun ℓ => g ℓ = s) (fun ℓ => g ℓ = r)
  have e2 := card_aff_pair hu hw huw (fun ℓ => g ℓ = s) (fun ℓ => g ℓ = -s - r)
  refine e1.symm.trans (Eq.trans ?_ e2)
  congr 1
  apply Finset.filter_congr
  intro x hx
  have := hrel x (mem_aff.1 hx)
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by linear_combination this - h1 - h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by linear_combination this - h1 - h2⟩

/-- **Lemma 2.1.** If the component on the class `u` of a relation of the 3-net `{u, v, w}` is not
constant, the component on `w` is balanced. -/
lemma balp_of_rel {u v w : P} (hu : pl.inc u a) (hv : pl.inc v a) (hw : pl.inc w a) (huv : u ≠ v)
    (huw : u ≠ w) (hn1 : 1 ≤ n) {g : L → ZMod p}
    (hrel : ∀ x, ¬ pl.inc x a → g (pl.jn a x u) + g (pl.jn a x v) + g (pl.jn a x w) = 0)
    (hnc : ¬ pl.ConstOn a (ZMod p) g u) : pl.Balp a w g := by
  obtain ⟨ℓ0, h0⟩ := exists_cls (pl := pl) (a := a) hn1 u
  have : ∃ ℓ1, pl.IsCls a u ℓ1 ∧ g ℓ1 ≠ g ℓ0 := by
    by_contra hc
    push_neg at hc
    exact hnc ⟨g ℓ0, hc⟩
  obtain ⟨ℓ1, h1, hne⟩ := this
  have p0 : 0 < pl.cntp a u g (g ℓ0) :=
    Finset.card_pos.2 ⟨ℓ0, Finset.mem_filter.2 ⟨mem_cls.2 h0, rfl⟩⟩
  have p1 : 0 < pl.cntp a u g (g ℓ1) :=
    Finset.card_pos.2 ⟨ℓ1, Finset.mem_filter.2 ⟨mem_cls.2 h1, rfl⟩⟩
  have E0 : ∀ r, pl.cntp a v g r = pl.cntp a w g (-(g ℓ0) - r) := fun r =>
    Nat.eq_of_mul_eq_mul_left p0 (cntp_mul_eq hu hv hw huv huw hrel _ r)
  have E1 : ∀ r, pl.cntp a v g r = pl.cntp a w g (-(g ℓ1) - r) := fun r =>
    Nat.eq_of_mul_eq_mul_left p1 (cntp_mul_eq hu hv hw huv huw hrel _ r)
  obtain ⟨d, hd⟩ : ∃ d, d = g ℓ0 - g ℓ1 := ⟨_, rfl⟩
  have hd0 : d ≠ 0 := by rw [hd]; exact sub_ne_zero.2 (Ne.symm hne)
  have H : ∀ y, pl.cntp a w g y = pl.cntp a w g (y + d) := by
    intro y
    have := (E0 (-(g ℓ0) - y)).symm.trans (E1 (-(g ℓ0) - y))
    have e1 : -(g ℓ0) - (-(g ℓ0) - y) = y := by ring
    have e2 : -(g ℓ1) - (-(g ℓ0) - y) = y + d := by rw [hd]; ring
    rwa [e1, e2] at this
  exact const_of_period hd0 (fun y => (H y).symm)

/-! ## Lemma 3.1 -/

/-- The counts as an integer-valued function. -/
noncomputable def cz (pl : ProjectivePlane P L n) (a : L) (i : P) (f : L → ZMod p) (u : ZMod p) : ℤ :=
  (pl.cntp a i f u : ℤ)

lemma aff_convp {i j : P} (hi : pl.inc i a) (hj : pl.inc j a) (hij : i ≠ j) (f g : L → ZMod p)
    (s : ZMod p) :
    ((((pl.aff a).filter (fun x => f (pl.jn a x i) + g (pl.jn a x j) = s)).card : ℕ) : ℤ) =
      CycP.conv (pl.cz a i f) (pl.cz a j g) s := by
  rw [Finset.card_filter]
  push_cast
  rw [sum_aff_pair hi hj hij (fun ℓ m => if f ℓ + g m = s then (1 : ℤ) else 0)]
  have h1 : ∀ ℓ, ∑ m ∈ pl.cls a j, (if f ℓ + g m = s then (1 : ℤ) else 0) =
      (pl.cntp a j g (s - f ℓ) : ℤ) := by
    intro ℓ
    rw [sum_clsp j g (fun v => if f ℓ + v = s then (1 : ℤ) else 0),
      Finset.sum_eq_single (s - f ℓ)]
    · rw [if_pos (by ring), mul_one]
    · intro b _ hb
      rw [if_neg (fun e => hb (by linear_combination e)), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl (fun ℓ _ => h1 ℓ),
    sum_clsp i f (fun u => (pl.cntp a j g (s - u) : ℤ))]
  rfl

variable {κ : Fin 4 → P}

lemma sum4p {M : Type*} [AddCommMonoid M] : ∀ (i j k l : Fin 4), i ≠ j → i ≠ k → i ≠ l → j ≠ k →
    j ≠ l → k ≠ l → ∀ g : Fin 4 → M, ∑ q, g q = g i + g j + g k + g l := by
  intro i j k l h1 h2 h3 h4 h5 h6 g
  have : (Finset.univ : Finset (Fin 4)) = {i, j, k, l} := by
    revert i j k l; decide
  rw [this, Finset.sum_insert (by simp [h1, h2, h3]), Finset.sum_insert (by simp [h4, h5]),
    Finset.sum_insert (by simp [h6]), Finset.sum_singleton]
  simp only [add_assoc]

lemma pairingp (hκ : Function.Injective κ) (ha : ∀ i, pl.inc (κ i) a) {w : L → ZMod p}
    (hrel : ∀ x, ¬ pl.inc x a → ∑ i, w (pl.jn a x (κ i)) = 0) {i j k l : Fin 4}
    (h1 : i ≠ j) (h2 : i ≠ k) (h3 : i ≠ l) (h4 : j ≠ k) (h5 : j ≠ l) (h6 : k ≠ l) (s : ZMod p) :
    CycP.conv (pl.cz a (κ i) w) (pl.cz a (κ j) w) s =
      CycP.conv (pl.cz a (κ k) w) (pl.cz a (κ l) w) (-s) := by
  rw [← aff_convp (ha i) (ha j) (hκ.ne h1) w w s, ← aff_convp (ha k) (ha l) (hκ.ne h6) w w (-s)]
  congr 2
  apply Finset.filter_congr
  intro x hx
  have := hrel x (mem_aff.1 hx)
  rw [sum4p i j k l h1 h2 h3 h4 h5 h6] at this
  constructor <;> intro e <;> linear_combination this - e

lemma balp_iff {i : P} {f : L → ZMod p} : pl.Balp a i f ↔ ∀ s, pl.cz a i f s = pl.cz a i f 0 := by
  unfold Balp cz
  constructor
  · intro h s; exact_mod_cast h s
  · intro h s; exact_mod_cast h s

lemma cz_sum {i : P} (hi : pl.inc i a) (f : L → ZMod p) : ∑ u, pl.cz a i f u = n := by
  have := cntp_sum hi f
  unfold cz; exact_mod_cast this

/-- **Lemma 3.1** (R): if two components of a relation of a 4-net are not balanced, none is. -/
lemma rule_Rp (hκ : Function.Injective κ) (ha : ∀ i, pl.inc (κ i) a) {w : L → ZMod p}
    (hrel : ∀ x, ¬ pl.inc x a → ∑ i, w (pl.jn a x (κ i)) = 0) {i j : Fin 4} (hij : i ≠ j)
    (hi : ¬ pl.Balp a (κ i) w) (hj : ¬ pl.Balp a (κ j) w) (k : Fin 4) : ¬ pl.Balp a (κ k) w := by
  intro hk
  have hik : i ≠ k := fun e => hi (e ▸ hk)
  have hjk : j ≠ k := fun e => hj (e ▸ hk)
  obtain ⟨l, h1, h2, h3⟩ := fourth i j k hij hik hjk
  have hk' := balp_iff.1 hk
  have c : ∀ s, CycP.conv (pl.cz a (κ k) w) (pl.cz a (κ l) w) s = pl.cz a (κ k) w 0 * n := by
    intro s
    unfold CycP.conv
    rw [← cz_sum (ha l) w, Finset.mul_sum, ← Equiv.sum_comp (Equiv.subLeft s)]
    apply Finset.sum_congr rfl
    intro u _
    simp only [Equiv.subLeft_apply]
    rw [hk' (s - u), sub_sub_cancel]
  rcases CycP.conv_const _ _ (fun s => by
      rw [pairingp hκ ha hrel hij hik h1 hjk h2 h3 s, pairingp hκ ha hrel hij hik h1 hjk h2 h3 0,
        c, c]) with h | h
  · exact hi (balp_iff.2 h)
  · exact hj (balp_iff.2 h)

/-- Homometry of the four components of a word without balanced components. -/
lemma homo_word (hκ : Function.Injective κ) (ha : ∀ i, pl.inc (κ i) a) {w : L → ZMod p}
    (hrel : ∀ x, ¬ pl.inc x a → ∑ i, w (pl.jn a x (κ i)) = 0)
    (nb : ∀ i, ¬ pl.Balp a (κ i) w) (i j : Fin 4) (d : ZMod p) :
    CycP.corr (pl.cz a (κ i) w) d - CycP.corr (pl.cz a (κ i) w) 0 =
      CycP.corr (pl.cz a (κ j) w) d - CycP.corr (pl.cz a (κ j) w) 0 :=
  CycP.homometric (fun i => pl.cz a (κ i) w) (fun i h => nb i (balp_iff.2 h))
    (fun _ _ _ _ h1 h2 h3 h4 h5 h6 s => pairingp hκ ha hrel h1 h2 h3 h4 h5 h6 s) i j d

/-! ## Multiplicities that are constant mod `p` -/

/-- The multiplicities of `f` on the class `i` are constant mod `p`. -/
def CMod (pl : ProjectivePlane P L n) (a : L) (i : P) (f : L → ZMod p) : Prop :=
  ∀ u, (pl.cntp a i f u : ZMod p) = pl.cntp a i f 0

lemma cmod_form {i : P} {f : L → ZMod p} (h : pl.CMod a i f) :
    ∃ (μ : ℕ) (G : ZMod p → ℕ), μ < p ∧ ∀ u, pl.cntp a i f u = μ + p * G u := by
  refine ⟨pl.cntp a i f 0 % p, fun u => pl.cntp a i f u / p, Nat.mod_lt _ (Fact.out : p.Prime).pos,
    fun u => ?_⟩
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (h u)
  rw [← this]
  exact (Nat.mod_add_div _ _).symm

lemma cmod_form' {m : ℕ} (hn : n = p * m) {i : P} (hi : pl.inc i a) {f : L → ZMod p}
    (h : pl.CMod a i f) :
    ∃ (μ : ℕ) (G : ZMod p → ℕ), (∀ u, pl.cntp a i f u = μ + p * G u) ∧ μ + ∑ u, G u = m := by
  obtain ⟨μ, G, -, hG⟩ := cmod_form h
  refine ⟨μ, G, hG, ?_⟩
  have := cntp_sum hi f
  rw [Finset.sum_congr rfl (fun u _ => hG u), Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, ZMod.card, smul_eq_mul, ← Finset.mul_sum, ← mul_add, hn] at this
  exact Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos this

/-- If three components of a word have multiplicities constant mod `p`, so has the fourth. -/
lemma fourth_const {m : ℕ} (hn : n = p * m) (hmp : m < p) (hκ : Function.Injective κ)
    (ha : ∀ i, pl.inc (κ i) a) {w : L → ZMod p}
    (hrel : ∀ x, ¬ pl.inc x a → ∑ i, w (pl.jn a x (κ i)) = 0) {i j k l : Fin 4}
    (h1 : i ≠ j) (h2 : i ≠ k) (h3 : i ≠ l) (h4 : j ≠ k) (h5 : j ≠ l) (h6 : k ≠ l)
    (nk : ¬ pl.Balp a (κ k) w) (ci : pl.CMod a (κ i) w) (cj : pl.CMod a (κ j) w)
    (ck : pl.CMod a (κ k) w) : pl.CMod a (κ l) w := by
  obtain ⟨μ1, G1, e1, s1⟩ := cmod_form' hn (ha i) ci
  obtain ⟨μ2, G2, e2, s2⟩ := cmod_form' hn (ha j) cj
  obtain ⟨μ3, G3, e3, s3⟩ := cmod_form' hn (ha k) ck
  have hp : p.Prime := Fact.out
  have hσ : ∑ u, G3 u ≠ 0 := by
    intro h
    apply nk
    have : ∀ u, G3 u = 0 := fun u => (Finset.sum_eq_zero_iff.1 h) u (Finset.mem_univ u)
    intro u; rw [e3, e3, this, this]
  have hσp : (∑ u, (G3 u : ZMod p)) ≠ 0 := by
    rw [← Nat.cast_sum]
    intro h
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hσ) ((ZMod.natCast_eq_zero_iff _ _).1 h)
    omega
  -- the convolution identity divided by `p`
  have key : ∀ s, (∑ u, (G3 u : ℤ) * pl.cz a (κ l) w (s - u)) =
      μ1 * ∑ u, (G2 u : ℤ) + μ2 * ∑ u, (G1 u : ℤ) + μ1 * μ2 - μ3 * m +
        p * ∑ u, (G1 u : ℤ) * G2 (-s - u) := by
    intro s
    have h := pairingp hκ ha hrel h1 h2 h3 h4 h5 h6 (-s)
    rw [neg_neg] at h
    have t : ∀ (G : ZMod p → ℕ) (r : ZMod p), ∑ u, (G (r - u) : ℤ) = ∑ u, (G u : ℤ) := fun G r =>
      Equiv.sum_comp (Equiv.subLeft r) (fun u => (G u : ℤ))
    have t' : ∑ u, pl.cz a (κ l) w (s - u) = p * m := by
      have := (Equiv.sum_comp (Equiv.subLeft s) (pl.cz a (κ l) w)).trans (cz_sum (ha l) w)
      exact this.trans (by rw [hn]; push_cast; ring)
    have L1 : CycP.conv (pl.cz a (κ i) w) (pl.cz a (κ j) w) (-s) = p * (μ1 * μ2 +
        μ1 * ∑ u, (G2 u : ℤ) + μ2 * ∑ u, (G1 u : ℤ) + p * ∑ u, (G1 u : ℤ) * G2 (-s - u)) := by
      have : ∀ u, pl.cz a (κ i) w u * pl.cz a (κ j) w (-s - u) = μ1 * μ2 +
          p * μ1 * (G2 (-s - u) : ℤ) + p * μ2 * G1 u + p * p * (G1 u * G2 (-s - u)) := by
        intro u; simp only [cz, e1, e2]; push_cast; ring
      unfold CycP.conv
      simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, t, Finset.sum_const,
        Finset.card_univ, ZMod.card, nsmul_eq_mul]
      ring
    have L2 : CycP.conv (pl.cz a (κ k) w) (pl.cz a (κ l) w) s = p * (μ3 * m +
        ∑ u, (G3 u : ℤ) * pl.cz a (κ l) w (s - u)) := by
      have : ∀ u, pl.cz a (κ k) w u * pl.cz a (κ l) w (s - u) = μ3 * pl.cz a (κ l) w (s - u) +
          p * (G3 u * pl.cz a (κ l) w (s - u)) := by
        intro u
        have : pl.cz a (κ k) w u = μ3 + p * G3 u := by unfold cz; rw [e3]; push_cast; ring
        rw [this]; ring
      unfold CycP.conv
      simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, t']
      ring
    rw [L1, L2] at h
    have := mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0) h
    linarith
  refine CycP.const_of_conv_const (fun u => (G3 u : ZMod p)) _ hσp (fun s => ?_)
  have c : ∀ s, CycP.conv (fun u => (G3 u : ZMod p)) (fun u => (pl.cntp a (κ l) w u : ZMod p)) s =
      μ1 * ∑ u, (G2 u : ZMod p) + μ2 * ∑ u, (G1 u : ZMod p) + μ1 * μ2 - μ3 * m := by
    intro s
    have := congrArg (Int.cast : ℤ → ZMod p) (key s)
    unfold CycP.conv
    simp only [cz] at this
    push_cast at this
    rw [CharP.cast_eq_zero (ZMod p) p, zero_mul, add_zero] at this
    exact this
  rw [c, c]

/-! ## The second-moment inequality -/

/-- The representative in `{0, …, p − 1}` of `r (c − b)`. -/
def lamp (r b c : ZMod p) : ℤ := ((r * (c - b)).val : ℤ)

lemma lam_sump (r : ZMod p) (b c : Fin 4 → ZMod p) (h : ∑ i, c i = 0) (v : ℤ)
    (hv : (v : ZMod p) = -(r * ∑ i, b i)) :
    0 ≤ (∑ i, lamp r (b i) (c i) - v) * (∑ i, lamp r (b i) (c i) - v - p) := by
  have hd : (p : ℤ) ∣ ∑ i, lamp r (b i) (c i) - v := by
    have : ((∑ i, lamp r (b i) (c i) - v : ℤ) : ZMod p) = 0 := by
      push_cast
      simp only [lamp, Int.cast_natCast, ZMod.natCast_zmod_val]
      rw [hv, ← Finset.mul_sum, Finset.sum_sub_distrib, h]; ring
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 this
  obtain ⟨k, hk⟩ := hd
  rw [hk]
  have hp : (0 : ℤ) ≤ p := by positivity
  have : (p : ℤ) * k * (p * k - p) = p * p * (k * (k - 1)) := by ring
  rw [this]
  refine mul_nonneg (mul_nonneg hp hp) ?_
  rcases le_or_gt k 0 with h | h
  · nlinarith
  · nlinarith

lemma sum_cls_onep {i j : P} (hi : pl.inc i a) (hj : pl.inc j a) (hij : i ≠ j) (φ : L → ℤ) :
    ∑ x ∈ pl.aff a, φ (pl.jn a x i) = n * ∑ ℓ ∈ pl.cls a i, φ ℓ := by
  rw [sum_aff_pair hi hj hij (fun ℓ _ => φ ℓ)]
  simp only [Finset.sum_const, card_cls hj, Finset.mul_sum, nsmul_eq_mul]

/-- First moment of `λ`. -/
def mo1 (r : ZMod p) (h : ZMod p → ℤ) (b : ZMod p) : ℤ := ∑ c, h c * lamp r b c

/-- Second moment of `λ`. -/
def mo2 (r : ZMod p) (h : ZMod p → ℤ) (b : ZMod p) : ℤ := ∑ c, h c * lamp r b c ^ 2

/-- `∑_P (S − v)(S − v − p)` in terms of the moments. -/
def mov (n p : ℤ) (x0 x1 x2 x3 y0 y1 y2 y3 v : ℤ) : ℤ :=
  n * (y0 + y1 + y2 + y3) + 2 * (x0 * x1 + x0 * x2 + x0 * x3 + x1 * x2 + x1 * x3 + x2 * x3) -
    (2 * v + p) * n * (x0 + x1 + x2 + x3) + v * (v + p) * (n * n)

/-- The second-moment inequality for a word of a 4-net. -/
theorem moment (hκ : Function.Injective κ) (ha : ∀ i, pl.inc (κ i) a) {w : L → ZMod p}
    (hrel : ∀ x, ¬ pl.inc x a → ∑ i, w (pl.jn a x (κ i)) = 0) (r : ZMod p) (b : Fin 4 → ZMod p)
    (v : ℤ) (hv : (v : ZMod p) = -(r * ∑ i, b i)) :
    0 ≤ mov n p (mo1 r (pl.cz a (κ 0) w) (b 0)) (mo1 r (pl.cz a (κ 1) w) (b 1))
      (mo1 r (pl.cz a (κ 2) w) (b 2)) (mo1 r (pl.cz a (κ 3) w) (b 3))
      (mo2 r (pl.cz a (κ 0) w) (b 0)) (mo2 r (pl.cz a (κ 1) w) (b 1))
      (mo2 r (pl.cz a (κ 2) w) (b 2)) (mo2 r (pl.cz a (κ 3) w) (b 3)) v := by
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Fin 4 → L → ℤ, ∀ i ℓ, Λ i ℓ = lamp r (b i) (w ℓ) := ⟨_, fun _ _ => rfl⟩
  have m1 : ∀ i, ∑ ℓ ∈ pl.cls a (κ i), Λ i ℓ = mo1 r (pl.cz a (κ i) w) (b i) := by
    intro i
    simp only [hΛ]
    exact sum_clsp (κ i) w (fun c => lamp r (b i) c)
  have m2 : ∀ i, ∑ ℓ ∈ pl.cls a (κ i), Λ i ℓ ^ 2 = mo2 r (pl.cz a (κ i) w) (b i) := by
    intro i
    simp only [hΛ]
    exact sum_clsp (κ i) w (fun c => lamp r (b i) c ^ 2)
  have ex : ∀ i : Fin 4, ∃ j, i ≠ j := by decide
  have p1 : ∀ i, ∑ x ∈ pl.aff a, Λ i (pl.jn a x (κ i)) = n * mo1 r (pl.cz a (κ i) w) (b i) := by
    intro i
    obtain ⟨j, hj⟩ := ex i
    rw [sum_cls_onep (ha i) (ha j) (hκ.ne hj) (Λ i), m1]
  have p2 : ∀ i, ∑ x ∈ pl.aff a, Λ i (pl.jn a x (κ i)) ^ 2 =
      n * mo2 r (pl.cz a (κ i) w) (b i) := by
    intro i
    obtain ⟨j, hj⟩ := ex i
    rw [sum_cls_onep (ha i) (ha j) (hκ.ne hj) (fun ℓ => Λ i ℓ ^ 2), m2]
  have p3 : ∀ i j, i ≠ j → ∑ x ∈ pl.aff a, Λ i (pl.jn a x (κ i)) * Λ j (pl.jn a x (κ j)) =
      mo1 r (pl.cz a (κ i) w) (b i) * mo1 r (pl.cz a (κ j) w) (b j) := by
    intro i j hij
    rw [sum_aff_pair (ha i) (ha j) (hκ.ne hij) (fun ℓ m => Λ i ℓ * Λ j m),
      ← Finset.sum_mul_sum, m1, m1]
  have hc : ((pl.aff a).card : ℤ) = n * n := by
    rw [card_aff (ha 0) (ha 1) (hκ.ne (by decide))]; push_cast; ring
  have key : 0 ≤ ∑ x ∈ pl.aff a, ((Λ 0 (pl.jn a x (κ 0)) + Λ 1 (pl.jn a x (κ 1)) +
      Λ 2 (pl.jn a x (κ 2)) + Λ 3 (pl.jn a x (κ 3)) - v) * (Λ 0 (pl.jn a x (κ 0)) +
      Λ 1 (pl.jn a x (κ 1)) + Λ 2 (pl.jn a x (κ 2)) + Λ 3 (pl.jn a x (κ 3)) - v - p)) := by
    apply Finset.sum_nonneg
    intro x hx
    have := lam_sump r b (fun i => w (pl.jn a x (κ i))) (hrel x (mem_aff.1 hx)) v hv
    simp only [← hΛ, Fin.sum_univ_four] at this
    exact this
  have exp : ∀ q0 q1 q2 q3 : ℤ, (q0 + q1 + q2 + q3 - v) * (q0 + q1 + q2 + q3 - v - p) =
      q0 ^ 2 + q1 ^ 2 + q2 ^ 2 + q3 ^ 2 + 2 * (q0 * q1) + 2 * (q0 * q2) + 2 * (q0 * q3) +
      2 * (q1 * q2) + 2 * (q1 * q3) + 2 * (q2 * q3) - (2 * v + p) * q0 - (2 * v + p) * q1 -
      (2 * v + p) * q2 - (2 * v + p) * q3 + v * (v + p) := by intros; ring
  simp only [exp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, p1, p2,
    p3 0 1 (by decide), p3 0 2 (by decide), p3 0 3 (by decide), p3 1 2 (by decide),
    p3 1 3 (by decide), p3 2 3 (by decide), Finset.sum_const, nsmul_eq_mul, hc] at key
  unfold mov
  linarith

end ProjectivePlane

end MC
