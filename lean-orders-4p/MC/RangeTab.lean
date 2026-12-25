import MC.Range

/-!
# `FP e` for every non-constant `e` and every prime `p ≥ 17`

* `17 ≤ p ≤ 131`: up to an affine map `e = (0, 1, a, b)`; a Boolean search over `a, b, r`,
  checked by `decide +kernel`.
* `p ≥ 137`: pigeonhole (`(W + 1)⁴ − W⁴ > p²`, `W = ⌊(p − 1)/8⌋`) gives `r ≠ 0` with all circular
  distances of `r e` below `p/4`.
-/

open Finset

namespace MC.RangeTab

open MC.Range

/-! ## The Boolean search -/

def ab (p u : ℕ) : ℕ := cond (Nat.ble (2 * u) p) u (p - u)

/-- The circular distance of `t x` and `t y`. -/
def dd (p t x y : ℕ) : ℕ := ab p ((t * (x + (p - y))) % p)

def sq (n : ℕ) : ℕ := n * n

def q6 (p t x y z w : ℕ) : ℕ :=
  sq (dd p t y x) + sq (dd p t z x) + sq (dd p t w x) + sq (dd p t z y) + sq (dd p t w y) +
    sq (dd p t w z)

def mask : ℕ → ℕ
  | 0 => 1
  | n + 1 => Nat.lor (mask n) (Nat.shiftLeft 1 ((n + 1) * (n + 1)))

/-- `p² − q` is not a square (nor `0`). -/
def nsq (p M q : ℕ) : Bool := !Nat.testBit M (p * p - q)

def srch (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | n + 1, t => f t || srch f n (t + 1)

def ds (p t a b : ℕ) : List ℕ :=
  [0, dd p t 1 0, dd p t a 0, dd p t b 0, dd p t a 1, dd p t b 1, dd p t b a]

/-- All distances are below `p/3`. -/
def tA (p M a b t : ℕ) : Bool :=
  (ds p t a b).all (fun x => Nat.ble (3 * x + 1) p) && nsq p M (q6 p t 0 1 a b)

/-- No three distances add up to `p`. -/
def tB (p M a b t : ℕ) : Bool :=
  (ds p t a b).all (fun x => (ds p t a b).all fun y => (ds p t a b).all fun z =>
    !Nat.beq (x + y + z) p) && nsq p M (q6 p t 0 1 a b)

def df (p a b : ℕ) : List ℕ :=
  let l := [0, 1, a, b]
  l.flatMap fun x => l.map fun y => (x + (p - y)) % p

def fits (p t x y w : ℕ) : Bool :=
  [0, x, y, w].any fun z => [0, x, y, w].all fun u =>
    Nat.ble (2 * ((t * (u + (p - z))) % p) + 1) p

/-- Every `(0, x, y, w)` with the same distances lies in a half circle after scaling by `t`. -/
def tC (p M a b t : ℕ) : Bool :=
  nsq p M (q6 p t 0 1 a b) &&
    (df p a b).all fun x => (df p a b).all fun y => (df p a b).all fun w =>
      !(Nat.beq (q6 p 1 0 x y w) (q6 p 1 0 1 a b)) || !(Nat.beq (q6 p 2 0 x y w) (q6 p 2 0 1 a b)) ||
        fits p t x y w

def pairOK (p M h a b : ℕ) : Bool :=
  srch (tA p M a b) h 1 || (srch (tB p M a b) h 1 || srch (tC p M a b) h 1)

def tabOK (p : ℕ) : Bool :=
  (List.range p).all fun a => (List.range p).all fun b => pairOK p (mask p) (p / 2) a b

/-! ## Soundness -/

lemma srch_spec {f : ℕ → Bool} : ∀ n t, srch f n t = true → ∃ s, f s = true
  | 0, _, h => by simp [srch] at h
  | n + 1, t, h => by
    simp only [srch, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨t, h⟩
    · exact srch_spec n _ h

lemma mask_spec : ∀ n y, y ≤ n → Nat.testBit (mask n) (y * y) = true
  | 0, y, h => by obtain rfl : y = 0 := by omega
                  rfl
  | n + 1, y, h => by
    show Nat.testBit (mask n ||| (1 <<< ((n + 1) * (n + 1)))) (y * y) = true
    rw [Nat.testBit_lor, Bool.or_eq_true]
    rcases Nat.lt_or_ge n y with h' | h'
    · right
      obtain rfl : y = n + 1 := by omega
      simp [Nat.testBit_shiftLeft]
    · left; exact mask_spec n y h'

lemma nsq_spec {p q : ℕ} (h : nsq p (mask p) q = true) (y : ℤ) : ((p : ℤ) ^ 2 - q) ≠ y ^ 2 := by
  intro e
  have h1 : ((p * p - q : ℕ) : ℤ) = y ^ 2 := by
    have : (q : ℤ) ≤ p * p := by nlinarith [sq_nonneg y]
    rw [Nat.cast_sub (by exact_mod_cast this)]; push_cast; linarith
  have h2 : p * p - q = y.natAbs * y.natAbs := by
    zify; rw [h1, abs_mul_abs_self]; ring
  have h3 : y.natAbs ≤ p := by
    by_contra hc
    have : p * p < y.natAbs * y.natAbs := Nat.mul_self_lt_mul_self (by omega)
    omega
  have := mask_spec p _ h3
  rw [← h2] at this
  simp [nsq, this] at h

variable {p : ℕ} [hpf : Fact p.Prime]

lemma val_dd (t x y : ℕ) (hy : y ≤ p) :
    ((t : ZMod p) * ((x : ZMod p) - (y : ZMod p))).val = (t * (x + (p - y))) % p := by
  have : (t : ZMod p) * ((x : ZMod p) - (y : ZMod p)) = ((t * (x + (p - y)) : ℕ) : ZMod p) := by
    push_cast [Nat.cast_sub hy]; rw [ZMod.natCast_self]; ring
  rw [this, ZMod.val_natCast]

lemma dd_eq (t x y : ℕ) (hy : y ≤ p) :
    (dd p t x y : ℤ) = |((t : ZMod p) * ((x : ZMod p) - (y : ZMod p))).valMinAbs| := by
  rw [ZMod.valMinAbs_def_pos, val_dd t x y hy]
  unfold dd ab
  have hlt : (t * (x + (p - y))) % p < p := Nat.mod_lt _ hpf.out.pos
  generalize (t * (x + (p - y))) % p = u at *
  cases h : Nat.ble (2 * u) p
  · have h' : ¬ 2 * u ≤ p := fun h2 => by rw [Nat.ble_eq_true_of_le h2] at h; cases h
    rw [if_neg (by omega)]
    simp only [cond_false]
    rw [abs_of_neg (by omega)]; omega
  · have h' := Nat.le_of_ble_eq_true h
    rw [if_pos (by omega)]
    simp

lemma abs_swap (t x y : ZMod p) : |(t * (x - y)).valMinAbs| = |(t * (y - x)).valMinAbs| := by
  have := ZMod.natAbs_valMinAbs_neg (t * (y - x))
  rw [show -(t * (y - x)) = t * (x - y) by ring] at this
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs, this]

/-- The four residues. -/
def ev (p : ℕ) (x y z w : ℕ) : Fin 4 → ZMod p := ![x, y, z, w]

lemma q6_eq (t x y z w : ℕ) (hx : x ≤ p) (hy : y ≤ p) (hz : z ≤ p) :
    Q2 (t : ZMod p) (ev p x y z w) = 2 * (q6 p t x y z w : ℤ) := by
  unfold Q2 q6 sq
  push_cast
  rw [dd_eq t y x hx, dd_eq t z x hx, dd_eq t w x hx, dd_eq t z y hy, dd_eq t w y hy, dd_eq t w z hz]
  simp only [Fin.sum_univ_four, ev, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    sub_self, mul_zero, ZMod.valMinAbs_zero, abs_mul_abs_self]
  have S : ∀ u v : ZMod p, ((t : ZMod p) * (u - v)).valMinAbs ^ 2 =
      ((t : ZMod p) * (v - u)).valMinAbs * ((t : ZMod p) * (v - u)).valMinAbs := by
    intro u v
    rw [← sq_abs, abs_swap, sq_abs]; ring
  rw [S x y, S x z, S x w, S y z, S y w, S z w]
  ring

lemma ds_spec {t a b : ℕ} (ha : a ≤ p) (j k : Fin 4) :
    ∃ d ∈ ds p t a b, |((t : ZMod p) * (ev p 0 1 a b k - ev p 0 1 a b j)).valMinAbs| = (d : ℤ) := by
  have h1 : 1 ≤ p := hpf.out.one_le
  have e0 : ∀ x : ZMod p, |((t : ZMod p) * (x - x)).valMinAbs| = ((0 : ℕ) : ℤ) := by intro x; simp
  have hc0 : (((0 : ℕ) : ZMod p)) = ((0 : ℕ) : ZMod p) := rfl
  fin_cases j <;> fin_cases k <;>
    simp only [ev, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.mk_zero,
      Fin.mk_one, Fin.reduceFinMk, ds]
  · exact ⟨0, by simp, e0 _⟩
  · exact ⟨_, by simp, (dd_eq t 1 0 (Nat.zero_le _)).symm⟩
  · exact ⟨dd p t a 0, by simp, (dd_eq t a 0 (Nat.zero_le _)).symm⟩
  · exact ⟨dd p t b 0, by simp, (dd_eq t b 0 (Nat.zero_le _)).symm⟩
  · exact ⟨dd p t 1 0, by simp, by rw [abs_swap]; exact (dd_eq t 1 0 (Nat.zero_le _)).symm⟩
  · exact ⟨0, by simp, e0 _⟩
  · exact ⟨dd p t a 1, by simp, (dd_eq t a 1 h1).symm⟩
  · exact ⟨dd p t b 1, by simp, (dd_eq t b 1 h1).symm⟩
  · exact ⟨dd p t a 0, by simp, by rw [abs_swap]; exact (dd_eq t a 0 (Nat.zero_le _)).symm⟩
  · exact ⟨dd p t a 1, by simp, by rw [abs_swap]; exact (dd_eq t a 1 h1).symm⟩
  · exact ⟨0, by simp, e0 _⟩
  · exact ⟨dd p t b a, by simp, (dd_eq t b a ha).symm⟩
  · exact ⟨dd p t b 0, by simp, by rw [abs_swap]; exact (dd_eq t b 0 (Nat.zero_le _)).symm⟩
  · exact ⟨dd p t b 1, by simp, by rw [abs_swap]; exact (dd_eq t b 1 h1).symm⟩
  · exact ⟨dd p t b a, by simp, by rw [abs_swap]; exact (dd_eq t b a ha).symm⟩
  · exact ⟨0, by simp, e0 _⟩

lemma nsq_Q2 {t a b : ℕ} (ha : a ≤ p) (h : nsq p (mask p) (q6 p t 0 1 a b) = true) (y : ℤ) :
    2 * (p : ℤ) ^ 2 - Q2 (t : ZMod p) (ev p 0 1 a b) ≠ 2 * y ^ 2 := by
  rw [q6_eq t 0 1 a b (Nat.zero_le _) hpf.out.one_le ha]
  intro e
  exact nsq_spec h y (by linarith)

lemma FP_tB (hp2 : p ≠ 2) {t a b : ℕ} (ha : a ≤ p) (h : tB p (mask p) a b t = true) :
    FP (ev p 0 1 a b) := by
  simp only [tB, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨t, p, Or.inl rfl, nsq_Q2 ha h.2, fun e' he => lift_of hp2 ?_ he⟩
  intro j1 k1 j2 k2 j3 k3 hs
  obtain ⟨d1, m1, e1⟩ := ds_spec (t := t) (b := b) ha j1 k1
  obtain ⟨d2, m2, e2⟩ := ds_spec (t := t) (b := b) ha j2 k2
  obtain ⟨d3, m3, e3⟩ := ds_spec (t := t) (b := b) ha j3 k3
  rw [e1, e2, e3] at hs
  have := h.1 d1 m1 d2 m2 d3 m3
  rw [show d1 + d2 + d3 = p by exact_mod_cast hs] at this
  simp at this

lemma FP_tA (hp2 : p ≠ 2) {t a b : ℕ} (ha : a ≤ p) (h : tA p (mask p) a b t = true) :
    FP (ev p 0 1 a b) := by
  simp only [tA, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨t, p, Or.inl rfl, nsq_Q2 ha h.2, fun e' he => lift_of hp2 ?_ he⟩
  intro j1 k1 j2 k2 j3 k3 hs
  obtain ⟨d1, m1, e1⟩ := ds_spec (t := t) (b := b) ha j1 k1
  obtain ⟨d2, m2, e2⟩ := ds_spec (t := t) (b := b) ha j2 k2
  obtain ⟨d3, m3, e3⟩ := ds_spec (t := t) (b := b) ha j3 k3
  rw [e1, e2, e3] at hs
  have h1 := Nat.le_of_ble_eq_true (h.1 d1 m1)
  have h2 := Nat.le_of_ble_eq_true (h.1 d2 m2)
  have h3 := Nat.le_of_ble_eq_true (h.1 d3 m3)
  have : d1 + d2 + d3 = p := by exact_mod_cast hs
  omega

lemma df_spec {a b : ℕ} (ha : a ≤ p) (hb : b ≤ p) (j k : Fin 4) :
    (ev p 0 1 a b k - ev p 0 1 a b j).val ∈ df p a b := by
  have h1 : 1 ≤ p := hpf.out.one_le
  have K : ∀ x y : ℕ, y ≤ p → ((x : ZMod p) - (y : ZMod p)).val = (x + (p - y)) % p := by
    intro x y hy
    have := val_dd (p := p) 1 x y hy
    simpa using this
  have hev : ∀ q : Fin 4, ∃ x ∈ [0, 1, a, b], ev p 0 1 a b q = (x : ZMod p) ∧ x ≤ p := by
    intro q
    fin_cases q
    · exact ⟨0, by simp, rfl, Nat.zero_le _⟩
    · exact ⟨1, by simp, rfl, h1⟩
    · exact ⟨a, by simp, rfl, ha⟩
    · exact ⟨b, by simp, rfl, hb⟩
  obtain ⟨x, hx, ex, -⟩ := hev k
  obtain ⟨y, hy, ey, hyp⟩ := hev j
  rw [ex, ey, K x y hyp]
  exact List.mem_flatMap.2 ⟨x, hx, List.mem_map.2 ⟨y, hy, rfl⟩⟩

lemma lift_fits {t x y w : ℕ} (hx : x ≤ p) (hy : y ≤ p) (hw : w ≤ p)
    (h : fits p t x y w = true) : Lift (t : ZMod p) (ev p 0 x y w) := by
  simp only [fits, List.any_eq_true, List.all_eq_true] at h
  obtain ⟨z, hz, h⟩ := h
  have hzp : z ≤ p := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> omega
  have hev : ∀ q : Fin 4, ∃ u ∈ [0, x, y, w], ev p 0 x y w q = (u : ZMod p) := by
    intro q
    fin_cases q
    · exact ⟨0, by simp, rfl⟩
    · exact ⟨x, by simp, rfl⟩
    · exact ⟨y, by simp, rfl⟩
    · exact ⟨w, by simp, rfl⟩
  have small : ∀ q : Fin 4, 2 * ((t : ZMod p) * (ev p 0 x y w q - z)).val < p := by
    intro q
    obtain ⟨u, hu, eu⟩ := hev q
    rw [eu, val_dd t u z hzp]
    exact Nat.le_of_ble_eq_true (h u hu)
  refine ⟨fun c => (((t : ZMod p) * (c - z)).val : ℤ), -(t * z), fun c => ?_, fun j k => ?_⟩
  · rw [Int.cast_natCast, ZMod.natCast_zmod_val]; ring
  · symm
    rw [ZMod.valMinAbs_spec]
    have := small j; have := small k
    refine ⟨?_, ?_, ?_⟩
    · push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
    · dsimp only; omega
    · dsimp only; omega

lemma FP_tC {t a b : ℕ} (ha : a ≤ p) (hb : b ≤ p) (h : tC p (mask p) a b t = true) :
    FP (ev p 0 1 a b) := by
  simp only [tC, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨t, p, Or.inl rfl, nsq_Q2 ha h.1, fun e' he => ?_⟩
  obtain ⟨j1, k1, h1⟩ := cnt_mem he 0 1
  obtain ⟨j2, k2, h2⟩ := cnt_mem he 0 2
  obtain ⟨j3, k3, h3⟩ := cnt_mem he 0 3
  have m1 := df_spec ha hb j1 k1
  have m2 := df_spec ha hb j2 k2
  have m3 := df_spec ha hb j3 k3
  rw [← h1] at m1; rw [← h2] at m2; rw [← h3] at m3
  have T := h.2 _ m1 _ m2 _ m3
  set x := (e' 1 - e' 0).val with hx
  set y := (e' 2 - e' 0).val with hy
  set w := (e' 3 - e' 0).val with hw
  have lx : x ≤ p := (ZMod.val_lt _).le
  have ly : y ≤ p := (ZMod.val_lt _).le
  have lw : w ≤ p := (ZMod.val_lt _).le
  have E : ∀ q, ev p 0 x y w q = e' q - e' 0 := by
    intro q
    fin_cases q
    · simp [ev]
    · show ((x : ℕ) : ZMod p) = _; rw [hx, ZMod.natCast_zmod_val]; rfl
    · show ((y : ℕ) : ZMod p) = _; rw [hy, ZMod.natCast_zmod_val]; rfl
    · show ((w : ℕ) : ZMod p) = _; rw [hw, ZMod.natCast_zmod_val]; rfl
  have Q : ∀ s : ℕ, q6 p s 0 x y w = q6 p s 0 1 a b := by
    intro s
    have h1 := Q2_congr he (s : ZMod p)
    have h2 : Q2 (s : ZMod p) (ev p 0 x y w) = Q2 (s : ZMod p) e' := by
      unfold Q2; simp only [E, sub_sub_sub_cancel_right]
    rw [← h2, q6_eq s 0 x y w (Nat.zero_le _) lx ly,
      q6_eq s 0 1 a b (Nat.zero_le _) hpf.out.one_le ha] at h1
    have := mul_left_cancel₀ two_ne_zero h1
    exact_mod_cast this
  rw [Q 1, Q 2] at T
  simp only [Nat.beq_refl, Bool.not_true, Bool.false_or] at T
  obtain ⟨δ, c, hδ, hl⟩ := lift_fits lx ly lw T
  refine ⟨fun u => δ (u - e' 0), -(t * e' 0) + c, fun u => ?_, fun j k => ?_⟩
  · rw [hδ]; ring
  · have := hl j k
    rw [E, E] at this
    rw [this]; congr 2; ring

/-- `FP` from the table, for every `e` with `e 0 ≠ e 1`. -/
theorem FP_of_tab (hp2 : p ≠ 2) (hT : tabOK p = true) {e : Fin 4 → ZMod p} (h01 : e 0 ≠ e 1) :
    FP e := by
  have h0 : e 1 - e 0 ≠ 0 := sub_ne_zero.2 (Ne.symm h01)
  apply FP_scale (e 1 - e 0)⁻¹ (e 0)
  set a := ((e 1 - e 0)⁻¹ * (e 2 - e 0)).val with ha
  set b := ((e 1 - e 0)⁻¹ * (e 3 - e 0)).val with hb
  have la : a < p := ZMod.val_lt _
  have lb : b < p := ZMod.val_lt _
  have E : (fun j => (e 1 - e 0)⁻¹ * (e j - e 0)) = ev p 0 1 a b := by
    funext q
    fin_cases q
    · simp [ev]
    · show (e 1 - e 0)⁻¹ * (e 1 - e 0) = ((1 : ℕ) : ZMod p)
      rw [inv_mul_cancel₀ h0, Nat.cast_one]
    · show _ = ((a : ℕ) : ZMod p); rw [ha, ZMod.natCast_zmod_val]; rfl
    · show _ = ((b : ℕ) : ZMod p); rw [hb, ZMod.natCast_zmod_val]; rfl
  rw [E]
  simp only [tabOK, List.all_eq_true, List.mem_range] at hT
  have := hT a la b lb
  simp only [pairOK, Bool.or_eq_true] at this
  rcases this with h | h | h
  · obtain ⟨t, h⟩ := srch_spec _ _ h; exact FP_tA hp2 la.le h
  · obtain ⟨t, h⟩ := srch_spec _ _ h; exact FP_tB hp2 la.le h
  · obtain ⟨t, h⟩ := srch_spec _ _ h; exact FP_tC la.le lb.le h

end MC.RangeTab
