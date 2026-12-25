import MC.TheoremU28
import MC.DegP
import MC.TabP

/-!
# Theorem U, Lemma X, Theorems A and C for order `4p`

The route of `TheoremU28` for every prime `p ≥ 5`: in the coordinate plane `δ_l = 0`, the family
`h_s` (`s ∈ A_k`) is constant mod `p` by `DegP.fam_const` (Lemma 8.1 / Prop. 8.2 without
valuations, for every `p`). The finite statement about words whose four multiplicities are
constant mod `p` is the hypothesis `TabHyp p` (for `p = 7` it is `Tab7.tab7`). The last step
(ridge at `0`) leaves `|A_k| = 4` with all components `3 + p δ` (shape IV), which is impossible
when `p ≡ 3 (mod 4)` (the ratios would be four distinct 4-th roots of unity).
-/

open Finset Module
open scoped Classical

namespace MC

lemma hn4p (p : ℕ) : 4 * p = p * 4 := Nat.mul_comm 4 p

lemma not_dvd4 {p : ℕ} (hp : 4 < p) : ¬ p ∣ 4 := fun h => by
  have := Nat.le_of_dvd (by norm_num) h; omega

namespace ProjectivePlane

variable {P L : Type*} [Fintype P] [Fintype L] {p : ℕ} [Fact p.Prime]

section g4p

variable {pl : ProjectivePlane P L (4 * p)} {a : L} {κ : Fin 4 → P} {t : Fin 4 → L → ZMod p} {l : Fin 4}
  (N : pl.Net4p a κ t l)

include N

lemma w3_sum_g (i j k : Fin 4) (s u : ZMod p) (x : P) (hx : ¬ pl.inc x a) :
    ∑ q, w3 t i j k s u (pl.jn a x (κ q)) = 0 := by
  simp only [w3, Finset.sum_add_distrib, ← Finset.mul_sum, N.sum _ x hx, mul_zero, add_zero]

variable {i j k : Fin 4}

lemma on_k_g (s u : ZMod p) {ℓ : L} (h : pl.IsCls a (κ k) ℓ) :
    w3 t i j k s u ℓ = t i ℓ + s * t j ℓ := by
  simp only [w3, N.zero k ℓ h, mul_zero, add_zero]

lemma on_j_g (D : Dist i j k l) (s u : ZMod p) {ℓ : L} (h : pl.IsCls a (κ j) ℓ) :
    w3 t i j k s u ℓ = t i ℓ + u * t k ℓ := by
  simp only [w3, N.zero j ℓ h, mul_zero, add_zero]

lemma on_i_g {s : ZMod p} (hs : s ≠ 0) (u : ZMod p) {ℓ : L} (h : pl.IsCls a (κ i) ℓ) :
    w3 t i j k s u ℓ = s * (t j ℓ + u / s * t k ℓ) := by
  simp only [w3, N.zero i ℓ h, zero_add]
  field_simp

lemma zero_notin_g {c x : Fin 4} (y : Fin 4) (h : c ≠ x) (hl : x ≠ l) :
    (0 : ZMod p) ∉ pl.Aset a (κ c) (t x) (t y) := by
  rw [mem_Aset, not_not, balp_congr (fun ℓ _ => by ring : ∀ ℓ, pl.IsCls a (κ c) ℓ →
    t x ℓ + 0 * t y ℓ = t x ℓ)]
  exact N.bal c x h hl

lemma aset_nonempty_g (hp4 : ¬ p ∣ 4) {c x y : Fin 4} (h : c ≠ y) (hl : y ≠ l) : (pl.Aset a (κ c) (t x) (t y)).Nonempty := by
  obtain ⟨s, hs⟩ := rule_F2p (f := t x) (hn4p p) hp4 (N.ha c) (N.bal c y h hl)
  exact ⟨s, mem_Aset.2 hs⟩

lemma nbk_g (s u : ZMod p) :
    ¬ pl.Balp a (κ k) (w3 t i j k s u) ↔ s ∈ pl.Aset a (κ k) (t i) (t j) := by
  rw [mem_Aset]; exact not_congr (balp_congr (fun ℓ h => on_k_g N s u h))

lemma nbj_g (D : Dist i j k l) (s u : ZMod p) :
    ¬ pl.Balp a (κ j) (w3 t i j k s u) ↔ u ∈ pl.Aset a (κ j) (t i) (t k) := by
  rw [mem_Aset]; exact not_congr (balp_congr (fun ℓ h => on_j_g N D s u h))

lemma nbi_g {s : ZMod p} (hs : s ≠ 0) (u : ZMod p) :
    ¬ pl.Balp a (κ i) (w3 t i j k s u) ↔ u / s ∈ pl.Aset a (κ i) (t j) (t k) := by
  rw [mem_Aset]; exact not_congr (balp_smul_iff hs (fun ℓ h => on_i_g N hs u h))

lemma all_nb_g (s u : ZMod p) {c1 c2 : Fin 4} (hc : c1 ≠ c2)
    (h1 : ¬ pl.Balp a (κ c1) (w3 t i j k s u)) (h2 : ¬ pl.Balp a (κ c2) (w3 t i j k s u))
    (q : Fin 4) : ¬ pl.Balp a (κ q) (w3 t i j k s u) :=
  rule_Rp N.inj N.ha (w3_sum_g N i j k s u) hc h1 h2 q

lemma C1_g (D : Dist i j k l) {s u : ZMod p} (hs : s ∈ pl.Aset a (κ k) (t i) (t j))
    (hu : u ∈ pl.Aset a (κ j) (t i) (t k)) : u / s ∈ pl.Aset a (κ i) (t j) (t k) := by
  have s0 : s ≠ 0 := fun h => zero_notin_g N (t := t) j (Ne.symm D.2.1) (by nel) (h ▸ hs)
  exact (nbi_g N s0 u).1 (all_nb_g N s u (Ne.symm D.2.2.2.1) ((nbk_g N s u).2 hs) ((nbj_g N D s u).2 hu) i)

lemma C2_g (D : Dist i j k l) {s r : ZMod p} (hs : s ∈ pl.Aset a (κ k) (t i) (t j))
    (hr : r ∈ pl.Aset a (κ i) (t j) (t k)) : s * r ∈ pl.Aset a (κ j) (t i) (t k) := by
  have s0 : s ≠ 0 := fun h => zero_notin_g N (t := t) j (Ne.symm D.2.1) (by nel) (h ▸ hs)
  have e : s * r / s = r := by field_simp
  exact (nbj_g N D s (s * r)).1 (all_nb_g N s (s * r) (Ne.symm D.2.1) ((nbk_g N s _).2 hs)
    ((nbi_g N s0 _).2 (by rw [e]; exact hr)) j)

lemma C3_g (D : Dist i j k l) {u r : ZMod p} (hu : u ∈ pl.Aset a (κ j) (t i) (t k))
    (hr : r ∈ pl.Aset a (κ i) (t j) (t k)) : u / r ∈ pl.Aset a (κ k) (t i) (t j) := by
  have u0 : u ≠ 0 := fun h => zero_notin_g N (t := t) k (Ne.symm D.1) (by nel) (h ▸ hu)
  have r0 : r ≠ 0 := fun h => zero_notin_g N (t := t) k D.1 (by nel) (h ▸ hr)
  have s0 : u / r ≠ 0 := div_ne_zero u0 r0
  have e : u / (u / r) = r := by field_simp
  exact (nbk_g N _ u).1 (all_nb_g N (u / r) u (Ne.symm D.1) ((nbj_g N D _ u).2 hu)
    ((nbi_g N s0 u).2 (by rw [e]; exact hr)) k)

lemma closed_g (hp4 : ¬ p ∣ 4) (D : Dist i j k l) : ∀ x ∈ pl.Aset a (κ k) (t i) (t j),
    ∀ y ∈ pl.Aset a (κ k) (t i) (t j), ∀ z ∈ pl.Aset a (κ k) (t i) (t j), ∀ w : ZMod p,
      w * x = y * z → w ∈ pl.Aset a (κ k) (t i) (t j) := by
  intro x hx y hy z hz w hw
  obtain ⟨t0, ht0⟩ := aset_nonempty_g N hp4 (t := t) (x := i) (y := k) (c := j) D.2.2.2.1 (by nel)
  have x0 : x ≠ 0 := fun h => zero_notin_g N (t := t) j (Ne.symm D.2.1) (by nel) (h ▸ hx)
  have z0 : z ≠ 0 := fun h => zero_notin_g N (t := t) j (Ne.symm D.2.1) (by nel) (h ▸ hz)
  have t00 : t0 ≠ 0 := fun h => zero_notin_g N (t := t) k (Ne.symm D.1) (by nel) (h ▸ ht0)
  have h1 := C1_g N D hx ht0
  have h2 := C2_g N D hy h1
  have h3 := C1_g N D hz ht0
  have h4 := C3_g N D h2 h3
  have e1 : w = y * z / x := by rw [eq_div_iff x0]; exact hw
  have e2 : y * (t0 / x) / (t0 / z) = y * z / x := by field_simp
  rw [e1, ← e2]; exact h4


lemma cz_k_g (s u : ZMod p) :
    pl.cz a (κ k) (w3 t i j k s u) = pl.cz a (κ k) (fun ℓ => t i ℓ + s * t j ℓ) := by
  funext z; unfold cz; rw [cntp_congr (fun ℓ h => on_k_g N s u h)]

lemma cz_j_g (D : Dist i j k l) (s u : ZMod p) :
    pl.cz a (κ j) (w3 t i j k s u) = pl.cz a (κ j) (fun ℓ => t i ℓ + u * t k ℓ) := by
  funext z; unfold cz; rw [cntp_congr (fun ℓ h => on_j_g N D s u h)]

lemma nb_all_g (D : Dist i j k l) {s u : ZMod p} (hs : s ∈ pl.Aset a (κ k) (t i) (t j))
    (hu : u ∈ pl.Aset a (κ j) (t i) (t k)) (q : Fin 4) : ¬ pl.Balp a (κ q) (w3 t i j k s u) :=
  all_nb_g N s u D.2.2.2.1.symm ((nbk_g N s u).2 hs) ((nbj_g N D s u).2 hu) q

lemma homo3_g (D : Dist i j k l) {s u : ZMod p} (hs : s ∈ pl.Aset a (κ k) (t i) (t j))
    (hu : u ∈ pl.Aset a (κ j) (t i) (t k)) (q1 q2 : Fin 4) (d : ZMod p) :
    CycP.corr (pl.cz a (κ q1) (w3 t i j k s u)) d - CycP.corr (pl.cz a (κ q1) (w3 t i j k s u)) 0 =
      CycP.corr (pl.cz a (κ q2) (w3 t i j k s u)) d -
        CycP.corr (pl.cz a (κ q2) (w3 t i j k s u)) 0 :=
  homo_word N.inj N.ha (w3_sum_g N i j k s u) (nb_all_g N D hs hu) q1 q2 d


lemma stepa_g (hp4 : ¬ p ∣ 4) (D : Dist i j k l) {r s : ZMod p}
    (hr : r ∈ pl.Aset a (κ k) (t i) (t j)) (hs : s ∈ pl.Aset a (κ k) (t i) (t j)) (d : ZMod p) :
    CycP.corr (pl.cz a (κ k) (fun ℓ => t i ℓ + r * t j ℓ)) d -
        CycP.corr (pl.cz a (κ k) (fun ℓ => t i ℓ + r * t j ℓ)) 0 =
      CycP.corr (pl.cz a (κ k) (fun ℓ => t i ℓ + s * t j ℓ)) d -
        CycP.corr (pl.cz a (κ k) (fun ℓ => t i ℓ + s * t j ℓ)) 0 := by
  obtain ⟨t0, ht0⟩ := aset_nonempty_g N hp4 (t := t) (x := i) (y := k) (c := j) D.2.2.2.1 (by nel)
  have e1 := homo3_g N D hr ht0 k j d
  have e2 := homo3_g N D hs ht0 k j d
  rw [cz_k_g N, cz_j_g N D] at e1 e2
  linarith

lemma stepb_g (hp4 : ¬ p ∣ 4) (D : Dist i j k l) {s r : ZMod p}
    (hs : s ∈ pl.Aset a (κ k) (t i) (t j)) (hr : r ∈ pl.Aset a (κ k) (t i) (t j)) (d : ZMod p) :
    CycP.corr (pl.cz a (κ k) (fun ℓ => t i ℓ + s * t j ℓ)) (s / r * d) =
      CycP.corr (pl.cz a (κ k) (fun ℓ => t i ℓ + s * t j ℓ)) d := by
  obtain ⟨t0, ht0⟩ := aset_nonempty_g N hp4 (t := t) (x := i) (y := k) (c := j) D.2.2.2.1 (by nel)
  have nz : ∀ r ∈ pl.Aset a (κ k) (t i) (t j), r ≠ 0 :=
    fun r hr h => zero_notin_g N (t := t) j (Ne.symm D.2.1) (by nel) (h ▸ hr)
  have s0 := nz s hs
  have r0 := nz r hr
  have hu' : r * (t0 / s) ∈ pl.Aset a (κ j) (t i) (t k) := C2_g N D hr (C1_g N D hs ht0)
  have lam0 : r / s ≠ 0 := div_ne_zero r0 s0
  have sc : pl.cz a (κ i) (w3 t i j k r (r * (t0 / s))) =
      fun z => pl.cz a (κ i) (w3 t i j k s t0) ((r / s)⁻¹ * z) := by
    funext z
    unfold cz
    rw [cntp_smul (f := w3 t i j k s t0) lam0 (fun ℓ h => by
      simp only [w3, N.zero i ℓ h]; field_simp; ring)]
  have e1 := homo3_g N D hr hu' i k d
  have e2 := homo3_g N D hs ht0 i k (s / r * d)
  rw [sc, corr_scale _ (inv_ne_zero lam0), corr_scale _ (inv_ne_zero lam0), mul_zero,
    inv_div, cz_k_g N] at e1
  rw [cz_k_g N] at e2
  have := stepa_g N hp4 D hr hs d
  linarith

/-- The family `h_s`, `s ∈ A_k`, is constant mod `p` (`DegP.fam_const`). -/
lemma fam_g (hp4 : ¬ p ∣ 4) (D : Dist i j k l) {s : ZMod p}
    (hs : s ∈ pl.Aset a (κ k) (t i) (t j)) : pl.CMod a (κ k) (fun ℓ => t i ℓ + s * t j ℓ) := by
  have h0 : (0 : ZMod p) ∉ pl.Aset a (κ k) (t i) (t j) := zero_notin_g N j (Ne.symm D.2.1) (by nel)
  have hR : DegP.Rid (pl.Aset a (κ k) (t i) (t j))
      (fun r u => ((pl.cz a (κ k) (fun ℓ => t i ℓ + r * t j ℓ) u : ℤ) : ZMod p))
      (((pl.Aset a (κ k) (t i) (t j)).card : ZMod p) * 4 - 4) := by
    intro x y
    have := ridge_mod (hn4p p) (N.ha k) (N.bal k j D.2.2.2.1.symm (by nel)) (f := t i) x y
    simp only [cz, Int.cast_natCast]
    push_cast at this
    linear_combination this
  have key := DegP.fam_const h0 (closed_g N hp4 D) _ hR
    (fun r hr r' hr' d => stepa_g N hp4 D hr hr' d) (fun r hr r' hr' d => stepb_g N hp4 D hr hr' d)
  intro u
  have := key s hs u
  simpa only [cz, Int.cast_natCast] using this

lemma tab_word_g (hp5 : 4 < p) (hT : TabHyp p) (D : Dist i j k l) {s u : ZMod p}
    (hs : s ∈ pl.Aset a (κ k) (t i) (t j)) (hu : u ∈ pl.Aset a (κ j) (t i) (t k)) :
    (∀ q, ∃ z, pl.cntp a (κ q) (w3 t i j k s u) z = 4 * p) ∨
      (∀ q z, (pl.cntp a (κ q) (w3 t i j k s u) z : ZMod p) = 3) := by
  have hp4 := not_dvd4 hp5
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := D
  have Dj : Dist i k j l := ⟨d2, d1, d3, d4.symm, d6, d5⟩
  have Di : Dist j k i l := ⟨d4, d1.symm, d5, d2.symm, d6, d3⟩
  have D' : Dist i j k l := ⟨d1, d2, d3, d4, d5, d6⟩
  have s0 : s ≠ 0 := fun h => zero_notin_g N (t := t) j d2.symm (by nel) (h ▸ hs)
  have ck : pl.CMod a (κ k) (w3 t i j k s u) := cmod_congr (fun ℓ h => on_k_g N s u h) (fam_g N hp4 D' hs)
  have cj : pl.CMod a (κ j) (w3 t i j k s u) :=
    cmod_congr (fun ℓ h => on_j_g N D' s u h) (fam_g N hp4 Dj hu)
  have ci : pl.CMod a (κ i) (w3 t i j k s u) :=
    cmod_smul s0 (fun ℓ h => on_i_g N s0 u h) (fam_g N hp4 Di (C1_g N D' hs hu))
  have cl : pl.CMod a (κ l) (w3 t i j k s u) :=
    fourth_const (hn4p p) hp5 N.inj N.ha (w3_sum_g N i j k s u) d1 d2 d3 d4 d5 d6
      ((nbk_g N s u).2 hs) ci cj ck
  have cq : ∀ q, pl.CMod a (κ q) (w3 t i j k s u) := by
    intro q
    rcases fin4_cases i j k l q d1 d2 d3 d4 d5 d6 with rfl | rfl | rfl | rfl <;> assumption
  have hf : ∀ q, ∃ (μ : ℕ) (G : ZMod p → ℕ), (∀ z, pl.cz a (κ q) (w3 t i j k s u) z = μ + p * G z) ∧
      μ + ∑ z, G z = 4 := by
    intro q
    obtain ⟨μ, G, hG, hs⟩ := cmod_form' (hn4p p) (N.ha q) (cq q)
    exact ⟨μ, G, fun z => by simp only [cz, hG]; push_cast; ring, hs⟩
  rcases hT (fun q => pl.cz a (κ q) (w3 t i j k s u)) hf
      (fun q h => nb_all_g N D' hs hu q (balp_iff.2 h))
      (fun _ _ _ _ h1 h2 h3 h4 h5 h6 z => pairingp N.inj N.ha (w3_sum_g N i j k s u) h1 h2 h3 h4 h5 h6 z)
      (fun r b v hv => moment N.inj N.ha (w3_sum_g N i j k s u) r b v hv) with h | h
  · left
    intro q
    obtain ⟨z, hz⟩ := h q
    exact ⟨z, by unfold cz at hz; exact_mod_cast hz⟩
  · right
    intro q z
    have := h q z
    unfold cz at this
    simpa only [Int.cast_natCast] using this

omit N in
lemma cnt_other {c : P} (hc : pl.inc c a) {w : L → ZMod p} {z : ZMod p}
    (h : pl.cntp a c w z = 4 * p) {y : ZMod p} (hy : y ≠ z) : pl.cntp a c w y = 0 := by
  have s := cntp_sum hc w
  have := Finset.sum_le_sum_of_subset (f := fun u => pl.cntp a c w u) (Finset.subset_univ {y, z})
  rw [Finset.sum_pair hy, s, h] at this
  omega

omit N in
lemma card_lt_p {A : Finset (ZMod p)} (h0 : (0 : ZMod p) ∉ A) : A.card < p := by
  have : A ⊆ univ.erase 0 := fun x hx => Finset.mem_erase.2 ⟨fun e => h0 (e ▸ hx), mem_univ _⟩
  have := Finset.card_le_card this
  rw [Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, ZMod.card] at this
  have := (Fact.out : p.Prime).one_lt
  omega

omit N in
/-- For `p ≡ 3 (mod 4)` no closed set of four nonzero residues exists (their ratios would be
four distinct 4-th roots of unity). -/
lemma no_four (h3 : p % 4 = 3) {A : Finset (ZMod p)} (h0 : (0 : ZMod p) ∉ A) (hc : DegP.Closed A)
    (h4 : A.card = 4) : False := by
  obtain ⟨s, hs⟩ : A.Nonempty := Finset.card_pos.1 (by omega)
  have nz : ∀ y ∈ A, y ≠ 0 := fun y hy e => h0 (e ▸ hy)
  have sq : ∀ r ∈ A, r / s = 1 ∨ r / s = -1 := by
    intro r hr
    have e4 := DegP.ratio_pow_card h0 hc hr hs
    rw [h4] at e4
    have x0 : r / s ≠ 0 := div_ne_zero (nz r hr) (nz s hs)
    have ep := ZMod.pow_card_sub_one_eq_one x0
    have : p - 1 = 4 * (p / 4) + 2 := by omega
    rw [this, pow_add, pow_mul, e4, one_pow, one_mul] at ep
    have : (r / s - 1) * (r / s + 1) = 0 := by linear_combination ep
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl (sub_eq_zero.1 h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  have sub : A.image (fun r => r / s) ⊆ {1, -1} := by
    intro y hy
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hy
    rcases sq r hr with h | h <;> simp [h]
  have inj : (A.image (fun r => r / s)).card = A.card := by
    apply Finset.card_image_of_injOn
    intro r _ r' _ e
    exact (div_left_inj' (nz s hs)).1 e
  have := (Finset.card_le_card sub).trans (Finset.card_le_two (a := (1 : ZMod p)) (b := -1))
  omega

lemma const_word_g (hp5 : 4 < p) (hT : TabHyp p) (h3 : p % 4 = 3) (D : Dist i j k l) :
    ∃ s u : ZMod p, s ≠ 0 ∧ u ≠ 0 ∧ pl.AllConstp a κ (w3 t i j k s u) := by
  have hp4 := not_dvd4 hp5
  obtain ⟨s, hs⟩ := aset_nonempty_g N hp4 (t := t) (x := i) (y := j) (c := k) D.2.2.2.1.symm (by nel)
  obtain ⟨u, hu⟩ := aset_nonempty_g N hp4 (t := t) (x := i) (y := k) (c := j) D.2.2.2.1 (by nel)
  refine ⟨s, u, fun h => zero_notin_g N (t := t) j D.2.1.symm (by nel) (h ▸ hs),
    fun h => zero_notin_g N (t := t) k D.1.symm (by nel) (h ▸ hu), ?_⟩
  have three : (3 : ZMod p) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 3 p).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) this
    omega
  by_cases Q : ∀ z, (pl.cntp a (κ j) (fun ℓ => t i ℓ + u * t k ℓ) z : ZMod p) = 3
  · exfalso
    have val : ∀ r ∈ pl.Aset a (κ k) (t i) (t j),
        (pl.cntp a (κ k) (fun ℓ => t i ℓ + r * t j ℓ) 0 : ZMod p) = 3 := by
      intro r hr
      rcases tab_word_g N hp5 hT D hr hu with h | h
      · exfalso
        obtain ⟨z, hz⟩ := h j
        rw [cntp_congr (fun ℓ h => on_j_g N D r u h)] at hz
        have := cnt_other (N.ha j) hz (y := z + 1) (by simp)
        have q := Q (z + 1)
        rw [this, Nat.cast_zero] at q
        exact three q.symm
      · rw [← cntp_congr (fun ℓ h => on_k_g N r u h)]; exact h k 0
    have R0 := ridge_mod (hn4p p) (N.ha k) (N.bal k j D.2.2.2.1.symm (by nel)) (f := t i) 0 0
    simp only [mul_zero, add_zero] at R0
    rw [Finset.sum_congr rfl val, Finset.sum_const, nsmul_eq_mul] at R0
    have c4 : ((pl.Aset a (κ k) (t i) (t j)).card : ZMod p) = ((4 : ℕ) : ZMod p) := by
      push_cast at R0 ⊢; linear_combination -R0
    have h0 : (0 : ZMod p) ∉ pl.Aset a (κ k) (t i) (t j) := zero_notin_g N j (Ne.symm D.2.1) (by nel)
    have hlt := card_lt_p h0
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hp5] at c4
    exact no_four h3 h0 (closed_g N hp4 D) c4
  · rcases tab_word_g N hp5 hT D hs hu with h | h
    · intro q
      obtain ⟨z, hz⟩ := h q
      exact const_of_cardp (N.ha q) hz
    · exfalso
      apply Q
      intro z
      have := h j z
      rwa [cntp_congr (fun ℓ h => on_j_g N D s u h)] at this

end g4p

variable {pl : ProjectivePlane P L (4 * p)} {a : L}

theorem coherent_4p {κ : Fin 4 → P} {t : Fin 4 → L → ZMod p}
    (N : ∀ l, pl.Net4p a κ t l) (hp5 : 4 < p) (hT : TabHyp p) (h3 : p % 4 = 3) :
    pl.CoherentType a (ZMod p) t := by
  have D1 : Dist 0 1 2 3 := by unfold Dist; decide
  have D2 : Dist 1 2 3 0 := by unfold Dist; decide
  obtain ⟨s, u, -, -, h1⟩ := const_word_g (N 3) hp5 hT h3 D1
  obtain ⟨s', u', -, -, h2⟩ := const_word_g (N 0) hp5 hT h3 D2
  have e1 : wdp t ![1, s, u, 0] = w3 t 0 1 2 s u := by
    funext ℓ; simp [wdp, w3, Fin.sum_univ_four]
  have e2 : wdp t ![0, 1, s', u'] = w3 t 1 2 3 s' u' := by
    funext ℓ; simp [wdp, w3, Fin.sum_univ_four]
  exact coh_of_twop (N 0) (d := ![1, s, u, 0]) (e := ![0, 1, s', u']) (by simp) (e1 ▸ h1) (e2 ▸ h2)

/-- **Theorem U for order `4p`**, `p ≡ 3 (mod 4)`, assuming the word table `TabHyp p`. -/
theorem theoremU_4p (hp5 : 4 < p) (hT : TabHyp p) (h3 : p % 4 = 3) :
    pl.TheoremUHyp a (ZMod p) := fun _ hκ ha _ ht =>
  coherent_4p (net4p_all (by omega) hκ ha ht) hp5 hT h3

theorem lemmaX_4p (hp5 : 4 < p) (hT : TabHyp p) (h3 : p % 4 = 3) :
    pl.LemmaXHyp a (ZMod p) := fun _ hκ ha _ _ ht =>
  coherent_4p (net4p_all (by omega) hκ ha ht) hp5 hT h3

/-- **Theorem A for order `4p`** (`p ≡ 3 mod 4`, `p > 4`), assuming the word table `TabHyp p`. -/
theorem theoremA_4p3 (hp5 : 4 < p) (hT : TabHyp p) (h3 : p % 4 = 3) (hM : pl.HypM a (ZMod p)) :
    False :=
  theoremA (p := p) (m := 4) (hn4p p) (by norm_num) (not_dvd4 hp5) hM (lemmaX_4p hp5 hT h3)

/-- **Theorem C for order `4p`** (`p ≡ 3 mod 4`, `p > 4`), assuming the word table `TabHyp p`. -/
theorem theoremC_4p3 (hp5 : 4 < p) (hT : TabHyp p) (h3 : p % 4 = 3) (hM : pl.HypMn1 a (ZMod p)) :
    False :=
  theoremC (p := p) (m := 4) (hn4p p) (by norm_num) (not_dvd4 hp5) hM (theoremU_4p hp5 hT h3)

end ProjectivePlane

end MC
