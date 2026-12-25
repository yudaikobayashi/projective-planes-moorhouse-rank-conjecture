import MC.Cert36

/-!
# Proposition 3.6, proved from a checked certificate

`prop36 : Prop36`. The SAT encoding is shown to be satisfied by any `F, G` as in `Prop36`
(`Ax.sound`), and the certificate `certAxs`, `certPrf` (in `MC/Cert36.lean`) is checked by the
kernel with the verified checker of `MC/Sat.lean`.
-/

namespace MC.Prop36

open Sat

/-- The assignment given by `F, G`. -/
def tau (F G : Fin 12 → Fin 12 → Fin 12) (v : Nat) : Bool :=
  if v < 1728 then
    decide (F ⟨v / 144 % 12, Nat.mod_lt _ (by norm_num)⟩ ⟨v / 12 % 12, Nat.mod_lt _ (by norm_num)⟩
      = ⟨v % 12, Nat.mod_lt _ (by norm_num)⟩)
  else
    decide (G ⟨(v - 1728) / 144 % 12, Nat.mod_lt _ (by norm_num)⟩
      ⟨(v - 1728) / 12 % 12, Nat.mod_lt _ (by norm_num)⟩
      = ⟨(v - 1728) % 12, Nat.mod_lt _ (by norm_num)⟩)

lemma tau_pv (F G : Fin 12 → Fin 12 → Fin 12) (x y f : Fin 12) :
    tau F G (pv x y f) = decide (F x y = f) := by
  have hx := x.2; have hy := y.2; have hf := f.2
  have h1 : pv x y f < 1728 := by unfold pv; omega
  have e1 : (⟨pv x y f / 144 % 12, Nat.mod_lt _ (by norm_num)⟩ : Fin 12) = x := by
    apply Fin.ext; show pv x y f / 144 % 12 = x.val; unfold pv; omega
  have e2 : (⟨pv x y f / 12 % 12, Nat.mod_lt _ (by norm_num)⟩ : Fin 12) = y := by
    apply Fin.ext; show pv x y f / 12 % 12 = y.val; unfold pv; omega
  have e3 : (⟨pv x y f % 12, Nat.mod_lt _ (by norm_num)⟩ : Fin 12) = f := by
    apply Fin.ext; show pv x y f % 12 = f.val; unfold pv; omega
  unfold tau
  rw [if_pos h1, e1, e2, e3]

lemma tau_qv (F G : Fin 12 → Fin 12 → Fin 12) (x y g : Fin 12) :
    tau F G (qv x y g) = decide (G x y = g) := by
  have hx := x.2; have hy := y.2; have hf := g.2
  have h1 : ¬ qv x y g < 1728 := by unfold qv; omega
  have e1 : (⟨(qv x y g - 1728) / 144 % 12, Nat.mod_lt _ (by norm_num)⟩ : Fin 12) = x := by
    apply Fin.ext; show (qv x y g - 1728) / 144 % 12 = x.val; unfold qv; omega
  have e2 : (⟨(qv x y g - 1728) / 12 % 12, Nat.mod_lt _ (by norm_num)⟩ : Fin 12) = y := by
    apply Fin.ext; show (qv x y g - 1728) / 12 % 12 = y.val; unfold qv; omega
  have e3 : (⟨(qv x y g - 1728) % 12, Nat.mod_lt _ (by norm_num)⟩ : Fin 12) = g := by
    apply Fin.ext; show (qv x y g - 1728) % 12 = g.val; unfold qv; omega
  unfold tau
  rw [if_neg h1, e1, e2, e3]

lemma litVal_pos (τ : Nat → Bool) (v : Nat) : litVal τ (2 * v) = τ v := by
  have h1 : 2 * v % 2 = 0 := by omega
  have h2 : 2 * v / 2 = v := by omega
  simp [litVal, h1, h2]

lemma litVal_neg (τ : Nat → Bool) (v : Nat) : litVal τ (2 * v + 1) = !τ v := by
  have h1 : (2 * v + 1) % 2 ≠ 0 := by omega
  have h2 : (2 * v + 1) / 2 = v := by omega
  simp [litVal, h1, h2]

lemma mem_all12 (f : Fin 12) : f ∈ all12 := by revert f; decide

theorem Ax.sound {F G : Fin 12 → Fin 12 → Fin 12}
    (h1 : ∀ x y, al (F x y) = -al x - al y)
    (h2 : ∀ x y, al (G x y) = al x - al y - ps x + ps y)
    (h3 : ∀ x y, ps (F x y) + ps (G x y) = -ps x - ps y)
    (h4 : ∀ x y y', F x y = F x y' → y = y') (h5 : ∀ x x' y, F x y = F x' y → x = x')
    (h6 : ∀ x y y', G x y = G x y' → y = y') (h7 : ∀ x x' y, G x y = G x' y → x = x')
    (h8 : ∀ x y x' y', F x y = F x' y' → G x y = G x' y' → x = x' ∧ y = y')
    (ax : Ax) (hok : ax.ok = true) : clauseSat (tau F G) ax.clause = true := by
  cases ax with
  | aloP x y =>
    apply List.any_eq_true.2
    refine ⟨2 * pv x y (F x y), ?_, by rw [litVal_pos, tau_pv]; simp⟩
    simp only [Ax.clause, List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact ⟨F x y, ⟨mem_all12 _, h1 x y⟩, rfl⟩
  | aloQ x y =>
    apply List.any_eq_true.2
    refine ⟨2 * qv x y (G x y), ?_, by rw [litVal_pos, tau_qv]; simp⟩
    simp only [Ax.clause, List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact ⟨G x y, ⟨mem_all12 _, h2 x y⟩, rfl⟩
  | lab x y f g =>
    simp only [Ax.ok, decide_eq_true_eq] at hok
    simp only [Ax.clause, clauseSat, List.any_cons, List.any_nil, litVal_neg, tau_pv, tau_qv,
      Bool.or_false, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    by_contra hc
    push_neg at hc
    apply hok
    rw [← hc.1, ← hc.2]; exact h3 x y
  | rowP x y1 y2 f =>
    simp only [Ax.ok, decide_eq_true_eq] at hok
    simp only [Ax.clause, clauseSat, List.any_cons, List.any_nil, litVal_neg, tau_pv, tau_qv,
      Bool.or_false, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    by_contra hc
    push_neg at hc
    exact hok (h4 x y1 y2 (hc.1.trans hc.2.symm))
  | colP x1 x2 y f =>
    simp only [Ax.ok, decide_eq_true_eq] at hok
    simp only [Ax.clause, clauseSat, List.any_cons, List.any_nil, litVal_neg, tau_pv, tau_qv,
      Bool.or_false, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    by_contra hc
    push_neg at hc
    exact hok (h5 x1 x2 y (hc.1.trans hc.2.symm))
  | rowQ x y1 y2 g =>
    simp only [Ax.ok, decide_eq_true_eq] at hok
    simp only [Ax.clause, clauseSat, List.any_cons, List.any_nil, litVal_neg, tau_pv, tau_qv,
      Bool.or_false, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    by_contra hc
    push_neg at hc
    exact hok (h6 x y1 y2 (hc.1.trans hc.2.symm))
  | colQ x1 x2 y g =>
    simp only [Ax.ok, decide_eq_true_eq] at hok
    simp only [Ax.clause, clauseSat, List.any_cons, List.any_nil, litVal_neg, tau_pv, tau_qv,
      Bool.or_false, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    by_contra hc
    push_neg at hc
    exact hok (h7 x1 x2 y (hc.1.trans hc.2.symm))
  | orth x y x' y' f g =>
    simp only [Ax.ok, decide_eq_true_eq] at hok
    simp only [Ax.clause, clauseSat, List.any_cons, List.any_nil, litVal_neg, tau_pv, tau_qv,
      Bool.or_false, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    by_contra hc
    push_neg at hc
    obtain ⟨c1, c2, c3, c4⟩ := hc
    have := h8 x y x' y' (c1.trans c3.symm) (c2.trans c4.symm)
    rcases hok with h | h
    · exact h this.1
    · exact h this.2

set_option maxRecDepth 100000 in
theorem cert_ok : (certAxs.all Ax.ok && checkProof (certAxs.map Ax.clause) certPrf) = true := by
  decide +kernel

end Prop36

/-- **Proposition 3.6.** -/
theorem prop36 : Prop36 := by
  rintro ⟨F, G, h1, h2, h3, h4, h5, h6, h7, h8⟩
  have hc := Prop36.cert_ok
  rw [Bool.and_eq_true] at hc
  refine Sat.check_sound (τ := Prop36.tau F G) Prop36.certPrf _ ?_ hc.2
  intro c hcm
  obtain ⟨ax, hax, rfl⟩ := List.mem_map.1 hcm
  exact Prop36.Ax.sound h1 h2 h3 h4 h5 h6 h7 h8 ax (List.all_eq_true.1 hc.1 ax hax)

end MC
