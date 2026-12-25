import MC.Sat

/-!
# Proposition 3.6 as a closed finite statement

The lines of each of the four classes are numbered `0, …, 11`; the line `k` has the label
`(al k, ps k) ∈ F_3 × F_3`: every label `(s, c)` with `c ≠ 0` occurs once and every label `(s, 0)`
twice. A point is a pair `(x, y)` of a class-0 line and a class-1 line; `F x y` and `G x y` are
its lines of the classes 2 and 3. `Prop36` says that no such `F, G` exist.

`Ax` lists the clause families of the SAT encoding (`P x y f` means `F x y = f`, `Q x y g` means
`G x y = g`).
-/

namespace MC

def al (k : Fin 12) : ZMod 3 := (k.val : ZMod 3)

def ps (k : Fin 12) : ZMod 3 := if k.val < 6 then 0 else if k.val < 9 then 1 else 2

/-- **Proposition 3.6** (order 12, in the only case of the parameters that occurs for `p = 3`). -/
def Prop36 : Prop := ¬ ∃ F G : Fin 12 → Fin 12 → Fin 12,
  (∀ x y, al (F x y) = -al x - al y) ∧
  (∀ x y, al (G x y) = al x - al y - ps x + ps y) ∧
  (∀ x y, ps (F x y) + ps (G x y) = -ps x - ps y) ∧
  (∀ x y y', F x y = F x y' → y = y') ∧ (∀ x x' y, F x y = F x' y → x = x') ∧
  (∀ x y y', G x y = G x y' → y = y') ∧ (∀ x x' y, G x y = G x' y → x = x') ∧
  (∀ x y x' y', F x y = F x' y' → G x y = G x' y' → x = x' ∧ y = y')

namespace Prop36

def pv (x y f : Fin 12) : Nat := (x.val * 12 + y.val) * 12 + f.val
def qv (x y g : Fin 12) : Nat := 1728 + ((x.val * 12 + y.val) * 12 + g.val)

def all12 : List (Fin 12) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]

inductive Ax
  | aloP (x y : Fin 12)
  | aloQ (x y : Fin 12)
  | lab (x y f g : Fin 12)
  | rowP (x y1 y2 f : Fin 12)
  | colP (x1 x2 y f : Fin 12)
  | rowQ (x y1 y2 g : Fin 12)
  | colQ (x1 x2 y g : Fin 12)
  | orth (x y x' y' f g : Fin 12)

def Ax.ok : Ax → Bool
  | .aloP _ _ => true
  | .aloQ _ _ => true
  | .lab x y f g => decide (ps f + ps g ≠ -ps x - ps y)
  | .rowP _ y1 y2 _ => decide (y1 ≠ y2)
  | .colP x1 x2 _ _ => decide (x1 ≠ x2)
  | .rowQ _ y1 y2 _ => decide (y1 ≠ y2)
  | .colQ x1 x2 _ _ => decide (x1 ≠ x2)
  | .orth x y x' y' _ _ => decide (x ≠ x' ∨ y ≠ y')

def Ax.clause : Ax → Sat.Clause
  | .aloP x y => (all12.filter (fun f => decide (al f = -al x - al y))).map (fun f => 2 * pv x y f)
  | .aloQ x y => (all12.filter (fun g => decide (al g = al x - al y - ps x + ps y))).map
      (fun g => 2 * qv x y g)
  | .lab x y f g => [2 * pv x y f + 1, 2 * qv x y g + 1]
  | .rowP x y1 y2 f => [2 * pv x y1 f + 1, 2 * pv x y2 f + 1]
  | .colP x1 x2 y f => [2 * pv x1 y f + 1, 2 * pv x2 y f + 1]
  | .rowQ x y1 y2 g => [2 * qv x y1 g + 1, 2 * qv x y2 g + 1]
  | .colQ x1 x2 y g => [2 * qv x1 y g + 1, 2 * qv x2 y g + 1]
  | .orth x y x' y' f g => [2 * pv x y f + 1, 2 * qv x y g + 1, 2 * pv x' y' f + 1, 2 * qv x' y' g + 1]

end Prop36

end MC
