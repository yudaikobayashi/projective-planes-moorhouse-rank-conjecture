import MC.Rup
import MC.Z5

/-!
# The support patterns for `p = 5` (Prop. 6.2) as a finite statement

`NB i a` stands for "the component on the class `i` of the word `∑ a_j t_j` is not balanced". It
depends only on `a` off `i`, up to a non-zero scalar, so for each `i` it is a set of points of the
projective plane over `F_5`; these points are numbered `0, …, 30` (`vec i k`, `idx i a`).
`Lam` is a list of 192 lines `Λ = ⟨d, e⟩` of the coefficient space, with the four planes
`{a | n i · a = 0}` that contain `Λ` and `e_i`.
-/

namespace MC.Pat5

abbrev V := Fin 4 → ZMod 5

def v4 (a b c d : ZMod 5) : V := fun j => match j with | 0 => a | 1 => b | 2 => c | 3 => d

lemma v4_eta (a : V) : v4 (a 0) (a 1) (a 2) (a 3) = a := by
  funext j; fin_cases j <;> rfl

def pidx (x y z : ZMod 5) : Nat :=
  if x = 0 then (if y = 0 then 30 else 25 + (z * (y * y * y)).val)
  else 5 * (y * (x * x * x)).val + (z * (x * x * x)).val

def idx (i : Fin 4) (a : V) : Nat := match i with
  | 0 => pidx (a 1) (a 2) (a 3)
  | 1 => pidx (a 0) (a 2) (a 3)
  | 2 => pidx (a 0) (a 1) (a 3)
  | 3 => pidx (a 0) (a 1) (a 2)

def ins (i : Fin 4) (x y z : ZMod 5) : V := match i with
  | 0 => v4 0 x y z
  | 1 => v4 x 0 y z
  | 2 => v4 x y 0 z
  | 3 => v4 x y z 0

def vec (i : Fin 4) (k : Nat) : V :=
  if k < 25 then ins i 1 ((k / 5 : Nat) : ZMod 5) ((k % 5 : Nat) : ZMod 5)
  else if k < 30 then ins i 0 1 ((k % 5 : Nat) : ZMod 5) else ins i 0 0 1

/-- `a` is not zero off `i`. -/
def nz (i : Fin 4) (a : V) : Bool := match i with
  | 0 => decide (a 1 ≠ 0) || decide (a 2 ≠ 0) || decide (a 3 ≠ 0)
  | 1 => decide (a 0 ≠ 0) || decide (a 2 ≠ 0) || decide (a 3 ≠ 0)
  | 2 => decide (a 0 ≠ 0) || decide (a 1 ≠ 0) || decide (a 3 ≠ 0)
  | 3 => decide (a 0 ≠ 0) || decide (a 1 ≠ 0) || decide (a 2 ≠ 0)

def dot (a b : V) : ZMod 5 := a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3

structure Lam where
  d : V
  e : V
  n : Fin 4 → V

/-- The conditions on `Λ = ⟨d, e⟩` and the planes `n i`. -/
def Lam.good (L : Lam) : Bool :=
  (([0, 1, 2, 3] : List (Fin 4)).all fun i => decide (dot (L.n i) L.d = 0) &&
    decide (dot (L.n i) L.e = 0) && ([0, 1, 2, 3] : List (Fin 4)).all fun j =>
      if i = j then decide (L.n i j = 0) else decide (L.n i j ≠ 0)) &&
  ([0, 1, 2, 3] : List (Fin 4)).all fun i => ([0, 1, 2, 3] : List (Fin 4)).all fun j =>
    decide (i = j) || decide (L.d i * L.e j - L.d j * L.e i ≠ 0)

def var (i : Fin 4) (k : Nat) : Nat := 31 * i.val + k

def r31 : List Nat := List.range 31

inductive Ax
  | f1 (i j : Fin 4)
  | f2 (i : Fin 4) (p q : Nat)
  | r (a b c d : ZMod 5) (i j k : Fin 4)
  | blk (L : Lam)

def unit (j : Fin 4) : V := match j with
  | 0 => v4 1 0 0 0
  | 1 => v4 0 1 0 0
  | 2 => v4 0 0 1 0
  | 3 => v4 0 0 0 1

def lin (f h : V) (s : ZMod 5) : V := v4 (f 0 + s * h 0) (f 1 + s * h 1) (f 2 + s * h 2) (f 3 + s * h 3)

def Ax.lits : Ax → List Nat
  | .f1 i j => [2 * var i (idx i (unit j)) + 1]
  | .f2 i p q => [2 * var i (idx i (vec i q)), 2 * var i (idx i (lin (vec i p) (vec i q) 0)),
      2 * var i (idx i (lin (vec i p) (vec i q) 1)), 2 * var i (idx i (lin (vec i p) (vec i q) 2)),
      2 * var i (idx i (lin (vec i p) (vec i q) 3)), 2 * var i (idx i (lin (vec i p) (vec i q) 4))]
  | .r a b c d i j k => [2 * var i (idx i (v4 a b c d)) + 1, 2 * var j (idx j (v4 a b c d)) + 1,
      2 * var k (idx k (v4 a b c d))]
  | .blk L => ([0, 1, 2, 3] : List (Fin 4)).flatMap fun i => r31.map fun k =>
      if dot (L.n i) (vec i k) = 0 then 2 * var i k + 1 else 2 * var i k

def Ax.ok : Ax → Bool
  | .f1 i j => decide (i ≠ j) && nz i (unit j)
  | .f2 i p q => nz i (vec i q) && nz i (lin (vec i p) (vec i q) 0) &&
      nz i (lin (vec i p) (vec i q) 1) && nz i (lin (vec i p) (vec i q) 2) &&
      nz i (lin (vec i p) (vec i q) 3) && nz i (lin (vec i p) (vec i q) 4)
  | .r a b c d i j k => decide (i ≠ j) && nz i (v4 a b c d) && nz j (v4 a b c d) &&
      nz k (v4 a b c d)
  | .blk L => L.good

def Ax.clause (a : Ax) : Nat := Rup.mk a.lits

end MC.Pat5
