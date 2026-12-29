import Stitch.CoverKnots

/-! Real, unrounded control coefficients in the exact order used in Numeric.Check. -/
namespace Stitch.Polar
noncomputable section
open Static

def perm (k : Fin 12) : ℕ × ℕ × ℕ :=
  ([(0,1,2), (0,2,1), (1,0,2), (1,2,0), (2,0,1), (2,1,0)][k.val/2]?).getD (0,1,2)
def side (k : Fin 12) : ℕ := k.val % 2

def A (B : Cover.Box) (i : Fin 4) (x : ℕ) : ℝ := if x < i.val then B.a₁ else B.a₀
def b (B : Cover.Box) (j : Fin 3) (x : ℕ) : ℝ := if x < j.val then B.b₁ else B.b₀
def first (B : Cover.Box) (i : Fin 4) (k : Fin 12) : ℝ := A B i (perm k).1
def term (B : Cover.Box) (d : Axes.Branch) (i : Fin 4) (j : Fin 3) (k : Fin 12) : Param :=
  let a := first B i k
  let m := Axes.mass d (A B i (perm k).2.1) (b B j (side k))
  let c := m * (Freeze.factor (A B i (perm k).2.2) * Freeze.baseTheta (b B j (1-side k)))
  ⟨m,c,a*m,a*c⟩

def meanA (B : Cover.Box) (i : Fin 4) := (∑ k : Fin 12, first B i k)/12
def meanP (B : Cover.Box) (d : Axes.Branch) (i : Fin 4) (j : Fin 3) :=
  mean12 (term B d i j)
end
end Stitch.Polar

