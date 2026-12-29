import Stitch.Application
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.DeriveFintype

/-! # The uniform square grid and its two triangular cells -/
noncomputable section
namespace Stitch.Grid
open Interpolation

abbrev Vertex (n : ℕ) := Fin (n+1) × Fin (n+1)

structure Cell (n : ℕ) where
  x : Fin n
  y : Fin n
  up : Bool
  deriving Fintype

variable {n : ℕ}

def Cell.idx (c : Cell n) : Fin 3 → Vertex n :=
  if c.up then
    ![(c.x.succ, c.y.succ), (c.x.castSucc, c.y.succ), (c.x.succ, c.y.castSucc)]
  else
    ![(c.x.castSucc, c.y.castSucc), (c.x.succ, c.y.castSucc), (c.x.castSucc, c.y.succ)]

def px (v : Vertex n) : ℝ := v.1.val
def py (v : Vertex n) : ℝ := v.2.val

def raw (c : Cell n) (l : Prob (Fin 3)) : ℝ × ℝ :=
  (mean l (fun k => px (c.idx k)), mean l (fun k => py (c.idx k)))

end Stitch.Grid
end
