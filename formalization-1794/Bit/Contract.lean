import Bit.Base
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
Cost interface for one exact finite matrix-game LP call. The oracle must
work for all rational matrices with arbitrary finite nonempty dimensions.
The time polynomial is fixed before these dimensions and the game. This
module does not assume that arbitrary selectors have efficient algorithms.
-/

noncomputable section
namespace Stitch.Bit

structure Contract (S : Solver) where
  time : Polynomial ℕ
  ticks : ∀ {U V : Type} [Fintype U] [Fintype V] [Nonempty U] [Nonempty V],
    (U → V → ℝ) → ℕ
  bound : ∀ {U V : Type} [Fintype U] [Fintype V] [Nonempty U] [Nonempty V]
    {m n : ℕ} (F : U → V → ℝ), Fintype.card U ≤ m → Fintype.card V ≤ m →
    (∀ i j, Fits n (F i j)) →
    let L := time.eval (m+n+1)
    ticks F ≤ L ∧ Fits L (S.solve F).flag ∧
    (∀ i, Fits L ((S.solve F).row.w i)) ∧ (∀ j, Fits L ((S.solve F).col.w j))

/-- One extra level allows all subformulas to be evaluated separately.
The fan-in of a matrix gate is at most n². A sum of n rational numbers
of width u needs width at most (n+1)(u+2), also on every prefix. -/
def layer (p q : Polynomial ℕ) : Polynomial ℕ :=
  let n : Polynomial ℕ := Polynomial.X
  let s := (n+1)*(q+2)
  let k := 100*(2*s+4)^3
  let l := p.comp (n+q+1)
  6*q+4+s + n*n*q + n*q + (n+1)*k + k + 2*l

/-- A natural-coefficient polynomial for each fixed formula depth. -/
def P (p : Polynomial ℕ) : ℕ → Polynomial ℕ
  | 0 => Polynomial.X + 2
  | d+1 => layer p (P p d)

def layerNat (p : Polynomial ℕ) (n u : ℕ) : ℕ :=
  let s := (n+1)*(u+2)
  let k := 100*(2*s+4)^3
  let l := p.eval (n+u+1)
  6*u+4+s + n*n*u + n*u + (n+1)*k + k + 2*l

theorem P_zero (p : Polynomial ℕ) (n : ℕ) : (P p 0).eval n = n+2 := by
  simp [P]

theorem P_succ (p : Polynomial ℕ) (d n : ℕ) :
    (P p (d+1)).eval n = layerNat p n ((P p d).eval n) := by
  simp [P, layer, layerNat, Polynomial.eval_comp]

end Stitch.Bit
end
