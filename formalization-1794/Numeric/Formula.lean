import Numeric.Core

namespace Stitch.IntCert

/-- Sums over 12 permutations, with unit 12*P. -/
structure Param where
  a : Int
  m : Int
  c : Int
  am : Int
  ac : Int

/-- Time controls in units of K0, as in (B) of static.md. -/
structure Cost where
  w : Int
  S : Int
  U : Int
  J : Int
  F : Int
  deriving Inhabited

def objective (p : Param) (j d : Cost) : V8 :=
  ⟨12*P*j.w - p.m*j.S + p.c*j.U, p.am*(j.J-j.S) - p.ac*(j.F-j.U),
   -(p.c*j.U), p.ac*(j.F-j.U),
   12*P*d.w - p.m*d.S + p.c*d.U, p.am*(d.J-d.S) - p.ac*(d.F-d.U),
   -(p.c*d.U), p.ac*(d.F-d.U)⟩

def anchorCost (z₁ : Int) : Int := min P ((82060-17940)*z₁ - 17940*Q)

def anchorNum (p : Param) (z₁ dp : Int) : Int :=
  (p.a-p.am)*anchorCost z₁*dp*3060

/-- Lean's integer division rounds towards minus infinity for positive divisors. -/
def ceilP (n : Int) : Int := -((-n)/P)

def initial (p : Param) (z₁ dp : Int) : Int :=
  3*(ceilP (anchorNum p z₁ dp) - 17940*(24*P-p.m+p.a)*(K0/100000))

def threshold : Int := -3*(UNIT/1000000)*5

/-- One slope control, all segments. Values here are in units of 3*UNIT. -/
def calcControl (p : Param) (s : Rows) (z₁ dp : Int)
    (terms : List (Cost × Cost × Dual)) : Option Int := do
  guard (terms.length == 33)
  guard (terms.all fun t => validDual t.2.2)
  let v := initial p z₁ dp + (terms.map fun t =>
    bound s t.2.2 (objective p t.1 t.2.1)).sum
  guard (v < threshold)
  return v

end Stitch.IntCert

