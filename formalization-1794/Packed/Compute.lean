import Packed.Base

/-! Parallel support-function arithmetic, one block of 33 coefficients at a time.
All inputs remain ordinary Lean naturals, with signed intermediate values. -/
namespace Stitch.Packed
open IntCert

structure Words where
  l0 : Nat
  l1 : Nat
  l2 : Nat
  l3 : Nat
  l4 : Nat
  l5 : Nat
  deriving Inhabited

def Words.valid (m : Words) : Bool :=
  ok m.l0 && ok m.l1 && ok m.l2 && ok m.l3 && ok m.l4 && ok m.l5

def Words.raw (m : Words) : Dual :=
  ⟨m.l0, m.l1, m.l2, m.l3, m.l4, m.l5⟩

def Words.atLane (m : Words) (i : Fin 11) (k : Fin 3) : Dual :=
  ⟨read m.l0 i k, read m.l1 i k, read m.l2 i k,
   read m.l3 i k, read m.l4 i k, read m.l5 i k⟩

def posSum (u : V8) :=
  pos u.xj + pos u.yj + pos u.xj' + pos u.yj' +
  pos u.xd + pos u.yd + pos u.xd' + pos u.yd'

def packedBound (s : Rows) (l : Dual) (c : V8) : Int :=
  rhs s l + posSum (residual s l c)

def line (p : Param) (s : Rows) (j d : Cost) (l : Words) : Int :=
  total (packedBound s l.raw (objective p j d))

def weft (j r : Cost) : Cost :=
  ⟨j.w + B*r.w, j.S + B*r.S, j.U + B*r.U, j.J + B*r.J, j.F + B*r.F⟩

def weave (cs : List Cost) : Cost :=
  cs.foldr weft ⟨0,0,0,0,0⟩

end Stitch.Packed
