import Numeric.Sound

/-! Arithmetic contract shared by leaf checkers. -/
namespace Stitch.Kernel
open IntCert

/-- One common mass vector for the box. Each active control can use
its own sequence of dual witnesses and has to meet the same strict test. -/
def Accepted (B : Cover.Box) : Prop :=
  ∃ g, validMass g = true ∧ ∀ key ∈ controls B, ∃ (p : Param) (l : Nat → Dual) (v : Int),
    blossom B key = some p ∧
    calcControl p (rows B) B.z1 (dMass g)
      ((kernel g).zipIdx.map fun ((j,d),t) => (j,d,l t)) = some v

end Stitch.Kernel
