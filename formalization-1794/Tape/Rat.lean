import Tape.RatOps
import Tape.RatFloor

/-! Exact signed integer and rational arithmetic over binary representations.
The numerator and denominator of the rational output are in lowest terms. -/

namespace Stitch.Tape

theorem B.toQ {X : Type} {E : X → W} {n : X → ℕ} (h : B E n) :
    Q E (fun x => (n x : ℚ)) :=
  h.toZ.toQ

#print axioms B.toQ
end Stitch.Tape
