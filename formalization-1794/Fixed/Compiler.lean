import Fixed.Compiled
import Bit.Decode

/-! One formula per requested scalar, valid simultaneously for all
encoded inputs of the fixed family. Both its evaluation and its meter
operate on rationals read from the executable decoder. -/
namespace Stitch.Fixed
open Bit

theorem compile {I J : Type} [Fintype I] [Fintype J] {l N : ℕ}
    {f : Family I J l → ℝ} {t : Family I J l → ℕ}
    (h : Runs (machine rawSolver N) (rawContract mwContract) f t) :
    ∃ c : Code, ∀ x : Family I J l,
      (c.eval (decode (encode x.1)).atSlot : ℝ) = f x ∧
      c.ticks (decode (encode x.1)).atSlot = t x ∧
      c.size ≤ quota (16*(N+5000+2*l)+100) (t x) :=
  compile_with h _ (fun x i => decode_machine rawSolver N x i)

#print axioms compile
end Stitch.Fixed
