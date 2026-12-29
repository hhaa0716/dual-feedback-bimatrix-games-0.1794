import Bit.Query
import Fixed.Threshold

/-! The success threshold is exact. The weak dual inequality on failure
allows an integer algorithm with a fixed additive error. -/
noncomputable section
namespace Stitch.Fixed
open Bit

class Reliable (S : Solver) : Prop where
  spec : ∀ {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] (F : I → J → ℝ),
    (∀ i j, -1 ≤ F i j ∧ F i j ≤ 1) →
    let y := S.solve F
    (y.flag = 0 ∧ ∀ i, Game.avg y.col (F i) ≤ Game.r) ∨
    (y.flag = 1 ∧ ∀ j, Weak.r < Game.avg y.row (fun i => F i j))

end Stitch.Fixed
end
