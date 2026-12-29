import Stitch.Application

/-! A fixed gap in the row LP. The test's coefficients and slopes
continue to use the original game parameter. -/
noncomputable section
namespace Stitch.Weak
open Interpolation

def r : ℝ := Game.r - 1 / 10^24

variable {I J : Type} [Fintype I] [Fintype J] [Nonempty J]

def Dual (A B : I → J → ℝ) (p : Prob I) (π : Game.Dist (I × Bool)) : Prop :=
  ∀ j, r < Game.avg π (fun k => Game.D A B (Application.asDist p) k j)

end Stitch.Weak
end
