import Fixed.Raw
import Bit.Main
import Fixed.MWCost

/-! The same uniform polynomial applies to the direct integer gates. -/
noncomputable section
namespace Stitch.Fixed
open Bit

open Feedback.ApproximateEncodedOracle in
theorem raw_on_rat_ticks {U V : Type} [Fintype U] [Fintype V] [Nonempty U] [Nonempty V]
    (A : U → V → ℚ) :
    let run := solve (tableQ A) mwN
    let F := fun i j => (A i j : ℝ)
    (rawContract mwContract).ticks F = inputTicks F + run.ticks + outputTicks run.value := by
  rw [← raw_table A]
  rfl

theorem raw_uniform (K : Contract mw) (p : Procedure) (h : Uniform mw K p) :
    Uniform rawSolver (rawContract K) p := by
  obtain ⟨N,b,hb⟩ := h
  refine ⟨N,b,?_⟩
  intro I J _ _ _ _ l _
  obtain ⟨h₁,h₂⟩ := hb (I := I) (J := J) l
  exact ⟨raw_pair K h₁,h₂⟩

#print axioms raw_on_rat_ticks
#print axioms raw_uniform
end Stitch.Fixed
end
