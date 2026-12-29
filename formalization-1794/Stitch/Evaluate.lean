import Stitch.Prediction
import Stitch.Endgame

/-!
# Evaluating the frozen row

The common distribution over a window and a past state lets any payoff
test pass through the prediction. This also covers the initial state.
-/

namespace Stitch.Evaluate

open Prediction

variable {L R : Type*} [Fintype L] [Fintype R] {T K : ℕ}

/-- Applying a payoff test before or after prediction gives the same value. -/
theorem frozen_avg (d : Prediction.Data L R T K) (s : Prediction.State T)
    (γ : ℝ) (τ : Fin K → ℝ) (f : R → ℝ) :
    Freeze.avg (frozenRow d.weights d.n d.anchor d.u d.v s γ τ) f =
      frozen d.weights d.n (Freeze.avg d.anchor f) γ
        (signal (fun j => Freeze.avg (d.u j) f) (fun j => Freeze.avg (d.v j) f) τ) s := by
  have he : frozenRow d.weights d.n d.anchor d.u d.v s γ τ =
      Freeze.predRow (joint d.weights d.n (transition d.weights s)) d.anchor
        (fun x => d.u x.2) (fun x => d.v x.2) γ (fun x => τ x.1) := by
    funext r
    unfold frozenRow
    rw [frozen_eq_buffer, buffer_eq_pred]
    rfl
  rw [he, Freeze.test_pred, frozen_eq_buffer, buffer_eq_pred]

/-- The scalar expression in Endgame is the payoff of the concrete row
with the same completed transition matrix, cutoff and window lengths. -/
theorem fixed_avg (d : Prediction.Data L R T K) (B : ℕ)
    (hn : ∀ i : Fin K, d.n i = Windows.len B i.val)
    (s : Prediction.State T) (X : Prediction.Label) (f : R → ℝ) :
    Freeze.avg (Prediction.fixed d s X) f =
      Endgame.g (X 0) (X 1) * Freeze.avg d.anchor f +
        Slot.tail (Selection.full d.weights) B K (Endgame.mixMass (X 0) (X 1))
          (Endgame.mixAt K (X 0) (X 1)) (fun v => Freeze.avg (d.u v) f)
          (fun v => Freeze.avg (d.v v) f) s := by
  unfold Prediction.fixed
  rw [frozen_avg]
  unfold frozen Slot.tail
  rw [← Fin.sum_univ_eq_sum_range _ K]
  simp only [hn, scale, Nat.cast_add_one, Endgame.mixMass, Endgame.mixAt, Endgame.g]
  rfl

#print axioms frozen_avg
#print axioms fixed_avg

end Stitch.Evaluate

