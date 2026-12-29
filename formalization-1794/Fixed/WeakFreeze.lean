import Stitch.Freeze

/-!
The two comparison columns used for robust feedback can be perturbed
differently. The reference value M remains in [0,1], but it need not
dominate the perturbed column payoff. We charge the slope change on
M - C and the slope change on the target separately.
-/

namespace Stitch.Freeze

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
variable (w : Local I J K)

/-- The freezing bound with a possibly signed original column gap. -/
theorem Local.weak_freeze_event {a c A b δ D ε₀ X Y X' M M' : ℝ} {R C : K → ℝ}
    (hnear : w.Near a c δ) (h₁ : |A-a| ≤ 2*D*δ) (h₂ : |b-c| ≤ 2*D*δ)
    (hD : 0 ≤ D) (hδ : 0 ≤ δ) (hmesh : δ*(D+1) ≤ 1/10^18)
    (hint : ε₀ ≤ 3/10^17) (hA : 0 ≤ A) (hAL : A ≤ 8206/1794) (hc : 0 ≤ c)
    (hR : ∀ i, InUnit (R i)) (hC : ∀ i, InUnit (C i))
    (hM : 0 ≤ M) (hMu : M ≤ 1) (hM' : M' ≤ 1) (hY : InUnit Y)
    (h8a : (1794/10000)*(1+a)-ε₀ ≤ (X-avg w.actual R)+a*(M-avg w.actual C))
    (h8b : (1794/10000)*(1+c)-ε₀ ≤ (X'-X)+c*(M'-Y)) :
    let q := w.frozen A b;
    -(1/10^14) ≤ (X-avg q R)+A*(M-avg q C)-(1794/10000)*(1+A) ∧
    X+b*Y-X' ≤ b*(1-1794/10000)-1794/10000+1/10^14 := by
  constructor
  · have gap := (abs_le.mp (change_slope h₁ ⟨hM, hMu⟩ (avg_unit w.prob_actual hC))).1
    have target := mul_le_mul_of_nonneg_left (abs_le.mp h₁).2 parameters.1.1
    have row := (abs_le.mp (w.payoff_bounds hnear h₁ h₂ hR).2).1
    have col := (w.payoff_bounds hnear h₁ h₂ hC).2
    have scaled := mul_le_mul_of_nonneg_left (abs_le.mp col).1 hA
    have width := mul_le_mul_of_nonneg_right (hAL.trans parameters.2.2.1)
      ((abs_nonneg _).trans col)
    linarith only [h8a, gap, target, row, scaled, width, hδ, hmesh, hint]
  · have budget := (loss_budget hD hδ hmesh parameters.2.2.1 hint).2
    exact (second_loss parameters.1 hY hc hM' h₂ h8b).trans (add_le_add_right budget.le _)

#print axioms Local.weak_freeze_event

end Stitch.Freeze
