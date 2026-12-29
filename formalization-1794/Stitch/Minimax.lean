import Stitch.Game
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Sion

/-! # Finite minimax and the game tests

Apply Sion's theorem on the two standard simplices. The minimizing variable
is the column distribution. At a saddle point, comparison of the payoff with
`r` gives exactly the weak/strict alternatives used in `Game.Minimax`.
-/
noncomputable section
namespace Stitch.Game

open Finset

variable {I J : Type} [Fintype I] [Fintype J]

private theorem weights_mem (p : Dist I) : p.w ∈ stdSimplex ℝ I := ⟨p.nn, p.total⟩

private theorem simplex_nonempty (I : Type) [Fintype I] [Nonempty I] :
    (stdSimplex ℝ I).Nonempty :=
  ⟨_, weights_mem (point (Classical.arbitrary I))⟩

/-- The mixed payoff on the ambient vector spaces, with the column variable first. -/
private def payoff (F : I → J → ℝ) (y : J → ℝ) (p : I → ℝ) : ℝ :=
  ∑ i, p i * ∑ j, y j * F i j

private theorem convex_columns (F : I → J → ℝ) (p : I → ℝ) :
    ConvexOn ℝ (stdSimplex ℝ J) (fun y => payoff F y p) := by
  refine ⟨convex_stdSimplex ℝ J, ?_⟩
  intro y _ z _ a b _ _ _
  apply le_of_eq
  simp only [payoff, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_add,
    sum_add_distrib, mul_sum, mul_assoc]
  congr 1 <;> apply sum_congr rfl <;> intro i _ <;> apply sum_congr rfl <;>
    intro j _ <;> exact mul_left_comm _ _ _

private theorem concave_rows (F : I → J → ℝ) (y : J → ℝ) :
    ConcaveOn ℝ (stdSimplex ℝ I) (payoff F y) := by
  refine ⟨convex_stdSimplex ℝ I, ?_⟩
  intro p _ s _ a b _ _ _
  simp only [payoff, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib,
    mul_sum, mul_assoc, le_refl]

variable [Nonempty I] [Nonempty J]

/-- A saddle point against all mixed deviations for a finite real matrix. -/
theorem finite_saddle (F : I → J → ℝ) :
    ∃ p : Dist I, ∃ y : Dist J, ∀ s : Dist I, ∀ z : Dist J, pay F s y ≤ pay F p z := by
  have hc (p : I → ℝ) : Continuous (fun y => payoff F y p) := by
    unfold payoff
    fun_prop
  have hr (y : J → ℝ) : Continuous (payoff F y) := by
    unfold payoff
    fun_prop
  obtain ⟨y, hy, p, hp, hs⟩ := Sion.exists_isSaddlePointOn (f := payoff F)
    (simplex_nonempty J) (convex_stdSimplex ℝ J) (isCompact_stdSimplex ℝ J)
    (fun p _ => (hc p).continuousOn.lowerSemicontinuousOn)
    (fun p _ => (convex_columns F p).quasiconvexOn)
    (convex_stdSimplex ℝ I) (simplex_nonempty I) (isCompact_stdSimplex ℝ I)
    (fun y _ => (hr y).continuousOn.upperSemicontinuousOn)
    (fun y _ => (concave_rows F y).quasiconcaveOn)
  exact ⟨⟨p, hp.1, hp.2⟩, ⟨y, hy.1, hy.2⟩, fun s z =>
    hs z.w (weights_mem z) s.w (weights_mem s)⟩

/-- The finite minimax alternative used in the game reduction. -/
theorem finite_minimax (I J : Type) [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] :
    Minimax I J := by
  intro F
  obtain ⟨p, y, hs⟩ := finite_saddle F
  rcases le_or_gt (pay F p y) r with h | h
  · refine Or.inl ⟨y, fun i => ?_⟩
    simpa only [pay, avg_point] using (hs (point i) y).trans h
  · refine Or.inr ⟨p, fun j => ?_⟩
    have hj := h.trans_le (hs p (point j))
    rw [← pay_cols, avg_point] at hj
    exact hj

#print axioms finite_saddle
#print axioms finite_minimax

/-! ## §1 without minimax hypotheses -/

/-- A fixed row either passes the weighted test or admits a feedback witness. -/
theorem fixed_test_finite (A B : I → J → ℝ) (p : Dist I) :
    (∃ y : Dist J, K (reg A p y) (reg (flipM B) y p) ≤ r) ∨
    (∃ u a, Feedback A B p u a) :=
  fixed_test (finite_minimax _ _) A B p

theorem fixed_repair_or_feedback_finite {A B : I → J → ℝ}
    (hA : Box A) (hB : Box B) (p : Dist I) :
    (∃ p' y', Nash A B p' y') ∨ (∃ u a, Feedback A B p u a) :=
  fixed_repair_or_feedback (finite_minimax _ _) hA hB p

theorem feedback_of_fails_finite {A B : I → J → ℝ} {p : Dist I} (hf : Fails A B p) :
    ∃ u a, Feedback A B p u a :=
  feedback_of_fails (finite_minimax _ _) hf

theorem safety_test_finite {A B : I → J → ℝ} (hA : Box A) (hB : Box B) :
    (∃ p y, Nash A B p y) ∨ (∃ s, Safe A s) ∨ (∃ t, Safe (flipM B) t) :=
  safety_test (finite_minimax _ _) (finite_minimax _ _) hA hB

theorem transpose_test_finite {A B : I → J → ℝ} (hA : Box A) (hB : Box B)
    {s : Dist I} (hs : Safe A s) (j : J) (hf : Fails (flipM B) (flipM A) (point j)) :
    ∃ d z, ColFeedback A B s j d z :=
  transpose_test (finite_minimax _ _) hA hB hs j hf

theorem initial_of_fails_finite {A B : I → J → ℝ} (hA : Box A) (hB : Box B)
    (hf : ∀ i, Fails A B (point i)) (hg : ∀ j, Fails (flipM B) (flipM A) (point j))
    (hs : ∃ s, Safe A s) : Initial A B :=
  initial_of_fails (finite_minimax _ _) hA hB hf hg hs

/-- The initial test for both player orderings on finite nonempty strategy sets. -/
theorem initial_test_finite {A B : I → J → ℝ} (hA : Box A) (hB : Box B) :
    (∃ p y, Nash A B p y) ∨ Initial A B ∨ Initial (flipM B) (flipM A) :=
  initial_test (finite_minimax _ _) (finite_minimax _ _)
    (finite_minimax _ _) (finite_minimax _ _) hA hB

#print axioms fixed_test_finite
#print axioms fixed_repair_or_feedback_finite
#print axioms feedback_of_fails_finite
#print axioms safety_test_finite
#print axioms transpose_test_finite
#print axioms initial_of_fails_finite
#print axioms initial_test_finite

end Stitch.Game
end
