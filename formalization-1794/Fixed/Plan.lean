import Stitch.GridExecution

/-! Cell choice and causal execution are independent of the strength of
the dual inequality. All LP conditions are imposed on the queried trace. -/
noncomputable section
namespace Stitch.Fixed
open Interpolation Application Charts Prediction

variable {L V W C I J : Type} [Fintype L] [Fintype V] [Fintype W] [Fintype C]
  [Fintype I] [Fintype J] {T : ℕ} {vertex : L → Label} {Δ : ℝ}

variable [Nonempty J] {A B : I → J → ℝ} {G : Atlas L V W C vertex Δ}

structure Plan (G : Atlas L V W C vertex Δ) (A B : I → J → ℝ) where
  oracle : Prob I → Game.Dist (I × Bool)
  select : (L → Prob I) → C × Prob (Fin 3)
  valid : ∀ p, (G.record p oracle (select p).1 (select p).2).Valid vertex Δ

namespace Plan

variable (σ : Plan G A B)

def next (p : L → Prob I) := G.record p σ.oracle (σ.select p).1 (σ.select p).2

def Executes (s : Game.Dist I) (H : Run L I T) : Prop :=
  H.anchor = s ∧ H.vertex = vertex ∧ ∀ t, H.step t = σ.next (prediction H.data t)

omit [Fintype C] [Fintype J] [Nonempty J] in
/-- Each choice is evaluated on the pre-update predictions of the
same histories. This is an existence theorem for real strategies. -/
theorem trajectory (s : Game.Dist I) (T : ℕ) :
    ∃ H : Run L I T, σ.Executes s H := by
  let R (f : Fin T → Round L I) : Run L I T := ⟨s,vertex,f⟩
  let F (f : Fin T → Round L I) (t : Fin T) := σ.next (prediction (R f).data t)
  have hp (f g : Fin T → Round L I) (t : Fin T) (h : ∀ j, j < t → f j = g j) :
      F f t = F g t := congrArg σ.next
    (Run.prediction_prefix (H := R f) (F := R g) rfl rfl h)
  obtain ⟨f,hf⟩ := Grid.causal (σ.next (fun _ => prob s)) F hp
  exact ⟨R f,rfl,rfl,hf⟩



end Plan
end Stitch.Fixed
end
