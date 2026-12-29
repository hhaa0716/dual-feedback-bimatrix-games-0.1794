import Uniform.Lift
import Bit.History

/-! A fixed feedback history is a finite scalar computation at an arbitrary
input coordinate. Its free parameters are the anchor, previous weights and
previous endpoint coordinates. No future round enters the substitution. -/
namespace Stitch.Uniform

variable {L X : Type} [Fintype L] {E : Ctx X} {T : ℕ}

/-- Substitute uniformly represented prefix entries into one scalar history
formula. The set of formal inputs depends only on the horizon and labels. -/
theorem historyFamily {t : ℕ} {f : Bit.Hist.Data L T → ℝ}
    (hf : Bit.Hist.Family t f) (z : X → Bit.Hist.Data L T)
    (ha : Rep E (fun x => (z x).a))
    (hw : ∀ j, j < t → ∀ k, Rep E (fun x => (z x).W.w (j+1) k))
    (hu : ∀ s : Prediction.State T, s.val ≤ t → Rep E (fun x => (z x).u s))
    (hv : ∀ s : Prediction.State T, s.val ≤ t → Rep E (fun x => (z x).v s)) :
    Rep E (fun x => f (z x)) := by
  classical
  obtain ⟨N,d,H⟩ := hf
  let S := {s : Prediction.State T // s.val ≤ t}
  let U := Option ((Fin t × L) ⊕ S ⊕ S)
  let values : U → X → ℝ
    | none => fun x => (z x).a
    | some (.inl p) => fun x => (z x).W.w (p.1.val+1) p.2
    | some (.inr (.inl s)) => fun x => (z x).u s.val
    | some (.inr (.inr s)) => fun x => (z x).v s.val
  have hr : ∀ i, Rep E (values i) := by
    rintro (_ | (p | (s | s)))
    · exact ha
    · exact hw p.1.val p.1.isLt p.2
    · exact hu s.val s.property
    · exact hv s.val s.property
  have hn : N ≤ (slots N values).n := by
    change N ≤ N + 5000 + Fintype.card U
    exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  refine liftSlots hr (H z (d := 0) hn ⟨?_, ?_, ?_, ?_⟩)
  · exact slot (values := values) none
  · intro j hj k
    exact slot (values := values) (some (.inl (⟨j,hj⟩, k)))
  · intro s hs
    exact slot (values := values) (some (.inr (.inl ⟨s,hs⟩)))
  · intro s hs
    exact slot (values := values) (some (.inr (.inr ⟨s,hs⟩)))

/-- For variable input dimensions, carry one array index through every
previous round. Only the weights are independent of that index. -/
theorem history {m : X → ℕ} {vertex : L → Prediction.Label}
    (hv : ∀ l i, Rational.Q (vertex l i))
    (H : ∀ x, Application.Run L (Fin (m x)) T) (t : Fin T)
    (hV : ∀ x, (H x).vertex = vertex)
    (ha : Arr E m (fun x => (H x).anchor.w))
    (hs : ∀ j, j < t →
      (∀ l, Rep E (fun x => ((H x).step j).globalWeights.w l)) ∧
      Arr E m (fun x => ((H x).step j).u.w) ∧ Arr E m (fun x => ((H x).step j).v.w)) :
    ∀ l, Arr E m (fun x => (Application.prediction (H x).data t l).w) := by
  intro l Y D g a i hi
  let z := fun y => Bit.Hist.scalar (H (g y)) (i y)
  have h := ha a i hi
  refine (historyFamily (Bit.Hist.predict_family vertex hv t l) z h ?_ ?_ ?_).congr ?_
  · intro j hj k
    let u : Fin T := ⟨j,hj.trans t.isLt⟩
    refine (((hs u hj).1 k).along a).congr (fun y => ?_)
    exact (congrFun ((H (g y)).weights_step u) k).symm
  · intro s hj
    cases s using Fin.cases with
    | zero => exact h
    | succ j =>
      refine ((hs j hj).2.1 a i hi).congr (fun y => ?_)
      exact (congrFun ((H (g y)).u_step j) (i y)).symm
  · intro s hj
    cases s using Fin.cases with
    | zero => exact h
    | succ j =>
      refine ((hs j hj).2.2 a i hi).congr (fun y => ?_)
      exact (congrFun ((H (g y)).v_step j) (i y)).symm
  · intro y
    rw [← hV (g y)]
    exact Bit.Hist.scalar_eq _ _ _ _

#print axioms history

end Stitch.Uniform
