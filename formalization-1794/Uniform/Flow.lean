import Fixed.Trace
import Uniform.Fan
import Uniform.Gates
import Uniform.Historical
import Uniform.Round

/-!
The trace chosen by `Fixed.trace` is used only through its recurrence.
The horizon and the vertices are fixed. Both action counts vary, and the
pure action index can come from a loop in the printing context.
-/
namespace Stitch.Uniform
open Interpolation Application Charts

variable {X : Type} {E : Ctx X} {m n : X → ℕ}

/-- Generate the coordinate of a variable pure action by comparing indices. -/
theorem point (i : ∀ x, Fin (m x)) (hi : Ix E i) :
    Arr E m (fun x => (Game.point (i x)).w) := by
  intro Y D g s j hj
  have a := Rep.nat (Num.along hi s)
  have b := Rep.nat hj
  apply (a.ite b (b.ite a one zero) zero).congr
  intro y
  simp only [Game.point, Nat.cast_le, Fin.ext_iff]
  split_ifs <;> first | rfl | omega

variable {L V W C : Type} [Fintype L] [Fintype V] [Fintype W] [Fintype C] [Nonempty C]
    {vertex : L → Prediction.Label} {Δ : ℝ}
    [∀ x, NeZero (m x)] [∀ x, NeZero (n x)]
    {A B : ∀ x, Fin (m x) → Fin (n x) → ℝ}

/-- Generate a probe from either level at any fixed time in the trace. -/
theorem probe (G : Atlas L V W C vertex Δ) (T : ℕ) (hg : Rational.QAtlas G)
    (hm : Num E m) (hn : Num E n) (ha : Mat E m n A) (hb : Mat E m n B)
    (i : Fin T × (V ⊕ W)) :
    Arr E m (fun x => (Fixed.probe G T (solver (m x) (n x)) (A x) (B x) (.inr i)).w) := by
  let S := fun x => solver (m x) (n x)
  let H := fun x => Fixed.trace G T (S x) (A x) (B x)
  have spec (x) := Fixed.trace_spec G T (S x) (A x) (B x)
  have anchor : Arr E m (fun x => (H x).anchor.w) := by
    intro Y D g s j hj
    apply ((security hm hn ha).1 s j hj).congr
    intro y
    exact congrArg (fun p : Game.Dist (Fin (m (g y))) => p.w (j y)) (spec (g y)).1.symm
  let p := fun t x => prediction (H x).data t
  have pred (t : Fin T) : ∀ l, Arr E m (fun x => (p t x l).w) := by
    induction t using WellFoundedLT.induction with
    | ind t ih =>
      refine history hg.label H t (fun x => (spec x).2.1) anchor ?_
      intro j hlt
      have h := (round G hg hm hn ha hb (p := p j) (ih j hlt)).1
      have e (x) : (H x).step j = (Fixed.program G (S x) (A x) (B x)).next (p j x) :=
        (spec x).2.2 j
      simp only [e]
      exact h
  rcases i with ⟨t,v|w⟩
  · intro Y D g s j hj
    exact (round G hg hm hn ha hb (p := p t) (pred t)).2.1 v s j hj
  · intro Y D g s j hj
    exact (round G hg hm hn ha hb (p := p t) (pred t)).2.2 w s j hj

#print axioms point
#print axioms probe
end Stitch.Uniform
