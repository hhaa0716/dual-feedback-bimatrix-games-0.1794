import Tape.GateLength
import Tape.GateStep

namespace Stitch.Tape.Gate
open Feedback.ApproximateLP

/-- Iterate the integer update, storing only the current vector of scores. -/
theorem trajectory {X : Type} {E : X → W} {m n : X → ℕ}
    [∀ x, NeZero (m x)] [∀ x, NeZero (n x)] {g : ∀ x, Fin (m x) → Fin (n x) → ℤ}
    (hm : U E m) (hn : U E n) (hg : ZM E m n g) {K : ℕ}
    (hb : ∀ x i j, 0 ≤ g x i j ∧ g x i j ≤ K) {t : X → ℕ} (ht : U E t) :
    ZA E m (fun x i => (Feedback.ApproximateLP.state (g x) (t x))[i]) := by
  let s := fun x k => vec (fun i : Fin (m x) => zcode (Feedback.ApproximateLP.state (g x) k)[i])
  have init : ZA E m (fun x i => (Feedback.ApproximateLP.state (g x) 0)[i]) :=
    (Z.const 0).congr (fun _ => by simp [Feedback.ApproximateLP.state])
  apply ZA.of_code
  apply Arr.of_vec
  refine P.iter (s := s) ht (Arr.vec hm (ZA.code init)) (stateBound hm hb ht) ?_
  let r := fun y : Step t => y.1
  let prev := fun y : Step t => Feedback.ApproximateLP.state (g (r y)) y.2.val
  have old : ZA (Tape.state (n := t) E s) (fun y => m (r y)) (fun y i => (prev y)[i]) :=
    ZA.of_code (Arr.of_vec (P.prev E t s))
  have env := P.env E t s
  have hm' := (hm.along r).comp env
  have hn' := (hn.along r).comp env
  have updated := step (g := fun y => g (r y)) (s := prev) hm' hn'
    (ZM.sub (g := g) hg (r := r) env) old
  exact Arr.vec hm' (ZA.code updated)

#print axioms trajectory
end Stitch.Tape.Gate
