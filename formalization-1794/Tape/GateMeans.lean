import Tape.GateState
import Tape.Sum

/-! Compute both time averages from arbitrary indexed iterates of the game. -/
namespace Stitch.Tape.Gate
open Feedback.ApproximateLP

variable {X : Type} {E : X → W}

private theorem timeAverage {d t : X → ℕ} (ht : U E t) (p : ∀ x, ℕ → Fin (d x) → ℚ)
    (h : QA (idxEnv E t) (fun y => d y.1) (fun y => p y.1 y.2.val)) :
    QA E d (fun x i => (∑ k ∈ Finset.range (t x), p x k i) / t x) := by
  -- Keep the requested coordinate fixed while summing over the time index.
  let T := fun y : Step d => t y.1
  have hT : U (idxEnv E d) T := (ht.along Sigma.fst).comp (P.base E d)
  let r := fun z : Step T => (⟨z.1.1, z.2⟩ : Step t)
  have hf := P.base (idxEnv E d) T
  have he : P (idxEnv (idxEnv E d) T) (fun z => idxEnv E t (r z)) :=
    (hf.comp ((P.base E d).along Sigma.fst)).fork (U.index _ _)
  have hi := ((U.index E d).along Sigma.fst).comp hf
  have terms : QA (idxEnv E d) T (fun y k => p y.1 k.val y.2) :=
    h.get (r := r) he (fun z => z.1.2) hi
  refine ((QA.sum hT terms).div hT.bin.toQ).congr (fun y => ?_)
  exact congrArg (fun q : ℚ => q / t y.1)
    (Fin.sum_univ_eq_sum_range (fun k => p y.1 k y.2) (t y.1))

private theorem pointMass {d : X → ℕ} {j : ∀ x, Fin (d x)} (hj : U E (fun x => (j x).val)) :
    QA E d (fun x i => if i = j x then 1 else 0) := by
  have hj' := (hj.along (Sigma.fst : Step d → X)).comp (P.base E d)
  have h : D (idxEnv E d) (fun y => y.2 = j y.1) :=
    ((U.index E d).eq hj').congr (fun _ => Fin.ext_iff.symm)
  exact Q.ite h (Q.const 1) (Q.const 0)

theorem means {m n : X → ℕ} [∀ x, NeZero (m x)] [∀ x, NeZero (n x)]
    {g : ∀ x, Fin (m x) → Fin (n x) → ℤ}
    (hm : U E m) (hn : U E n) (hg : ZM E m n g)
    {K : ℕ} (hb : ∀ x i j, 0 ≤ g x i j ∧ g x i j ≤ K)
    {t : X → ℕ} (ht : U E t) :
    QA E m (fun x => meanRow (g x) (t x)) ∧ QA E n (fun x => meanCol (g x) (t x)) := by
  let r := (Sigma.fst : Step t → X)
  have he := P.base E t
  have hm' := (hm.along r).comp he
  have hn' := (hn.along r).comp he
  have hg' : ZM (idxEnv E t) (fun y => m (r y)) (fun y => n (r y)) (fun y => g (r y)) :=
    hg.sub (r := r) he
  let s := fun y : Step t => Feedback.ApproximateLP.state (g y.1) y.2.val
  have hs := trajectory hm' hn' hg' (fun y => hb (r y)) (U.index E t)
  constructor
  · exact timeAverage (d := m) ht (fun x k => row (Feedback.ApproximateLP.state (g x) k))
      (rows (s := s) hm' hs)
  · exact timeAverage (d := n) ht (fun x k j =>
      if j = best (g x) (Feedback.ApproximateLP.state (g x) k) then 1 else 0)
      (pointMass (j := fun y : Step t => best (g y.1) (s y))
        (bestIdx (s := s) hm' hn' hg' hs))

#print axioms means
end Stitch.Tape.Gate
