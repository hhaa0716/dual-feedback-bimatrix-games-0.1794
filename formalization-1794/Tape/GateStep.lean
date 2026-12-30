import Tape.GateData
import Tape.Sum
import Feedback.ApproximateLP

/-! A single round of the additive game solver, including the least-index
tie rule of the minimizing column and the rounded level of its payment. -/
namespace Stitch.Tape.Gate
open Feedback.ApproximateLP

variable {X : Type} {E : X → W} {m n : X → ℕ}
  {s : ∀ x, State (m x)} {g : ∀ x, Fin (m x) → Fin (n x) → ℤ}

theorem rows (hm : U E m) (hs : ZA E m (fun x i => (s x)[i])) :
    QA E m (fun x => row (s x)) := by
  have pos : ZA E m (fun x i => max (s x)[i] 0) := by
    refine Z.congr (Z.ite (Z.le hs (Z.const 0)) (Z.const 0) hs) fun y => ?_
    exact (max_def _ _).symm
  have massP : Z E (fun x => mass (s x)) := ZA.sum hm pos
  have test := ((massP.eq (Z.const 0)).along (fun y : Step m => y.1)).comp (P.base E m)
  have w : ZA E m (fun x => weight (s x)) := Z.ite test (Z.const 1) pos
  have tot : Z E (fun x => total (s x)) := ZA.sum hm w
  exact Q.div (Z.toQ w) (Z.toQ ((tot.along Sigma.fst).comp (P.base E m)))

private theorem paymentAt {Y : Type} {F : Y → W} {r : Y → X} {j : ∀ y, Fin (n (r y))}
    (hm : U E m) (hg : ZM E m n g) (hr : QA E m (fun x => row (s x)))
    (sub : P F (fun y => E (r y))) (hj : U F (fun y => (j y).val)) :
    Q F (fun y => payment (g (r y)) (s (r y)) (j y)) := by
  let d := fun y => m (r y)
  have hd : U F d := (hm.along r).comp sub
  have base := P.base F d
  have env := base.comp (sub.along Sigma.fst)
  have hi := U.index F d
  have a := hg (r := fun z : Step d => r z.1) env (fun z => z.2) (fun z => j z.1) hi
    ((hj.along Sigma.fst).comp base)
  have hrow := QA.get hr (r := fun z : Step d => r z.1) env (fun z => z.2) hi
  exact QA.sum (a := fun y i => row (s (r y)) i * (g (r y) i (j y) : ℚ)) hd (hrow.mul a.toQ)

set_option maxHeartbeats 1000000 in
private theorem payments (hm : U E m) (hg : ZM E m n g)
    (hs : ZA E m (fun x i => (s x)[i])) : QA E n (fun x => payment (g x) (s x)) :=
  paymentAt (s := s) (g := g) (Y := Step n) (F := idxEnv E n) (r := Sigma.fst)
    (j := fun y => y.2) hm hg (rows (s := s) hm hs)
    (P.base E n) (U.index E n)

variable [∀ x, NeZero (n x)]

theorem bestIdx (hm : U E m) (hn : U E n) (hg : ZM E m n g)
    (hs : ZA E m (fun x i => (s x)[i])) : U E (fun x => (best (g x) (s x)).val) := by
  refine QA.minIdx (i := fun x => best (g x) (s x)) hn (payments (s := s) hm hg hs)
    (fun x => best_le (g x) (s x)) ?_
  intro x j h
  exact Finset.min'_le _ j (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, fun k => h.trans (best_le (g x) (s x) k)⟩)

theorem step (hm : U E m) (hn : U E n) (hg : ZM E m n g)
    (hs : ZA E m (fun x i => (s x)[i])) :
    ZA E m (fun x i => (Feedback.ApproximateLP.next (g x) (s x))[i]) := by
  let j := fun x => best (g x) (s x)
  have hj := bestIdx (s := s) hm hn hg hs
  have hl : Z E (fun x => level (g x) (s x)) :=
    (QA.get (payments (s := s) hm hg hs) (r := id) (P.id E) j hj).ceil
  have base := P.base E m
  have a := hg (r := Sigma.fst) base (fun y => y.2) (fun y => j y.1)
    (U.index E m) ((hj.along Sigma.fst).comp base)
  refine Z.congr (Z.add hs (a.sub ((hl.along Sigma.fst).comp base))) fun y => ?_
  simp [Feedback.ApproximateLP.next, j]

#print axioms rows
#print axioms bestIdx
#print axioms step
end Stitch.Tape.Gate
