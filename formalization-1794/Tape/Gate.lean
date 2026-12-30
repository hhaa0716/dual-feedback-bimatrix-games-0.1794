import Tape.GateValue
import Tape.GateMeans
import Tape.GateProjection

/-!
Evaluate the matrix instruction exactly, including the flag and the
two deterministic strategy projections. The precision is fixed by the
instruction. Its iteration count is linear in the row count.
-/
namespace Stitch.Tape
open Feedback.ApproximateLP

variable {X : Type} {E : X → W} {m n : X → ℕ}
    {A : ∀ x, Fin (m x) → Fin (n x) → ℚ}

namespace Gate

private theorem clippedMA (ha : MA E m n A) : MA E m n (fun x => clipped (A x)) := by
  intro Y F r h i j hi hj
  exact (Q.const (-1)).max ((Q.const 1).min (ha (r := r) h i j hi hj))

private theorem digitsZM (K : ℕ) (ha : MA E m n A) :
    ZM E m n (fun x => digits (A x) K) := by
  intro Y F r h i j hi hj
  exact ((Q.const ((K : ℚ)/2)).mul ((ha (r := r) h i j hi hj).add (Q.const 1))).floor

private theorem payoffs {y : ∀ x, Fin (n x) → ℚ}
    (hn : U E n) (ha : MA E m n A) (hy : QA E n y) :
    QA E m (fun x i => ∑ j, A x i j * y x j) := by
  let d := fun v : Step m => n v.1
  have hd : U (idxEnv E m) d := (hn.along Sigma.fst).comp (P.base E m)
  refine QA.sum (a := fun v j => A v.1 v.2 j * y v.1 j) hd ?_
  have hb := P.base (idxEnv E m) d
  have env := hb.comp ((P.base E m).along Sigma.fst)
  have hi := ((U.index E m).along Sigma.fst).comp hb
  have hj := U.index (idxEnv E m) d
  exact (ha (r := fun z : Step d => z.1.1) env (fun z => z.1.2) (fun z => z.2) hi hj).mul
    (QA.get hy (r := fun z : Step d => z.1.1) env (fun z => z.2) hj)

theorem test [∀ x, NeZero (m x)] {y : ∀ x, Fin (n x) → ℚ}
    (hm : U E m) (hn : U E n) (ha : MA E m n A) (hy : QA E n y) :
    Q E (fun x => flag (A x) (y x)) := by
  have upper := QA.best hm (payoffs hn ha hy)
  exact Q.ite (upper.le (Q.const (897/5000))) (Q.const 0) (Q.const 1)

end Gate

open Gate in
theorem Q.gate [∀ x, NeZero (m x)] [∀ x, NeZero (n x)]
    {proj : ∀ x, Option (Fin (m x) ⊕ Fin (n x))}
    (hm : U E m) (hn : U E n) (ha : MA E m n A)
    (hp : P E (fun x => Fixed.Code.projection (proj x))) :
    Q E (fun x => Fixed.Code.gate (proj x) (A x)) := by
  let K : ℕ := 6 * 10^25
  have hF : MA E m n (fun x => clipped (A x)) := clippedMA ha
  have hg : ZM E m n (fun x => digits (clipped (A x)) K) :=
    digitsZM (A := fun x => clipped (A x)) K hF
  obtain ⟨hr,hc⟩ := means hm hn hg (fun x => digits_bounds (A x) K) (hm.mul (U.const (K^2)))
  have hf := test (A := fun x => clipped (A x)) hm hn hF hc
  refine (Q.pickProjection hf hr hc hp).congr ?_
  intro x
  rw [gate_eq]
  rcases proj x with _ | (i | j) <;> rfl

#print axioms Q.gate
end Stitch.Tape
