import Tape.NatCmp

/-! Conversion between unary loop counters and binary arithmetic.
The reverse conversion is available for values bounded by a polynomial in
the input length, because the output has one mark per unit of value. -/

namespace Stitch.Tape

variable {X : Type} {E : X → W} {n : X → ℕ}

/-- Increment a binary accumulator once for every input mark. -/
theorem U.bin (h : U E n) : B E n := by
  refine B.iter (s := fun _ i => i) h (B.const 0) h.bound ?_ ?_
  · intro x i hi
    exact (Nat.size_le.mpr (Nat.lt_two_pow_self (n := i))).trans hi
  · intro F _ _ acc
    exact B.add acc (B.const 1)

/-- Compute the unary iteration budget itself by polynomial evaluation. -/
private theorem unaryBudget (E : X → W) (p : Polynomial ℕ) :
    U E (fun x => p.eval (E x).length) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    exact U.congr (U.add hp hq) (fun _ => by rw [Polynomial.eval_add])
  | monomial k a =>
    have hp : U E (fun x => (E x).length ^ k) := by
      induction k with
      | zero => exact U.congr (U.const 1) (fun _ => (pow_zero _).symm)
      | succ k ih =>
        exact U.congr (U.mul ih (P.len (P.id E))) (fun _ => (pow_succ _ _).symm)
    exact U.congr (U.mul (U.const a) hp) (fun _ => by rw [Polynomial.eval_monomial])

/-- The saturating counter after iteration `i` has exactly
`min i (n x)` marks, even if the polynomial bound overestimates the value. -/
theorem B.unary (h : B E n) (b : Small E n) : U E n := by
  obtain ⟨p, hp⟩ := b
  let budget : X → ℕ := fun x => p.eval (E x).length
  let s : X → ℕ → W := fun x i => ones (min i (n x))
  have run : P E (fun x => s x (budget x)) := by
    refine P.iter (s := s) (n := budget) (unaryBudget E p) ?_ ?_ ?_
    · exact P.congr (P.const []) (fun _ => by simp [s, ones])
    · refine ⟨p, fun x i _ => ?_⟩
      simp only [s, ones, List.length_replicate]
      exact (min_le_right _ _).trans (hp x)
    · have ix := U.idx E budget s
      have target := B.comp (B.along h (fun y : Step budget => y.1)) (P.env E budget s)
      have prev : U (state (n := budget) E s) (fun y => min y.2.val (n y.1)) :=
        P.prev E budget s
      refine U.congr (U.ite (B.lt (U.bin ix) target) (U.add ix (U.const 1)) prev) ?_
      intro y
      split <;> omega
  exact P.congr run (fun x => by simp only [s, budget, min_eq_right (hp x)])

end Stitch.Tape
