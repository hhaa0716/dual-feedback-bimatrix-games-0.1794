import Bit.Canonical
import OracleCost.ApproximateEncodedWidth
import OracleCost.ApproximateOracleContract

/-!
One common budget for the integer oracle, its unreduced output, and the
corresponding real coordinates of the reply. The input bound may refer to
any representation with positive denominator. The oracle reads the reduced
rational coefficients, which obey exactly the same bound.
-/
noncomputable section
namespace Stitch.Weak
open Feedback Feedback.ApproximateEncodedOracle
open Feedback.ApproximateRoundMeter Feedback.ApproximateOraclePolynomial

/-- Reducing a representation does not increase either magnitude. -/
theorem canonical_bounds {L : ℕ} {q : ℚ} (h : Bit.Fits L (q : ℝ)) :
    |q.num| ≤ (2 : ℤ)^L ∧ q.den ≤ 2^L :=
  Bit.reduced h

/-- Evaluate at a common bound on the dimensions and input coefficient
exponents. The game solver fixes N independently of this bound. -/
def oracleBudget (N : ℕ) : Polynomial ℕ :=
  witness Polynomial.X (6*N) (6*N)

private theorem tail_width (L d B U : ℕ) :
    EncodedReadout.width L d B + B + U ≤ tailBudget L d B U := by
  let t := EncodedReadout.width L d B + B + U + 2
  have h : t ≤ t^2 := le_self_pow₀ (by dsimp [t]; omega) (by decide)
  exact (Nat.le_add_right _ 2).trans (h.trans (Nat.le_add_left _ _))

private theorem budget_width (L N : ℕ) :
    let K := 6*N
    let U := L*K^2
    let B := polyWidth L L U K
    EncodedReadout.width L L B + B + U ≤ (oracleBudget N).eval L := by
  rw [oracleBudget, witness_eval, Polynomial.eval_X]
  exact (tail_width _ _ _ _).trans (Nat.le_add_left _ _)

variable {N L m n : ℕ} [NeZero m] [NeZero n]

/-- Operand bounds for the returned integer pairs, before any reduction.
In particular these apply to the two operands in the upper-endpoint test. -/
theorem oracle_raw_bound (A : Fin m → Fin n → ℚ) (hN : 0 < N)
    (ha : ∀ i j, -1 ≤ A i j ∧ A i j ≤ 1)
    (hd : ∀ i j, Bit.Fits L (A i j : ℝ)) (hm : m ≤ L) (hn : n ≤ L) :
    let u := (oracleBudget N).eval L
    let z := (solve A N).value
    (solve A N).ticks ≤ u ∧ StrategyWidth z u u ∧
    z.upper.1.natAbs ≤ 2^u ∧ z.upper.2.natAbs ≤ 2^u ∧
    z.lower.1.natAbs ≤ 2^u ∧ z.lower.2.natAbs ≤ 2^u := by
  let K := 6*N
  let U := L*K^2
  let B := polyWidth L L U K
  let W := EncodedReadout.width L L B
  let u := (oracleBudget N).eval L
  have hw : W + B + U ≤ u := budget_width L N
  have liftExp {i : ℕ} (h : i ≤ u) : (2 : ℕ)^i ≤ 2^u :=
    Nat.pow_le_pow_right (by decide) h
  have hcoeff := fun i j => canonical_bounds (hd i j)
  have ht := solve_ticks_le_witness A N L L K Polynomial.X ha hcoeff
    K.lt_two_pow_self.le hm hn (by rw [Polynomial.eval_X])
  have hs : StrategyWidth (solve A N).value B (B+U) :=
    strategy_width_polynomial A N L hN ha hm hn
  have hp := payoff_width_polynomial A N L L hN ha hcoeff hm hn
  have hb := liftExp (show B ≤ u by omega)
  have hd' := liftExp (show B+U ≤ u by omega)
  have hn' := liftExp (show W ≤ u by omega)
  have hu := liftExp (show W+U ≤ u by omega)
  exact ⟨ht, ⟨fun i => (hs.row_num i).trans hb, fun j => (hs.col_num j).trans hb,
    hs.row_den_pos, hs.col_den_pos, hs.row_den.trans hd', hs.col_den.trans hd'⟩,
    hp.2.1.trans hn', hp.2.2.2.trans hu, hp.1.trans hn', hp.2.2.1.trans (liftExp hw)⟩

private theorem fits_pair {u : ℕ} (p : ℤ × ℤ) (hp : 0 < p.2)
    (ha : p.1.natAbs ≤ 2^u) (hb : p.2.natAbs ≤ 2^u) :
    Bit.Fits u (rat p : ℝ) := by
  refine ⟨p.1,p.2.toNat,by omega,ha,by omega,?_⟩
  have h : (p.2.toNat : ℝ) = (p.2 : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hp.le
  simp [rat,h]

/-- The same budget supplies the formula model's real-coordinate bounds. -/
theorem oracle_bound (A : Fin m → Fin n → ℚ) (hN : 0 < N)
    (ha : ∀ i j, -1 ≤ A i j ∧ A i j ≤ 1)
    (hd : ∀ i j, Bit.Fits L (A i j : ℝ)) (hm : m ≤ L) (hn : n ≤ L) :
    let u := (oracleBudget N).eval L
    let z := (solve A N).value
    (solve A N).ticks ≤ u ∧
    (∀ i : Fin m, Bit.Fits u (rat (z.rowNumerators[i],z.rowDen) : ℝ)) ∧
    (∀ j : Fin n, Bit.Fits u (rat (z.colNumerators[j],z.colDen) : ℝ)) ∧
    Bit.Fits u (rat z.upper : ℝ) ∧ Bit.Fits u (rat z.lower : ℝ) := by
  obtain ⟨ht,hs,hu,hd',hl,he⟩ := oracle_raw_bound A hN ha hd hm hn
  have hc := solve_correct A N hN ha
  exact ⟨ht, fun i => fits_pair _ hs.row_den_pos (hs.row_num i) hs.row_den,
    fun j => fits_pair _ hs.col_den_pos (hs.col_num j) hs.col_den,
    fits_pair _ hc.upperDen_pos hu hd', fits_pair _ hc.lowerDen_pos hl he⟩

#print axioms canonical_bounds
#print axioms oracle_raw_bound
#print axioms oracle_bound

end Stitch.Weak
end
