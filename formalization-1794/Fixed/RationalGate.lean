import Fixed.Raw
import Fixed.MWCost
import Fixed.CodeSemantics
import Fixed.FanTicks

/-! Exact rational cost of a matrix instruction, including the input and
output transfers. All gate charges can be evaluated on finite tables of
rationals and the integer output alone. -/
namespace Stitch.Fixed.Code
open Bit Feedback.ApproximateEncodedOracle

def qWrite (x : ℚ) : ℕ := 2*rationalWidth x + 4

def qLoad (x : ℚ) : ℕ :=
  let y := min 1 x
  qWrite x + ratPairTicks x 0 + 2*ratPairTicks 1 x + 2*ratPairTicks (-1) y + qWrite (max (-1) y)

def qUnpack (p : ℤ × ℤ) : ℕ :=
  let w := Feedback.ApproximatePrimitives.bits p.1 + Feedback.ApproximatePrimitives.bits p.2
  w + 100*(w+4)^3 + qWrite (rat p)

def qOutput {m n : ℕ} (z : Output m n) : ℕ :=
  (∑ i : Fin m, qUnpack (z.rowNumerators[i], z.rowDen)) +
  (∑ j : Fin n, qUnpack (z.colNumerators[j], z.colDen)) +
  qUnpack z.upper + qUnpack z.lower + ratPairTicks (rat z.upper) (897/5000) + 4

def gateTicks {m n : ℕ} [NeZero m] [NeZero n] (A : Fin m → Fin n → ℚ) : ℕ :=
  let run := solve (fun i j => max (-1) (min 1 (A i j))) (10^25)
  (∑ i, ∑ j, qLoad (A i j)) + run.ticks + qOutput run.value

theorem qWrite_eq (x : ℚ) : qWrite x = writeTicks (x : ℝ) := by
  simp only [qWrite, writeTicks, rational_width]

theorem qLoad_eq (x : ℚ) : qLoad x = loadTicks (x : ℝ) := by
  simp only [qLoad, loadTicks, qWrite_eq, ratPairTicks_eq, Rat.cast_max, Rat.cast_min,
    Rat.cast_neg, Rat.cast_one, Rat.cast_zero, wire_length]

theorem qUnpack_eq (p : ℤ × ℤ) :
    qUnpack p = rawTicks p.1 p.2 (rat p : ℝ) := by
  simp only [qUnpack, qWrite_eq, rawTicks]

theorem qOutput_eq {m n : ℕ} (z : Output m n) : qOutput z = outputTicks z := by
  have hr : ((897/5000 : ℚ) : ℝ) = Game.r := by norm_num [Game.r]
  simp only [qOutput, qUnpack_eq, ratPairTicks_eq, hr]
  rfl

variable {U V : Type} [Fintype U] [Fintype V] [Nonempty U] [Nonempty V]

theorem gateTicks_eq (A : U → V → ℚ) :
    gateTicks (matrix A) = (rawContract mwContract).ticks (fun i j => (A i j : ℝ)) := by
  have hload : (∑ i, ∑ j, qLoad (matrix A i j)) = inputTicks (fun i j => (A i j : ℝ)) := by
    refine Fintype.sum_equiv (Fintype.equivFin U).symm _ _ fun _ => ?_
    exact Fintype.sum_equiv (Fintype.equivFin V).symm _ _ (fun _ => qLoad_eq _)
  change gateTicks (matrix A) = mwTicks (fun i j => (A i j : ℝ))
  unfold gateTicks mwTicks
  rw [raw_table A]
  dsimp only
  rw [hload, qOutput_eq]
  rfl

theorem lp_ticks (F : U → V → ℝ) (z : U → V → Code) (a : ℕ → ℚ)
    (h : ∀ i j, ((z i j).eval a : ℝ) = F i j) :
    gateTicks (fun i j => (matrix z i j).eval a) = (rawContract mwContract).ticks F := by
  have he : F = fun i j => ((z i j).eval a : ℝ) := by
    funext i j
    exact (h i j).symm
  rw [he]
  exact gateTicks_eq (fun i j => (z i j).eval a)

#print axioms lp_ticks
end Stitch.Fixed.Code
