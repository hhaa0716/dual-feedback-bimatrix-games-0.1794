import Fixed.Code
import OracleCost.ApproximateEncodedCorrect

/-!
The integer cache readout and the ideal time averages have identical
coordinates. Only the upper bound is tested, so no lower-bound computation
is needed for the gate's flag.
-/
namespace Stitch.Tape.Gate
open Feedback.ApproximateLP Feedback.ApproximateEncodedOracle Feedback.ApproximateCache
open Finset

variable {m n : ℕ}

def clipped (A : Fin m → Fin n → ℚ) (i : Fin m) (j : Fin n) :=
  max (-1) (min 1 (A i j))

theorem clipped_bounds (A : Fin m → Fin n → ℚ) (i : Fin m) (j : Fin n) :
    -1 ≤ clipped A i j ∧ clipped A i j ≤ 1 :=
  ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem digits_bounds (A : Fin m → Fin n → ℚ) (K : ℕ) (i : Fin m) (j : Fin n) :
    0 ≤ digits (clipped A) K i j ∧ digits (clipped A) K i j ≤ K := by
  rw [← Feedback.ApproximateDigitCost.digits_correct]
  exact Feedback.ApproximateDigitCost.read_range _ K (clipped_bounds A) i j

variable [NeZero m] [NeZero n]

def flag (A : Fin m → Fin n → ℚ) (y : Fin n → ℚ) : ℚ :=
  if univ.sup' univ_nonempty (fun i => ∑ j, A i j * y j) ≤ 897/5000 then 0 else 1

private theorem values (A : Fin m → Fin n → ℚ) (N : ℕ) (hN : 0 < N)
    (hA : ∀ i j, -1 ≤ A i j ∧ A i j ≤ 1) :
    let g := digits A (6*N)
    let T := m*(6*N)^2
    let z := (Feedback.ApproximateEncodedOracle.solve A N).value
    (∀ i : Fin m, rat (z.rowNumerators[i],z.rowDen) = meanRow g T i) ∧
    (∀ j : Fin n, rat (z.colNumerators[j],z.colDen) = meanCol g T j) ∧
    rat z.upper = univ.sup' univ_nonempty (fun i => ∑ j, A i j * meanCol g T j) := by
  have h := solve_correct A N hN hA
  obtain ⟨hx,hy⟩ := read_final A N hN
  refine ⟨fun i => (h.row i).trans (congrFun hx i),
    fun j => (h.col j).trans (congrFun hy j), h.upper.trans ?_⟩
  exact congrArg (fun y : Fin n → ℚ => univ.sup' univ_nonempty (fun i => ∑ j, A i j * y j)) hy

theorem gate_eq (A : Fin m → Fin n → ℚ) (p : Option (Fin m ⊕ Fin n)) :
    let F := clipped A
    let K : ℕ := 6 * 10^25
    let T := m*K^2
    let g := digits F K
    Fixed.Code.gate p A = match p with
      | none => flag F (meanCol g T)
      | some (.inl i) => meanRow g T i
      | some (.inr j) => meanCol g T j := by
  obtain ⟨hx,hy,hu⟩ := values (clipped A) (10^25) (by positivity) (clipped_bounds A)
  rcases p with _ | (i | j)
  · exact congrArg (fun u : ℚ => if u ≤ 897/5000 then (0 : ℚ) else 1) hu
  · exact hx i
  · exact hy j

#print axioms gate_eq
end Stitch.Tape.Gate
