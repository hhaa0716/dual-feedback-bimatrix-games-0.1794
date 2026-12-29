import Bit.Clear
import Bit.DetBound
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Ring

/-! A uniform exponent for every coordinate of a nonsingular rational
system. The same denominator is used for A and b, including the
replaced column of the numerator determinant. -/
namespace Stitch.Bit
open Matrix

private theorem exponent_bound (m n : ℕ) :
    2 * (m*m + n*(m*m+m+1)*m) + 2 ≤ (m+n+2)^6 := by
  ring_nf
  omega

private theorem int_fits {z : ℤ} {k : ℕ} (h : z.natAbs ≤ 2^k) : Fits k (z : ℝ) :=
  ⟨z, 1, by decide, h, Nat.one_le_two_pow, by simp⟩

theorem cramer {V : Type} [Fintype V] [DecidableEq V] {m n : ℕ}
    (A : Matrix V V ℝ) (b y : V → ℝ) (hm : Fintype.card V ≤ m)
    (a : ∀ i j, Fits n (A i j)) (h : ∀ j, Fits n (b j))
    (hi : A.det ≠ 0) (e : A.mulVec y = b) :
    ∀ i, Fits ((m+n+2)^6) (y i) := by
  let x : (V × V) ⊕ V → ℝ := Sum.elim (fun ij => A ij.1 ij.2) b
  have hx : ∀ i, Fits n (x i) := by
    rintro (⟨i,j⟩|j)
    · exact a i j
    · exact h j
  have hs : Fintype.card ((V × V) ⊕ V) ≤ m*m+m := by
    rw [Fintype.card_sum,Fintype.card_prod]
    exact Nat.add_le_add (Nat.mul_le_mul hm hm) hm
  obtain ⟨d,u,hd,hu,hcast⟩ := clear_common x hs hx
  let M : Matrix V V ℤ := Matrix.of (fun i j => u (.inl (i,j)))
  let c : V → ℤ := fun i => u (.inr i)
  let D := M.map (fun z => (z : ℝ))
  let z : V → ℝ := fun i => (c i : ℝ)
  have hD : D = (d : ℝ) • A := by
    ext i j
    exact hcast (.inl (i,j))
  have hz : z = (d : ℝ) • b := funext fun i => hcast (.inr i)
  have hd' : D.det ≠ 0 := by
    rw [hD, det_smul]
    exact mul_ne_zero (pow_ne_zero _ (by positivity)) hi
  have he : D.mulVec y = z := by rw [hD,smul_mulVec,e,hz]
  have hcr : D.cramer z = D.det • y := by
    rw [cramer_eq_adjugate_mulVec, ← he, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
  have denominator : Fits (m*m + n*(m*m+m+1)*m) D.det := by
    have hdet := int_fits (det_bound (n := n*(m*m+m+1)) M hm
      (fun i j => hu (.inl (i,j))))
    rw [Int.cast_det] at hdet
    exact hdet
  intro i
  have hn : ∀ j k, ((M.updateCol i c) j k).natAbs ≤ 2^(n*(m*m+m+1)) := by
    intro j k
    rw [updateCol_apply]
    split
    · exact hu (.inr j)
    · exact hu (.inl (j,k))
  have numerator : Fits (m*m + n*(m*m+m+1)*m) (D.cramer z i) := by
    have hdet := int_fits (det_bound _ hm hn)
    rw [Int.cast_det, map_updateCol] at hdet
    exact hdet
  have hratio : D.cramer z i / D.det = y i := by
    rw [hcr, Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hd']
  rw [← hratio]
  exact (numerator.div denominator).up (exponent_bound m n)

#print axioms cramer
end Stitch.Bit
