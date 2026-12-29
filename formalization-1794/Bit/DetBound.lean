import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Int.NatAbs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorial.Basic

/-! A direct Leibniz estimate for the binary size of an integer determinant. -/
namespace Stitch.Bit

theorem det_bound {V : Type} [Fintype V] [DecidableEq V] {m n : ℕ}
    (A : Matrix V V ℤ) (hm : Fintype.card V ≤ m)
    (h : ∀ i j, (A i j).natAbs ≤ 2^n) : A.det.natAbs ≤ 2^(m*m + n*m) := by
  have hcount : Fintype.card (Equiv.Perm V) ≤ 2^(m*m) := by
    rw [Fintype.card_perm, pow_mul]
    exact (Nat.factorial_le hm).trans (m.factorial_le_pow.trans
      (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := m)).le _))
  have term (σ : Equiv.Perm V) : (∏ i, A (σ i) i).natAbs ≤ 2^(n*m) := by
    calc
      _ = ∏ i, (A (σ i) i).natAbs := map_prod Int.natAbsHom (fun i => A (σ i) i) _
      _ ≤ ∏ _i : V, (2:ℕ)^n :=
        Finset.prod_le_prod' fun i _ => h (σ i) i
      _ = 2^(n*Fintype.card V) := by rw [Finset.prod_const, Finset.card_univ, pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hm)
  rw [Matrix.det_apply', pow_add]
  refine (Int.natAbs_sum_le _ _).trans ?_
  refine le_trans (b := ∑ _σ : Equiv.Perm V, (2:ℕ)^(n*m)) ?_ ?_
  · apply Finset.sum_le_sum
    intro σ _
    rw [Int.cast_id, Int.natAbs_mul, Int.units_natAbs, one_mul]
    exact term σ
  · rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hcount

#print axioms det_bound
end Stitch.Bit
