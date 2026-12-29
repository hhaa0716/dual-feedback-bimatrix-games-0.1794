import Bit.School
import Fixed.MWCharge

/-!
A formula of charge t can spend one node allowance on its root and
two more per tick. The slack pays for children of zero charge,
including sums over the empty index set.
-/

namespace Stitch.Fixed
open Bit

def quota (B t : ℕ) := B * (2*t+1)

theorem quota_bin {B s t c a b : ℕ} (ha : a ≤ quota B s) (hb : b ≤ quota B t)
    (hc : 1 ≤ c) : B+a+b ≤ quota B (s+t+c) := by
  refine (Nat.add_le_add (Nat.add_le_add_left ha B) hb).trans ?_
  unfold quota
  rw [← mul_one_add, ← Nat.mul_add]
  exact Nat.mul_le_mul_left _ (by omega)

theorem quota_ite {B s t p q c d a b u v : ℕ}
    (ha : a ≤ quota B s) (hb : b ≤ quota B t)
    (hu : u ≤ quota B p) (hv : v ≤ quota B q) (hc : 2 ≤ c) :
    B+a+b+u+v ≤ quota B (s+t+p+q+c+d) := by
  refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left ha B) hb) hu) hv).trans ?_
  unfold quota
  rw [← mul_one_add, ← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add]
  exact Nat.mul_le_mul_left _ (by omega)

variable {U V : Type} [Fintype U] [Fintype V]

theorem quota_sum {B c : ℕ} {a t : U → ℕ}
    (ha : ∀ i, a i ≤ quota B (t i)) (hc : Fintype.card U ≤ c) :
    B+(∑ i, a i) ≤ quota B ((∑ i, t i)+c) := by
  refine (Nat.add_le_add_left (Finset.sum_le_sum (fun i _ => ha i)) B).trans ?_
  simp only [quota, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, Nat.mul_one]
  rw [← mul_one_add]
  exact Nat.mul_le_mul_left _ (by omega)

theorem quota_lp {B c d : ℕ} {a t : U → V → ℕ}
    (ha : ∀ i j, a i j ≤ quota B (t i j)) (hc : Fintype.card U * Fintype.card V ≤ c) :
    B+(∑ i, ∑ j, a i j) ≤ quota B ((∑ i, ∑ j, t i j)+c+d+2) := by
  refine (Nat.add_le_add_left
    (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ha i j))) B).trans ?_
  simp only [quota, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, Nat.mul_one]
  rw [← mul_one_add]
  exact Nat.mul_le_mul_left _ (by omega)

theorem pair_one (x y : ℝ) : 2 ≤ pairTicks x y := by
  have h := Nat.pow_le_pow_left (show 4 ≤ width x + width y + 4 by omega) 3
  unfold pairTicks
  omega

theorem card_sum (f : U → ℝ) : Fintype.card U ≤ sumTicks f := by
  unfold sumTicks
  calc
    _ = ∑ _i : U, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun _ _ => (show 1 ≤ 2 by decide).trans (pair_one _ _)

theorem card_max [Nonempty U] (f : U → ℝ) : Fintype.card U ≤ maxTicks f := by
  unfold maxTicks
  calc
    _ = ∑ _i : U, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun _ _ => (show 1 ≤ 2 by decide).trans (pair_one _ _)

theorem card_input (F : U → V → ℝ) : Fintype.card U * Fintype.card V ≤ inputTicks F := by
  unfold inputTicks
  calc
    _ = ∑ _i : U, ∑ _j : V, 1 := by simp
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      have h := pair_one (F i j) 0
      dsimp only [loadTicks]
      omega

end Stitch.Fixed

