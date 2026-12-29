import Bit.Width

/-! Clearing a family of rational coefficients with one common denominator.
The magnitude of every scaled entry has at most n(m+1)+1 bits. -/
namespace Stitch.Bit

theorem clear_common {U : Type} [Fintype U] {m n : ℕ} (x : U → ℝ)
    (hm : Fintype.card U ≤ m) (h : ∀ i, Fits n (x i)) :
    ∃ (d : ℕ) (a : U → ℤ), 0 < d ∧
      (∀ i, (a i).natAbs ≤ 2^(n*(m+1))) ∧
      (∀ i, (a i : ℝ) = (d : ℝ) * x i) := by
  classical
  choose a b hb ha hm' hx using h
  let d := ∏ i, b i
  let t := fun i => ∏ j ∈ Finset.univ.erase i, b j
  have eq (i : U) : b i * t i = d := Finset.mul_prod_erase _ _ (Finset.mem_univ i)
  have ht (i : U) : t i ≤ 2^(n*m) := by
    have hc : (Finset.univ.erase i).card ≤ m :=
      (Finset.card_le_univ _).trans hm
    calc
      t i ≤ ∏ _j ∈ Finset.univ.erase i, 2^n :=
        Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun j _ => hm' j)
      _ = 2^(n*(Finset.univ.erase i).card) := by rw [Finset.prod_const, pow_mul]
      _ ≤ 2^(n*m) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hc)
  refine ⟨d, fun i => a i * t i, Finset.prod_pos (fun i _ => hb i), ?_, ?_⟩
  · intro i
    rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_succ, pow_add, Nat.mul_comm (2^(n*m))]
    exact Nat.mul_le_mul (ha i) (ht i)
  · intro i
    have hp : (b i : ℝ) ≠ 0 := by exact_mod_cast (hb i).ne'
    rw [hx, ← eq i]
    push_cast
    field_simp

#print axioms clear_common
end Stitch.Bit
