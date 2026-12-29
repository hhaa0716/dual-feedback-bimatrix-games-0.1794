import Fixed.FanTicks

/-! Bounds for the rational evaluator's sum and maximum scans. The
initial candidate of a maximum can be any input position. -/
namespace Stitch.Uniform
open Bit Fixed Finset

private theorem scan_bound {n l k : ℕ} {t : Fin n → ℕ} (hn : n ≤ l)
    (h : ∀ i, t i ≤ k) : (∑ i, t i) ≤ (l+1)*k := by
  refine (sum_le_sum (s := univ) (fun i _ => h i)).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (by omega)

private theorem room (u l : ℕ) : u ≤ (l+1)*(u+2) := by
  rw [Nat.succ_mul]
  omega

theorem sum_rate {n l u : ℕ} (f : Fin n → ℚ) (hn : n ≤ l) (h : ∀ i, Fits u (f i : ℝ)) :
    Fits ((l+1)*(u+2)) ((∑ i, f i : ℚ) : ℝ) ∧
      ratSumTicks f ≤ (l+1)*(100*(2*((l+1)*(u+2))+4)^3) := by
  have hc : Fintype.card (Fin n) ≤ l := by simpa
  rw [Rat.cast_sum, ratSumTicks]
  refine ⟨fits_sum hc h, scan_bound hn fun i => ?_⟩
  rw [ratPairTicks_eq, Rat.cast_sum]
  have hs : (univ.filter (· < i)).card ≤ l := (card_le_univ _).trans hc
  exact pairTicks_le ((fits_partial_sum _ h).up (Nat.mul_le_mul_right _ (by omega)))
    ((h i).up (room u l))

private theorem sup_fits {n l u : ℕ} (f : Fin n → ℚ) (h : ∀ i, Fits u (f i : ℝ))
    {s : Finset (Fin n)} {hs : s.Nonempty} :
    Fits ((l+1)*(u+2)) ((s.sup' hs f : ℚ) : ℝ) := by
  obtain ⟨j,_,he⟩ := exists_mem_eq_sup' hs f
  rw [he]
  exact (h j).up (room u l)

theorem best_rate {n l u : ℕ} [NeZero n] (k : Fin n) (f : Fin n → ℚ)
    (hn : n ≤ l) (h : ∀ i, Fits u (f i : ℝ)) :
    Fits ((l+1)*(u+2)) ((Finset.univ.sup' Finset.univ_nonempty f : ℚ) : ℝ) ∧
      ratMaxTicks k f ≤ (l+1)*(100*(2*((l+1)*(u+2))+4)^3) := by
  rw [ratMaxTicks]
  refine ⟨sup_fits f h, scan_bound hn fun i => ?_⟩
  rw [ratPairTicks_eq]
  exact pairTicks_le (sup_fits f h) ((h i).up (room u l))

#print axioms sum_rate
#print axioms best_rate
end Stitch.Uniform
