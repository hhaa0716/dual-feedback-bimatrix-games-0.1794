import Stitch.GridBase
import Mathlib.Tactic.FinCases

/-! # Coverage by the two triangles in every unit cell -/
noncomputable section
namespace Stitch.Grid
open Interpolation

/-- At the right endpoint take the last cell, with offset one. -/
private theorem interval {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) n) :
    ∃ i : Fin n, (i.val : ℝ) ≤ x ∧ x ≤ (i.val : ℝ) + 1 := by
  rcases hx.2.eq_or_lt with he | ht
  · let i : Fin n := ⟨n - 1, by omega⟩
    have hi : (i.val : ℝ) + 1 = n := by
      exact_mod_cast (show i.val + 1 = n from Nat.sub_add_cancel hn)
    exact ⟨i, by linarith only [he, hi], by linarith only [he, hi]⟩
  · exact ⟨⟨⌊x⌋₊, (Nat.floor_lt hx.1).mpr ht⟩,
      Nat.floor_le hx.1, (Nat.lt_floor_add_one x).le⟩

private def bary (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u + v ≤ 1) :
    Prob (Fin 3) where
  w := ![1 - (u + v), u, v]
  nonneg i := by
    fin_cases i
    · exact sub_nonneg.mpr hs
    · exact hu
    · exact hv
  mass := by
    simp [Fin.sum_univ_three]
    ring

/-- The anti-diagonal separates the lower triangle from its reflection.
All four sides of the closed square are included. -/
theorem cover {n : ℕ} (hn : 0 < n) (x y : ℝ)
    (hx : x ∈ Set.Icc (0 : ℝ) n) (hy : y ∈ Set.Icc (0 : ℝ) n) :
    ∃ c : Cell n, ∃ l : Prob (Fin 3), raw c l = (x,y) := by
  obtain ⟨i, hi, hi'⟩ := interval hn hx
  obtain ⟨j, hj, hj'⟩ := interval hn hy
  rcases le_total (x - i.val + (y - j.val)) 1 with hlo | hhi
  · refine ⟨⟨i,j,false⟩, bary (x - i.val) (y - j.val) (sub_nonneg.mpr hi)
      (sub_nonneg.mpr hj) hlo, ?_⟩
    simp [raw, mean, Fin.sum_univ_three, Cell.idx, px, py, bary]
    constructor <;> ring
  · refine ⟨⟨i,j,true⟩, bary ((i.val : ℝ) + 1 - x) ((j.val : ℝ) + 1 - y)
      (sub_nonneg.mpr hi') (sub_nonneg.mpr hj') (by linarith only [hhi]), ?_⟩
    simp [raw, mean, Fin.sum_univ_three, Cell.idx, px, py, bary]
    constructor <;> ring

#print axioms cover
end Stitch.Grid
end
