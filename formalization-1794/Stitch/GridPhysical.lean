import Stitch.GridSize
import Stitch.GridCover
import Stitch.Charts

/-! # The uniform grid in the actual square of feedback slopes -/
noncomputable section
namespace Stitch.Grid

def label (n : ℕ) (v : Vertex n) : Prediction.Label :=
  ![Game.q + width n * px v, Game.q + width n * py v]

def physical (n : ℕ) (x : Charts.Plane) : Charts.Plane :=
  (Game.q + width n * x.1, Game.q + width n * x.2)

variable {n : ℕ}

theorem injective_physical (hn : 0 < n) : Function.Injective (physical n) := by
  intro x y h
  have hw := (width_pos hn).ne'
  exact Prod.ext (mul_left_cancel₀ hw (add_left_cancel (congrArg Prod.fst h)))
    (mul_left_cancel₀ hw (add_left_cancel (congrArg Prod.snd h)))

theorem physical_cover (hn : 0 < n) (z : Charts.Plane) (hz : z ∈ Charts.domain) :
    ∃ d : Cell n, ∃ l : Interpolation.Prob (Fin 3), physical n (raw d l) = z := by
  have hw := width_pos hn
  have toGrid {t : ℝ} (ht : t ∈ Set.Icc Game.q Game.L) :
      (t - Game.q) / width n ∈ Set.Icc (0 : ℝ) n := by
    refine ⟨div_nonneg (sub_nonneg.mpr ht.1) hw.le, (div_le_iff₀ hw).mpr ?_⟩
    rw [mul_comm, width_mul hn]
    exact sub_le_sub ht.2 le_rfl
  obtain ⟨d,l,he⟩ := cover hn _ _ (toGrid hz.1) (toGrid hz.2)
  refine ⟨d,l,?_⟩
  rw [he]
  simp [physical, mul_div_cancel₀ _ hw.ne']

private theorem corners (c : Cell n) (k : Fin 3) :
    (px (c.idx k) = (c.x.val : ℝ) ∨ px (c.idx k) = (c.x.val : ℝ) + 1) ∧
    (py (c.idx k) = (c.y.val : ℝ) ∨ py (c.idx k) = (c.y.val : ℝ) + 1) := by
  rcases c with ⟨x,y,b⟩
  cases b <;> fin_cases k <;> simp [Cell.idx, px, py]

private theorem side (hn : 0 < n) {a x y : ℝ}
    (hx : x = a ∨ x = a + 1) (hy : y = a ∨ y = a + 1) :
    |(Game.q + width n * x) - (Game.q + width n * y)| ≤ width n := by
  rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_pos (width_pos hn)]
  apply mul_le_of_le_one_right (width_pos hn).le
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp

/-- Coordinatewise diameter of either triangle after rescaling. -/
theorem diameter (hn : 0 < n) (c : Cell n) (k j : Fin 3) (i : Fin 2) :
    |label n (c.idx k) i - label n (c.idx j) i| ≤ width n := by
  fin_cases i
  · exact side hn (corners c k).1 (corners c j).1
  · exact side hn (corners c k).2 (corners c j).2

#print axioms injective_physical
#print axioms physical_cover
#print axioms diameter

end Stitch.Grid
end
