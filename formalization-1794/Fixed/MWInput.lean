import Bit.Writer

/-! Finite reindexing and a bounded rational table for the integer solver.
Reindexing is fixed for each shape. The decoder recovers every wire carrying
a rational value and clamping leaves every in-range value unchanged. -/
noncomputable section
namespace Stitch.Fixed
open Bit

def mwN : ℕ := 10^25

theorem mwN_pos : 0 < mwN := by unfold mwN; positivity

variable {U V : Type} [Fintype U] [Fintype V]

def mwA (F : U → V → ℝ) (i : Fin (Fintype.card U)) (j : Fin (Fintype.card V)) : ℚ :=
  max (-1) (min 1 (readWire (wire (F ((Fintype.equivFin U).symm i)
    ((Fintype.equivFin V).symm j)))))

theorem mwA_box (F : U → V → ℝ) : ∀ i j, -1 ≤ mwA F i j ∧ mwA F i j ≤ 1 :=
  fun _ _ => ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem mwA_correct (F : U → V → ℝ)
    (hw : ∀ i j, (readWire (wire (F i j)) : ℝ) = F i j)
    (hb : ∀ i j, -1 ≤ F i j ∧ F i j ≤ 1) (i : U) (j : V) :
    (mwA F (Fintype.equivFin U i) (Fintype.equivFin V j) : ℝ) = F i j := by
  simp only [mwA, Equiv.symm_apply_apply]
  have h : -1 ≤ readWire (wire (F i j)) ∧ readWire (wire (F i j)) ≤ 1 := by
    have h' := hb i j
    rw [← hw i j] at h'
    exact_mod_cast h'
  rw [min_eq_right h.2, max_eq_right h.1, hw]

end Stitch.Fixed
end
