import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! An active system with zero kernel has a nonsingular square subsystem. -/
namespace Stitch.Bit

theorem vertex_basis {U V : Type} [Fintype U] [Fintype V] [DecidableEq V]
    (A : Matrix U V ℝ) (b : U → ℝ) (y : V → ℝ)
    (hk : ∀ z : V → ℝ, (∀ i, A.mulVec y i = b i → A.mulVec z i = 0) → z = 0) :
    ∃ f : V → U, (A.submatrix f id).det ≠ 0 ∧ (A.submatrix f id).mulVec y = b ∘ f := by
  classical
  let Active := {i : U // A.mulVec y i = b i}
  let M : Matrix Active V ℝ := A.submatrix Subtype.val id
  have hm : Function.Injective M.mulVecLin := by
    intro z z' he
    apply sub_eq_zero.mp
    apply hk
    have hz : M.mulVecLin (z - z') = 0 := by rw [map_sub, he, sub_self]
    intro i hi
    exact congrFun hz ⟨i,hi⟩
  have hr : M.rank = Fintype.card V := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hm, Module.finrank_pi]
  obtain ⟨W,a,ha,hs,hi⟩ := exists_linearIndependent' ℝ M.row
  let : Fintype W := Fintype.ofInjective a ha
  have hc : Fintype.card W = Fintype.card V := by
    rw [← hr, Matrix.rank_eq_finrank_span_row, ← hs, finrank_span_eq_card hi]
  let e := Fintype.equivOfCardEq hc.symm
  let f := fun j : V => (a (e j)).val
  refine ⟨f, ?_, funext fun j => (a (e j)).property⟩
  have hf : LinearIndependent ℝ (A.submatrix f id).row := hi.comp e e.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp hf)).ne_zero

#print axioms vertex_basis
end Stitch.Bit
