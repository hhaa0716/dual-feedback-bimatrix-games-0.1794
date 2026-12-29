import Bit.Pick
import Bit.Vertex
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! The affine cell test has only three unknowns. Enumerate all ordered
bases of the nine inequalities and check the Cramer vectors directly.
Total division at singular bases is harmless because every candidate is tested. -/
noncomputable section
namespace Stitch.Fixed
open Bit Game
namespace Tri

abbrev U := Fin 2 × Bool
abbrev V := Fin 3
abbrev Rows := U ⊕ V ⊕ Bool
abbrev Basis := V → Rows

def coeff (F : U → V → ℝ) : Matrix Rows V ℝ :=
  Matrix.of fun i j =>
    match i with
    | .inl k => F k j
    | .inr (.inl k) => if k = j then -1 else 0
    | .inr (.inr b) => if b then 1 else -1

def bound : Rows → ℝ
  | .inl _ => Game.r
  | .inr (.inl _) => 0
  | .inr (.inr b) => if b then 1 else -1

def basis (F : U → V → ℝ) (f : Basis) := (coeff F).submatrix f id

def cand (F : U → V → ℝ) (f : Basis) (i : V) :=
  ((basis F f).updateCol i (bound ∘ f)).det / (basis F f).det

def fail (F : U → V → ℝ) (f : Basis) : ℝ :=
  ∑ i, if (coeff F).mulVec (cand F f) i ≤ bound i then (0 : ℝ) else 1

def win (F : U → V → ℝ) := pick (fail F)

theorem coeff_iff (F : U → V → ℝ) (x : V → ℝ) :
    (coeff F).mulVec x ≤ bound ↔
      (∀ j, 0 ≤ x j) ∧ (∑ j, x j) = 1 ∧ (∀ i, ∑ j, x j * F i j ≤ Game.r) := by
  constructor
  · intro h
    refine ⟨fun j => ?_, le_antisymm ?_ ?_, fun i => ?_⟩
    · simpa [Matrix.mulVec_apply_eq_sum, coeff, bound, ite_mul] using h (.inr (.inl j))
    · simpa [Matrix.mulVec_apply_eq_sum, coeff, bound] using h (.inr (.inr true))
    · simpa [Matrix.mulVec_apply_eq_sum, coeff, bound, Finset.sum_neg_distrib]
        using h (.inr (.inr false))
    · simpa [Matrix.mulVec_apply_eq_sum, coeff, bound, mul_comm] using h (.inl i)
  · rintro ⟨hj,hs,hf⟩ (i | j | (_|_))
    · simpa [Matrix.mulVec_apply_eq_sum, coeff, bound, mul_comm] using hf i
    · simpa [Matrix.mulVec_apply_eq_sum, coeff, bound, ite_mul] using hj j
    · simp [Matrix.mulVec_apply_eq_sum, coeff, bound, Finset.sum_neg_distrib, hs]
    · simp [Matrix.mulVec_apply_eq_sum, coeff, bound, hs]

theorem fail_iff (F : U → V → ℝ) (f : Basis) :
    fail F f ≤ 0 ↔ (coeff F).mulVec (cand F f) ≤ bound := by
  constructor
  · intro h i
    let e (k : Rows) := if (coeff F).mulVec (cand F f) k ≤ bound k then (0 : ℝ) else 1
    have hn (k : Rows) (_ : k ∈ Finset.univ) : 0 ≤ e k := by
      unfold e
      split
      · exact le_rfl
      · exact zero_le_one
    have hi : e i ≤ 0 := (Finset.single_le_sum hn (Finset.mem_univ i)).trans h
    by_contra hbad
    simp [e,hbad] at hi
    exact one_pos.not_ge hi
  · intro h
    unfold fail
    simp [h _]

end Tri

def tri (F : Tri.U → Tri.V → ℝ) : Reply Tri.U Tri.V where
  flag := if Tri.fail F (Tri.win F) ≤ 0 then 0 else 1
  row := Game.point (0,false)
  col := if h : Tri.fail F (Tri.win F) ≤ 0 then
    let hp := (Tri.coeff_iff _ _).mp ((Tri.fail_iff _ _).mp h)
    ⟨Tri.cand F (Tri.win F), hp.1, hp.2.1⟩
  else Game.point 0

theorem tri_col (F : Tri.U → Tri.V → ℝ) (j : Tri.V) :
    (tri F).col.w j = if Tri.fail F (Tri.win F) ≤ 0 then Tri.cand F (Tri.win F) j
      else (Game.point (0 : Tri.V)).w j := by
  by_cases h : Tri.fail F (Tri.win F) ≤ 0 <;> simp [tri,h]

namespace Tri

private theorem cand_eq (F : U → V → ℝ) (f : Basis) (y : V → ℝ)
    (hn : (basis F f).det ≠ 0) (he : (basis F f).mulVec y = bound ∘ f) :
    cand F f = y := by
  have h : (basis F f).cramer (bound ∘ f) = (basis F f).det • y := by
    rw [Matrix.cramer_eq_adjugate_mulVec, ← he, Matrix.mulVec_mulVec,
      Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  funext i
  rw [cand, ← Matrix.cramer_apply, h, Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hn]

theorem win_ok (F : U → V → ℝ) (p : Game.Dist V) (h : ∀ i, Game.avg p (F i) ≤ Game.r) :
    fail F (win F) ≤ 0 := by
  have hp := (coeff_iff F p.w).mpr ⟨p.nn, p.total, h⟩
  have hb : ∃ c : ℝ, ∀ y : V → ℝ, (coeff F).mulVec y ≤ bound → ∀ j, |y j| ≤ c := by
    refine ⟨1, fun y hy j => ?_⟩
    obtain ⟨hn,hs,_⟩ := (coeff_iff _ _).mp hy
    rw [abs_of_nonneg (hn j)]
    exact (Finset.single_le_sum (f := y) (fun i _ => hn i) (Finset.mem_univ j)).trans_eq hs
  obtain ⟨y,f,hy,_,hn,he⟩ := vertex (coeff F) bound 0 p.w hp hb
  refine pick_ok (fail F) ⟨f, (fail_iff _ _).mpr ?_⟩
  rw [cand_eq F f y hn he]
  exact hy

end Tri

/-- The exact three-coordinate solver always passes on a feasible system
and returns a feasible distribution whenever it passes. -/
theorem tri_ok (F : Tri.U → Tri.V → ℝ) :
    ((tri F).flag ≤ 0 → ∀ i, Game.avg (tri F).col (F i) ≤ Game.r) ∧
    ((∃ y : Game.Dist (Fin 3), ∀ i, Game.avg y (F i) ≤ Game.r) → (tri F).flag ≤ 0) := by
  constructor
  · intro h i
    have hw : Tri.fail F (Tri.win F) ≤ 0 := by
      by_contra hn
      exact one_pos.not_ge (by simpa [tri,hn] using h : (1 : ℝ) ≤ 0)
    have hv := (Tri.coeff_iff _ _).mp ((Tri.fail_iff _ _).mp hw)
    simpa only [Game.avg, tri_col, if_pos hw] using hv.2.2 i
  · rintro ⟨y,hy⟩
    simp [tri, Tri.win_ok F y hy]

#print axioms tri_ok
end Stitch.Fixed
end

