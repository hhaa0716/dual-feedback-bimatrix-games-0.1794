import Bit.VertexBasis
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith

/-! A nonempty bounded polyhedron admits a point at least as good
as the initial one for the specified coordinate, uniquely determined
by active inequalities. The proof does not require compactness. -/
namespace Stitch.Bit
open Finset

variable {U V : Type} [Fintype U] [Fintype V]
  {A : Matrix U V ℝ} {b : U → ℝ} {y z : V → ℝ}

private theorem bounded_direction (hy : A.mulVec y ≤ b)
    (hb : ∃ c : ℝ, ∀ w : V → ℝ, A.mulVec w ≤ b → ∀ j, |w j| ≤ c)
    (hz : z ≠ 0) : ∃ i, 0 < A.mulVec z i := by
  by_contra! h
  have feasible (t : ℝ) (ht : 0 ≤ t) : A.mulVec (y + t • z) ≤ b := by
    intro i
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht (h i))).trans (hy i)
  obtain ⟨c,hc⟩ := hb
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hz
  change z j ≠ 0 at hj
  have hc' := abs_le.mp (hc y hy j)
  rcases hj.lt_or_gt with hn|hp
  · have hdiv : 0 < (-c - y j - 1) / z j := div_pos_of_neg_of_neg (by linarith) hn
    have hl := (abs_le.mp (hc _ (feasible _ hdiv.le) j)).1
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hj] at hl
    linarith
  · have hdiv : 0 < (c - y j + 1) / z j := div_pos (by linarith) hp
    have hl := (abs_le.mp (hc _ (feasible _ hdiv.le) j)).2
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hj] at hl
    linarith

private theorem pivot (k : V) (hy : A.mulVec y ≤ b)
    (hb : ∃ c : ℝ, ∀ w : V → ℝ, A.mulVec w ≤ b → ∀ j, |w j| ≤ c)
    (hz : z ≠ 0) (ht : ∀ i, A.mulVec y i = b i → A.mulVec z i = 0)
    (hk : 0 ≤ z k) :
    ∃ w : V → ℝ, A.mulVec w ≤ b ∧ y k ≤ w k ∧
      (∀ i, A.mulVec y i = b i → A.mulVec w i = b i) ∧
      (∃ i, A.mulVec y i ≠ b i ∧ A.mulVec w i = b i) := by
  classical
  let F := univ.filter (fun i => 0 < A.mulVec z i)
  let t (i : U) := (b i - A.mulVec y i) / A.mulVec z i
  have ne : F.Nonempty := by
    obtain ⟨i,h⟩ := bounded_direction hy hb hz
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  obtain ⟨j,hj,hmin⟩ := exists_min_image F t ne
  have hj' := (mem_filter.mp hj).2
  have hn : 0 ≤ t j := div_nonneg (sub_nonneg.mpr (hy j)) hj'.le
  let w := y + t j • z
  have eq (i : U) : A.mulVec w i = A.mulVec y i + t j * A.mulVec z i := by
    unfold w
    rw [Matrix.mulVec_add, Matrix.mulVec_smul]
    rfl
  refine ⟨w,?_, le_add_of_nonneg_right (mul_nonneg hn hk),?_,j,?_,?_⟩
  · intro i
    rw [eq]
    by_cases hp : 0 < A.mulVec z i
    · have he := (le_div_iff₀ hp).mp (hmin i (mem_filter.mpr ⟨mem_univ _,hp⟩))
      linarith
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hn (le_of_not_gt hp))).trans (hy i)
  · intro i hi
    rw [eq,ht i hi,hi,mul_zero,add_zero]
  · exact fun he => hj'.ne' (ht j he)
  · rw [eq]
    unfold t
    rw [div_mul_cancel₀ _ hj'.ne']
    linarith


theorem vertex_point (A : Matrix U V ℝ) (b : U → ℝ) (k : V) (x : V → ℝ)
    (h : A.mulVec x ≤ b) (hb : ∃ c : ℝ, ∀ y : V → ℝ, A.mulVec y ≤ b → ∀ j, |y j| ≤ c) :
    ∃ y : V → ℝ, A.mulVec y ≤ b ∧ x k ≤ y k ∧
      ∀ z : V → ℝ, (∀ i, A.mulVec y i = b i → A.mulVec z i = 0) → z = 0 := by
  classical
  let active (v : V → ℝ) := univ.filter (fun i => A.mulVec v i = b i)
  let F := (univ : Finset U).powerset.filter fun s =>
    ∃ v : V → ℝ, A.mulVec v ≤ b ∧ x k ≤ v k ∧ s = active v
  have mem (v : V → ℝ) (hv : A.mulVec v ≤ b) (hvk : x k ≤ v k) : active v ∈ F :=
    mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),v,hv,hvk,rfl⟩
  obtain ⟨s,hs,hmax⟩ := exists_max_image F Finset.card ⟨_,mem x h le_rfl⟩
  obtain ⟨y,hy,hyk,rfl⟩ := (mem_filter.mp hs).2
  refine ⟨y,hy,hyk,?_⟩
  have zero_of_pos (z : V → ℝ) (ht : ∀ i, A.mulVec y i = b i → A.mulVec z i = 0)
      (hk : 0 ≤ z k) : z = 0 := by
    by_contra hz
    obtain ⟨w,hw,hwk,hkeep,i,hi,hi'⟩ := pivot k hy hb hz ht hk
    have hsub : active y ⊂ active w := by
      constructor
      · intro j hj
        exact mem_filter.mpr ⟨mem_univ _, hkeep j (mem_filter.mp hj).2⟩
      · intro hback
        exact hi (mem_filter.mp (hback (show i ∈ active w from
          mem_filter.mpr ⟨mem_univ _,hi'⟩))).2
    exact (card_lt_card hsub).not_ge (hmax _ (mem w hw (hyk.trans hwk)))
  intro z ht
  rcases le_total 0 (z k) with hp|hn
  · exact zero_of_pos z ht hp
  apply neg_eq_zero.mp
  apply zero_of_pos (-z) _ (neg_nonneg.mpr hn)
  intro i hi
  rw [Matrix.mulVec_neg, Pi.neg_apply, ht i hi, neg_zero]

/-- Starting at a feasible point, one can choose a basic feasible point
without decreasing any one prescribed objective coordinate. -/
theorem vertex [DecidableEq V] (A : Matrix U V ℝ) (b : U → ℝ) (k : V) (x : V → ℝ)
    (h : A.mulVec x ≤ b) (hb : ∃ c : ℝ, ∀ y : V → ℝ, A.mulVec y ≤ b → ∀ j, |y j| ≤ c) :
    ∃ (y : V → ℝ) (f : V → U), A.mulVec y ≤ b ∧ x k ≤ y k ∧
      (A.submatrix f id).det ≠ 0 ∧ (A.submatrix f id).mulVec y = b ∘ f := by
  obtain ⟨y,hy,hk,hker⟩ := vertex_point A b k x h hb
  obtain ⟨f,hf⟩ := vertex_basis A b y hker
  exact ⟨y,f,hy,hk,hf⟩

#print axioms vertex_point
#print axioms vertex
end Stitch.Bit
