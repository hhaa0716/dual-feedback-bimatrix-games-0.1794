import Stitch.QBase
import Stitch.Application

/-! Preserve each of the finite LP slacks during rational projection.
A zero slack stays exactly zero. The same map can be used on both
coordinates of a piecewise affine fixed point. -/
namespace Stitch.Rational
open Interpolation Application

variable {I J : Type} [Fintype I] [Fintype J]

theorem project_mean {f : ℝ →ₗ[ℚ] ℝ} {p u : Prob I}
    (hu : ∀ i, u.w i = f (p.w i)) {g : I → ℝ} (hg : ∀ i, Q (g i)) :
    mean u g = f (mean p g) := by
  rw [mean, mean, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨a,h⟩ := hg i
  rw [hu, h, mul_comm (p.w i), mul_comm (f (p.w i)), ← Rat.smul_def, ← Rat.smul_def,
    map_smul]

theorem project_slacks (p : Prob I) (S : Finset ℝ) :
    ∃ (f : ℝ →ₗ[ℚ] ℝ) (u : Prob I), QProb u ∧ (∀ x, Q x → f x = x) ∧
    (∀ i, u.w i = f (p.w i)) ∧ (∀ x ∈ S, 0 < x → 0 < f x) := by
  classical
  obtain ⟨f, hf, hr, hp⟩ := projection (S ∪ Finset.univ.image p.w)
  have nn (i : I) : 0 ≤ f (p.w i) := by
    rcases (p.nonneg i).eq_or_lt with h | h
    · rw [← h, map_zero]
    exact (hp _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))) h).le
  have mass : ∑ i, f (p.w i) = 1 := by rw [← map_sum, p.mass, hf]
  refine ⟨f, ⟨_,nn,mass⟩, fun i => hr _, ?_, fun _ => rfl,
    fun x hx => hp x (Finset.mem_union_left _ hx)⟩
  rintro _ ⟨q,rfl⟩
  have h := f.map_smul q (1 : ℝ)
  simpa only [Rat.smul_def, mul_one, hf] using h

theorem project_prob (p : Prob I) :
    ∃ (f : ℝ →ₗ[ℚ] ℝ) (u : Prob I), QProb u ∧ (∀ x, Q x → f x = x) ∧
    (∀ i, u.w i = f (p.w i)) := by
  obtain ⟨f,u,h,h',he,_⟩ := project_slacks p ∅
  exact ⟨f,u,h,h',he⟩

theorem q_minimax [Nonempty I] [Nonempty J] {F : I → J → ℝ} (h : QMat F) :
    (∃ y : Game.Dist J, QDist y ∧ ∀ i, Game.avg y (F i) ≤ Game.r) ∨
    ∃ p : Game.Dist I, QDist p ∧ ∀ j, Game.r < Game.avg p (fun i => F i j) := by
  classical
  rcases Game.finite_minimax I J F with ⟨y,hy⟩ | ⟨p,hp⟩
  · let d i := Game.r - Game.avg y (F i)
    obtain ⟨f,u,hu,hf,he,hs⟩ := project_slacks (prob y) (Finset.univ.image d)
    refine Or.inl ⟨asDist u, hu, fun i => ?_⟩
    have hd : 0 ≤ f (d i) := by
      rcases (sub_nonneg.mpr (hy i)).eq_or_lt with h0 | h0
      · rw [show d i = 0 from h0.symm, map_zero]
      exact (hs _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)) h0).le
    change mean u (F i) ≤ Game.r
    rw [project_mean he (h i)]
    unfold d at hd
    rw [map_sub, hf _ q_r] at hd
    exact sub_nonneg.mp hd
  · let d j := Game.avg p (fun i => F i j) - Game.r
    obtain ⟨f,u,hu,hf,he,hs⟩ := project_slacks (prob p) (Finset.univ.image d)
    refine Or.inr ⟨asDist u, hu, fun j => ?_⟩
    have hd := hs (d j) (Finset.mem_image_of_mem _ (Finset.mem_univ j)) (sub_pos.mpr (hp j))
    change Game.r < mean u (fun i => F i j)
    rw [project_mean he (g := fun i => F i j) (fun i => h i j)]
    unfold d at hd
    rw [map_sub, hf _ q_r] at hd
    exact sub_pos.mp hd

#print axioms q_minimax
#print axioms project_prob
end Stitch.Rational
