import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Instances.Real.Lemmas

/-!
A finite family of strict linear inequalities can be preserved while
projecting real witnesses onto rational numbers. Equalities and rational
coefficients are preserved by linearity and normalization.
-/
noncomputable section
namespace Stitch.Rational
open Filter Topology

theorem projection (S : Finset ℝ) :
    ∃ f : ℝ →ₗ[ℚ] ℝ, f 1 = 1 ∧ (∀ x, ∃ q : ℚ, f x = (q : ℝ)) ∧
    (∀ x ∈ S, 0 < x → 0 < f x) := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ ℝ
  let a := fun i => (Real.exists_seq_rat_strictMono_tendsto (b i)).choose
  let g := fun n : ℕ => b.constr ℚ (fun i => (a i n : ℝ))
  have bounded (x : ℝ) : Tendsto (fun n => g n x) atTop (𝓝 x) := by
    have h (i) : Tendsto (fun n => (a i n : ℝ)) atTop (𝓝 (b i)) :=
      (Real.exists_seq_rat_strictMono_tendsto (b i)).choose_spec.2.2
    conv_rhs => rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply]
    simp only [g, Module.Basis.constr_apply, Finsupp.sum, Rat.smul_def]
    exact tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul (h i)
  have rat (n : ℕ) (x : ℝ) : ∃ q : ℚ, g n x = (q : ℝ) := by
    refine ⟨(b.repr x).sum (fun i c => c * a i n), ?_⟩
    simp [g, Module.Basis.constr_apply, Finsupp.sum, Rat.smul_def]
  have good : ∀ᶠ n in atTop, ∀ x ∈ S, 0 < x → 0 < g n x := by
    refine (eventually_all_finset S).mpr fun x _ => ?_
    by_cases hx : 0 < x
    · exact ((bounded x).eventually (lt_mem_nhds hx)).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ hp => (hx hp).elim
  obtain ⟨n, hp, hs⟩ := (((bounded 1).eventually (lt_mem_nhds zero_lt_one)).and good).exists
  have hpos : 0 < g n 1 := hp
  obtain ⟨d, hd⟩ := rat n 1
  refine ⟨d⁻¹ • g n, ?_, ?_, ?_⟩
  · rw [LinearMap.smul_apply, Rat.smul_def, Rat.cast_inv, ← hd, inv_mul_cancel₀ hpos.ne']
  · intro x
    obtain ⟨q,hq⟩ := rat n x
    exact ⟨d⁻¹ * q, by rw [LinearMap.smul_apply, Rat.smul_def, Rat.cast_mul, hq]⟩
  · intro x hx h
    rw [LinearMap.smul_apply, Rat.smul_def, Rat.cast_inv, ← hd]
    exact mul_pos (inv_pos.mpr hpos) (hs x hx h)

#print axioms projection
end Stitch.Rational
end
