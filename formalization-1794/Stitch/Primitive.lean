import Stitch.Static
import Stitch.Matching

/-!
# Exact Bernstein weights for the cells within one affine segment

The payoff is constant on a fine cell, but may change between cells.
The three control vectors are fixed on the coarse segment. Their weights
are differences of cubic primitives evaluated at local coordinates.
-/

namespace Stitch.Primitive
open Static Matching
noncomputable section

/-- Primitives of the three quadratic Bernstein basis functions, zero at 0. -/
def ant (k : Fin 3) (t : ℝ) :=
  if k = 0 then (1-(1-t)^3)/3 else if k = 1 then t^2-2*t^3/3 else t^3/3

def weight (k : Fin 3) (v w : ℝ) := ant k w - ant k v
def cum (p l u v : ℝ) := p + 2*l*v + (u-l)*v^2
def param (a m θ : ℝ) : Static.Param := ⟨m, m*θ, a*m, a*(m*θ)⟩

/-- The middle primitive has a difference divisible by w−v, with
a nonnegative factor on the whole unit square. -/
theorem ant_mono (k : Fin 3) {v w : ℝ} (hv : 0 ≤ v) (hle : v ≤ w) (hw : w ≤ 1) :
    ant k v ≤ ant k w := by
  have hv' := sub_nonneg.mpr (hle.trans hw)
  have hw' := sub_nonneg.mpr hw
  have hw₀ := hv.trans hle
  by_cases h0 : k = 0
  · simp only [ant, h0, ↓reduceIte]
    exact div_le_div_of_nonneg_right
      (sub_le_sub_left (pow_le_pow_left₀ hw' (sub_le_sub_left hle 1) 3) 1) (by norm_num)
  by_cases h1 : k = 1
  · simp only [ant, if_neg h0, if_pos h1]
    apply sub_nonneg.mp
    have e : w^2-2*w^3/3 - (v^2-2*v^3/3) =
        (w-v) * (2*(v*(1-v)+w*(1-w)) + (v*(1-w)+w*(1-v))) / 3 := by ring
    rw [e]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hle)
      (add_nonneg (mul_nonneg (by norm_num) (add_nonneg (mul_nonneg hv hv')
        (mul_nonneg hw₀ hw'))) (add_nonneg (mul_nonneg hv hw')
          (mul_nonneg hw₀ hv')))) (by norm_num)
  · simp only [ant, h0, h1, ↓reduceIte]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hv hle 3) (by norm_num)

theorem nonneg (k : Fin 3) {v w : ℝ} (hv : 0 ≤ v) (hle : v ≤ w) (hw : w ≤ 1) :
    0 ≤ weight k v w :=
  sub_nonneg.mpr (ant_mono k hv hle hw)

theorem unit (k : Fin 3) : weight k 0 1 = 1/3 := by
  unfold weight ant
  split_ifs <;> norm_num

theorem sum_weight (v w : ℝ) : (∑ k : Fin 3, weight k v w) = w-v := by
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp [Fin.sum_univ_three, weight, ant, h20, h21]
  ring

/-- The total weight of one control is determined by the two outside
endpoints, even if the subdivision is nonuniform. -/
theorem telescope (k : Fin 3) (v : ℕ → ℝ) {i j : ℕ} (hij : i ≤ j) :
    (∑ t ∈ Finset.Ico i j, weight k (v t) (v (t+1))) = weight k (v i) (v j) :=
  Finset.sum_Ico_sub (fun t => ant k (v t)) hij

theorem telescope_unit (k : Fin 3) (v : ℕ → ℝ) {i j : ℕ}
    (hij : i ≤ j) (hi : v i = 0) (hj : v j = 1) :
    (∑ t ∈ Finset.Ico i j, weight k (v t) (v (t+1))) = 1/3 := by
  rw [telescope k v hij, hi, hj, unit]

/-- Combine all five coordinates with the same cell weights. -/
def weighted (v w : ℝ) (c : Fin 3 → Kernel) : Kernel :=
  ⟨∑ k, weight k v w * (c k).W, ∑ k, weight k v w * (c k).S,
   ∑ k, weight k v w * (c k).U, ∑ k, weight k v w * (c k).J,
   ∑ k, weight k v w * (c k).F⟩

set_option maxHeartbeats 800000 in
theorem objective_weighted (v w : ℝ) (c : Fin 3 → Kernel) (P : Param) (X Y X' Y' : ℝ) :
    objective P (weighted v w c) X Y X' Y' =
    ∑ k, weight k v w * objective P (c k) X Y X' Y' := by
  simp only [weighted, objective, Fin.sum_univ_three]
  ring

set_option maxHeartbeats 1200000 in
/-- W integrates to the increment of G. The S coordinate integrates to
the increment of tG, including the prefix mass from earlier segments. -/
theorem weighted_controls (fast : Bool) (J x h p l u v w : ℝ) :
    weighted v w (controls fast J x h p l u) =
      mkKernel fast (J*(w-v)) (cum p l u w - cum p l u v)
        ((x+h*w)*cum p l u w - (x+h*v)*cum p l u v) := by
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  cases fast <;> ext <;>
    simp [weighted, controls, mkKernel, Fin.sum_univ_three, weight, ant, cum, h20, h21] <;> ring

set_option maxHeartbeats 800000 in
/-- A fine cell contained in one branch of the short-window mask.
Either branch is valid at the common endpoint 7/12. -/
theorem difference (fast : Bool) (x h p l u v w a m θ ι X Y X' Y' : ℝ)
    (hv : min (x+h*v) (7/12) = if fast then x+h*v else 7/12)
    (hw : min (x+h*w) (7/12) = if fast then x+h*w else 7/12) :
    Matching.endpoints a m ι X Y (X'-X) (Y'-Y) (x+h*v) (x+h*w)
      (cum p l u v) (cum p l u w) (θ * min (x+h*v) (7/12)) (θ * min (x+h*w) (7/12)) =
    ∑ k : Fin 3, weight k v w * Static.objective (param a m θ)
      (Static.controls fast (h*ι) x h p l u k) X Y X' Y' := by
  rw [hv, hw, ← objective_weighted, weighted_controls]
  cases fast <;> simp [endpoints, objective, mkKernel, param] <;> ring

#print axioms nonneg
#print axioms unit
#print axioms sum_weight
#print axioms telescope_unit
#print axioms difference

end
end Stitch.Primitive

