import Stitch.IntKernel
import Stitch.Valid

/-!
# An accepted parameter control bounds the finite score

Each of the 33 control positions may use a distinct feasible payoff vector.
The estimate therefore applies before any averaging of a payoff path.
-/

noncomputable section
namespace Stitch.IntCert

private theorem rho_nonneg : 0 ≤ Endgame.ρ := by
  norm_num [Endgame.ρ, Selection.ε, Selection.η]

private theorem score_segment {s : Static.Rows} {j d : Fin 3 → Static.Kernel}
    {l : Fin 3 → Static.Dual} {y : Fin 3 → Static.V8} {a b : Static.Param} {h : ℝ}
    (hy : ∀ k, Static.InCube (y k) ∧ Static.Feasible s Endgame.ρ (y k))
    (hl : ∀ k, Static.Nonneg (l k) ∧ ((l k).l0 + (l k).l1)*3060 ≤ 1000*115)
    (hh : 115 ≤ 3060 * h)
    (ha : Static.Approx a b)
    (hj : ∀ k, Static.ValidKernel (j k)) (hd : ∀ k, Static.ValidKernel (d k)) :
    (∑ k, Static.dot (Static.coeff a (j k) (d k)) (y k) / 3) ≤
      Static.segmentBound s l (Static.allCoeffs b j d) +
      Static.pairMean j d Static.allowance + 1000*h*Endgame.ρ := by
  have per (k : Fin 3) :
      Static.dot (Static.coeff a (j k) (d k)) (y k) ≤
      Static.bound s (l k) (Static.coeff b (j k) (d k)) + 1000*h*Endgame.ρ +
        (Static.allowance (j k) + Static.allowance (d k)) := by
    obtain ⟨hx, hf⟩ := hy k
    have ej := Static.cost_error ha hx.xj hx.yj hx.xj' hx.yj'
      (hj k).U (hj k).S (hj k).J (hj k).F
    have ed := Static.cost_error ha hx.xd hx.yd hx.xd' hx.yd'
      (hd k).U (hd k).S (hd k).J (hd k).F
    have slack : ((l k).l0 + (l k).l1)*Endgame.ρ ≤ 1000*h*Endgame.ρ :=
      mul_le_mul_of_nonneg_right (by linarith only [(hl k).2, hh]) rho_nonneg
    have H := (Static.support_dual hx hf (hl k).1
      (Static.coeff b (j k) (d k))).trans (add_le_add le_rfl slack)
    refine le_trans ?_ (add_le_add H le_rfl)
    rw [Static.coeff_identity, Static.coeff_identity]
    linarith only [ej, ed]
  rw [Fin.sum_univ_three]
  unfold Static.segmentBound Static.allCoeffs Static.pairMean
  linarith only [per 0, per 1, per 2]


private theorem aggregate {B : Cover.Box} {j d : Partition.Mass}
    {l : Partition.Seg → Fin 3 → Static.Dual} {a b : Static.Param} {A anchor : ℝ}
    {y : Partition.Seg → Fin 3 → Static.V8}
    (hy : ∀ i k, Static.InCube (y i k) ∧
      Static.Feasible (Envelope.rows B) Endgame.ρ (y i k))
    (ha : Static.Approx a b) (hm : Envelope.normalized j d)
    (hl : ∀ i k, Static.Nonneg (l i k) ∧ ((l i k).l0 + (l i k).l1)*3060 ≤ 1000*115)
    (hK : -1 ≤ Endgame.cap B.z₁ * d.total)
    (hanchor : (A-b.am)*(Endgame.cap B.z₁ * d.total) ≤ anchor)
    (passed : anchor + (∑ i, Static.segmentBound (Envelope.rows B) (l i)
      (Static.allCoeffs b (Envelope.kernels j 1 i) (Envelope.kernels d 0 i))) -
      Static.r*(2-b.m+A) < -(5:ℝ)/1000000) :
    Envelope.score j d y B.z₁ A a ≤ Envelope.limit := by
  obtain ⟨hj, hd, hS, hU, hJ, hF⟩ := Envelope.valid_kernels hm
  have H := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    score_segment (hy i) (hl i) (Envelope.h_lower i) ha (hj i) (hd i))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, Envelope.h_total, mul_one] at H
  unfold Envelope.score Envelope.control Envelope.limit
  rw [ha.m]
  linarith only [H, Static.margin (ρ := Endgame.ρ) passed,
    Static.anchor_error (A := A) ha hK, hanchor, Static.allowance_sum hS hU hJ hF]

private theorem endpoint_value (n : ℕ) : endpoint n = Cover.value n := by
  norm_num [endpoint, Cover.value, Q]

/-- The integer support test of the checker proves a scalar bound
simultaneously for every array of 33 feasible payoff vectors. Only the
parameter approximation remains to be supplied by the slope calculation. -/
theorem score_bound {B : Cover.Box} {g : Array Int} {p : Param} {a : Static.Param}
    {l : ℕ → Dual} {v : ℤ} (hg : validMass g = true)
    (hc : calcControl p (rows B) B.z1 (dMass g)
      ((kernel g).zipIdx.map fun ((j,d),t) => (j,d,l t)) = some v)
    (ha : Static.Approx a p.toReal) :
    ∀ y : Partition.Seg → Fin 3 → Static.V8,
      (∀ i k, Static.InCube (y i k) ∧ Static.Feasible (Envelope.rows B) Endgame.ρ (y i k)) →
      Envelope.score (decodeMass g true) (decodeMass g false) y B.z₁ p.A a ≤ Envelope.limit := by
  intro y hy
  rw [kernel_terms, rows] at hc
  have passed := calcControl_real hc
  rw [segmentCost_real, segmentCost_real, endpoint_value, endpoint_value,
    endpoint_value, endpoint_value] at passed
  have hz : 0 ≤ endpoint B.z1 := by
    rw [endpoint_value, Cover.value]
    positivity
  have hk := anchorFactor_lower hz (dMass_bounds hg)
  have hr := rounded_anchor p B.z1 (dMass g)
  rw [anchorFactor, dMass_real hg, endpoint_value] at hk hr
  exact aggregate hy ha (normalized_real hg)
    (fun i k => validDual_real ((calcControl_spec hc).1 i k)) hk hr passed

#print axioms score_bound

end Stitch.IntCert
end

