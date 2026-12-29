import Stitch.Static
import Numeric.Check

/-!
# Integer support certificates interpreted over the reals

The integer checker uses a distinct scale for endpoints, rows, dual
multipliers and objectives. These identities concern exact Lean integers
and do not assume anything about a simplex solver.
-/

noncomputable section
namespace Stitch.IntCert

open MeasureTheory

def endpoint (a : ℤ) : ℝ := (a : ℝ) / Q

def Rows.toReal (s : Rows) : Static.Rows :=
  ⟨s.B / (P : ℝ), s.Z / (P : ℝ), s.bp / (P : ℝ), s.zp / (P : ℝ), s.cap / (P : ℝ)⟩

def Dual.toReal (l : Dual) : Static.Dual :=
  ⟨l.l0 / (LAM : ℝ), l.l1 / (LAM : ℝ), l.l2 / (LAM : ℝ),
    l.l3 / (LAM : ℝ), l.l4 / (LAM : ℝ), l.l5 / (LAM : ℝ)⟩

def V8.toReal (c : V8) : Static.V8 :=
  ⟨c.xj / (UNIT : ℝ), c.yj / (UNIT : ℝ), c.xj' / (UNIT : ℝ), c.yj' / (UNIT : ℝ),
    c.xd / (UNIT : ℝ), c.yd / (UNIT : ℝ), c.xd' / (UNIT : ℝ), c.yd' / (UNIT : ℝ)⟩

theorem unit_pos : (0 : ℝ) < UNIT := by
  norm_num [UNIT, LAM, P, K0, D]

theorem boxRows_real (b₀ b₁ z₀ z₁ : ℤ) :
    (boxRows b₀ b₁ z₀ z₁).toReal =
    Static.boxRows (endpoint b₀) (endpoint b₁) (endpoint z₀) (endpoint z₁) := by
  unfold boxRows Rows.toReal Static.boxRows
  congr 1 <;> norm_num [P, endpoint, Q, Static.R, Static.r] <;> ring

theorem residual_real (s : Rows) (l : Dual) (c : V8) :
    (residual s l c).toReal = Static.residual s.toReal l.toReal c.toReal := by
  unfold residual V8.toReal Static.residual
  congr 1 <;>
    norm_num [Rows.toReal, Dual.toReal, UNIT, LAM, K0, D, P] <;> ring

theorem rhs_real (s : Rows) (l : Dual) :
    (rhs s l : ℝ) / UNIT = Static.rhs s.toReal l.toReal := by
  norm_num [rhs, Static.rhs, Rows.toReal, Dual.toReal, UNIT, LAM, K0, D, P]
  ring

private theorem max_real (a : ℤ) :
    ((max 0 a : ℤ) : ℝ) / UNIT = max 0 ((a : ℝ) / UNIT) := by
  rw [Int.cast_max, Int.cast_zero, ← max_div_div_right unit_pos.le, zero_div]

theorem positiveSum_real (c : V8) :
    (positiveSum c : ℝ) / UNIT = Static.positiveSum c.toReal := by
  simp only [positiveSum, Static.positiveSum, V8.toReal, Int.cast_add, add_div, max_real]

theorem bound_real (s : Rows) (l : Dual) (c : V8) :
    (bound s l c : ℝ) / UNIT = Static.bound s.toReal l.toReal c.toReal := by
  rw [bound, Int.cast_add, add_div, rhs_real, positiveSum_real, residual_real, Static.bound]

theorem validDual_real {l : Dual} (h : validDual l = true) :
    Static.Nonneg l.toReal ∧ (l.toReal.l0 + l.toReal.l1)*3060 ≤ (1000:ℝ)*115 := by
  rw [validDual, decide_eq_true_eq] at h
  obtain ⟨h0, _, h1, _, h2, _, h3, _, h4, _, h5, _, hcap⟩ := h
  have hc : ((l.l0:ℝ) + l.l1)*3060 ≤ 1000*(LAM:ℝ)*115 := by exact_mod_cast hcap
  constructor
  · constructor <;> simp only [Dual.toReal] <;>
      apply div_nonneg _ (by norm_num [LAM, K0, D]) <;> assumption_mod_cast
  · norm_num [Dual.toReal, LAM, K0, D] at hc ⊢
    linarith only [hc]

/-- One accepted multiplier vector certifies a scaled integer support
bound, including the slack charge for a segment of width h. -/
theorem local_certificate {b₀ b₁ z₀ z₁ : ℤ} {b z ρ h : ℝ}
    {x : Static.V8} {l : Dual} (hx : Static.InCube x)
    (lo : endpoint b₀ ≤ b) (hi : b ≤ endpoint b₁)
    (lo' : endpoint z₀ ≤ z) (hi' : z ≤ endpoint z₁)
    (hf : Static.Feasible (Static.pointRows b z) ρ x)
    (hl : validDual l = true) (hρ : 0 ≤ ρ) (hh : 115 ≤ 3060*h) (c : V8) :
    Static.dot c.toReal x ≤ (bound (boxRows b₀ b₁ z₀ z₁) l c : ℝ) / UNIT + 1000*h*ρ := by
  rw [bound_real, boxRows_real]
  exact Static.local_certificate hx lo hi lo' hi' hf (validDual_real hl).1 hρ
    (validDual_real hl).2 hh c.toReal

#print axioms bound_real
#print axioms local_certificate

/-- The three controls in every segment have equal integral weights.
The whole sum is therefore expressed in units of 3 * UNIT. -/
theorem sum_bound_real {ι : Type*} [Fintype ι] (s : Rows)
    (l : ι → Fin 3 → Dual) (c : ι → Fin 3 → V8) :
    ((∑ i, ∑ k, bound s (l i k) (c i k) : ℤ) : ℝ) / (3 * (UNIT : ℝ)) =
    ∑ i, Static.segmentBound s.toReal (fun k => (l i k).toReal)
      (fun k => (c i k).toReal) := by
  rw [Int.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_three, Int.cast_add, Int.cast_add, Static.segmentBound]
  simp only [← bound_real]
  ring

#print axioms sum_bound_real

/-! ## Units of the parameter, kernels and anchor -/

def Param.A (p : Param) : ℝ := p.a / (12 * (P:ℝ))

def Param.toReal (p : Param) : Static.Param :=
  ⟨p.m / (12 * (P:ℝ)), p.c / (12 * (P:ℝ)), p.am / (12 * (P:ℝ)), p.ac / (12 * (P:ℝ))⟩

def Cost.toReal (j : Cost) : Static.Kernel :=
  ⟨j.w / (K0:ℝ), j.S / (K0:ℝ), j.U / (K0:ℝ), j.J / (K0:ℝ), j.F / (K0:ℝ)⟩

theorem objective_real (p : Param) (j d : Cost) :
    (objective p j d).toReal = Static.coeff p.toReal j.toReal d.toReal := by
  unfold objective V8.toReal Static.coeff
  congr 1 <;>
    norm_num [Param.toReal, Cost.toReal, UNIT, LAM, K0, D, P] <;> ring

/-- The real anchor includes the second density's total mass. -/
def anchorFactor (z : ℝ) (dp : ℤ) : ℝ :=
  min 1 (z*(1-2*Static.r)-Static.r) * ((dp:ℝ)/D)

theorem anchorCost_real (z₁ : ℤ) :
    (anchorCost z₁:ℝ) / P = min 1 (endpoint z₁*(1-2*Static.r)-Static.r) := by
  rw [anchorCost, Int.cast_min, ← min_div_div_right (show 0 ≤ (P:ℝ) by norm_num [P])]
  norm_num [P, endpoint, Q, Static.r]
  ring_nf

theorem ceilP_upper (n : ℤ) : (n:ℝ) / P ≤ (ceilP n:ℝ) := by
  apply (div_le_iff₀ (show (0:ℝ) < P by norm_num [P])).mpr
  have h : n ≤ ceilP n * P := by
    unfold ceilP
    rw [neg_mul]
    exact le_neg.mpr (Int.ediv_mul_le (-n) (by norm_num [P]))
  exact_mod_cast h

theorem rounded_anchor (p : Param) (z₁ dp : ℤ) :
    (p.A - p.toReal.am) * anchorFactor (endpoint z₁) dp ≤
      (ceilP (anchorNum p z₁ dp):ℝ) / UNIT := by
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (ceilP_upper _) unit_pos.le)
  rw [anchorFactor, ← anchorCost_real]
  norm_num [anchorNum, Param.A, Param.toReal, UNIT, LAM, K0, D, P]
  ring

theorem initial_real (p : Param) (z₁ dp : ℤ) :
    (initial p z₁ dp:ℝ) / (3 * (UNIT:ℝ)) =
      (ceilP (anchorNum p z₁ dp):ℝ) / UNIT - Static.r*(2 - p.toReal.m + p.A) := by
  norm_num [initial, Static.r, Param.A, Param.toReal, K0, D, UNIT, LAM, P]
  ring

theorem threshold_real : (threshold:ℝ) / (3 * (UNIT:ℝ)) = -(5:ℝ)/1000000 := by
  norm_num [threshold, UNIT, LAM, K0, D, P]

#print axioms objective_real
#print axioms rounded_anchor
#print axioms initial_real
#print axioms threshold_real

/-! ## Acceptance of a complete parameter control -/

def controlTerms (j d : Fin 11 → Fin 3 → Cost) (l : Fin 11 → Fin 3 → Dual) :
    List (Cost × Cost × Dual) :=
  (List.ofFn fun i => List.ofFn fun k => (j i k, d i k, l i k)).flatten

theorem calcControl_spec {p : Param} {s : Rows} {z₁ dp v : ℤ}
    {j d : Fin 11 → Fin 3 → Cost} {l : Fin 11 → Fin 3 → Dual}
    (hc : calcControl p s z₁ dp (controlTerms j d l) = some v) :
    (∀ i k, validDual (l i k) = true) ∧
    v = initial p z₁ dp + ∑ i, ∑ k, bound s (l i k) (objective p (j i k) (d i k)) ∧
    v < threshold := by
  simp only [calcControl, guard] at hc
  split at hc
  case isFalse => contradiction
  split at hc
  case isFalse => contradiction
  rename_i _ hvalid
  split at hc
  case isFalse => contradiction
  rename_i hlt
  change some _ = some v at hc
  replace hc := Option.some.inj hc
  subst v
  refine ⟨?_, ?_, hlt⟩
  · intro i k
    apply (List.all_eq_true.mp hvalid) (j i k, d i k, l i k)
    exact List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, List.mem_ofFn.mpr ⟨k, rfl⟩⟩
  · simp only [controlTerms, List.map_flatten, List.sum_flatten, List.map_ofFn, List.sum_ofFn,
      Function.comp_apply]

#print axioms calcControl_spec

def realKernels (j : Fin 11 → Fin 3 → Cost) (i : Fin 11) (k : Fin 3) : Static.Kernel :=
  (j i k).toReal

theorem calcControl_real {p : Param} {b₀ b₁ z₀ z₁ dp v : ℤ}
    {j d : Fin 11 → Fin 3 → Cost} {l : Fin 11 → Fin 3 → Dual}
    (hc : calcControl p (boxRows b₀ b₁ z₀ z₁) z₁ dp (controlTerms j d l) = some v) :
    (ceilP (anchorNum p z₁ dp):ℝ) / UNIT +
      (∑ i, Static.segmentBound (Static.boxRows (endpoint b₀) (endpoint b₁)
          (endpoint z₀) (endpoint z₁)) (fun k => (l i k).toReal)
        (Static.allCoeffs p.toReal (realKernels j i) (realKernels d i))) -
      Static.r*(2 - p.toReal.m + p.A) < -(5:ℝ)/1000000 := by
  obtain ⟨_, hv, hlt⟩ := calcControl_spec hc
  have h : (v:ℝ) / (3 * (UNIT:ℝ)) < (threshold:ℝ) / (3 * (UNIT:ℝ)) :=
    div_lt_div_of_pos_right (by exact_mod_cast hlt) (mul_pos (by norm_num) unit_pos)
  rw [hv, Int.cast_add, add_div, initial_real, sum_bound_real, boxRows_real, threshold_real] at h
  simp only [objective_real] at h
  rw [add_sub_right_comm]
  exact h

#print axioms calcControl_real

theorem anchorFactor_lower {z : ℝ} {dp : ℤ} (hz : 0 ≤ z) (hdp : 0 ≤ dp ∧ dp ≤ D) :
    -1 ≤ anchorFactor z dp := by
  have h0 : 0 ≤ (dp:ℝ)/D := div_nonneg (by exact_mod_cast hdp.1) (by norm_num [D])
  have h1 : (dp:ℝ)/D ≤ 1 :=
    (div_le_one (show (0:ℝ) < D by norm_num [D])).mpr (by exact_mod_cast hdp.2)
  have hm : -1 ≤ min 1 (z*(1-2*Static.r)-Static.r) :=
    le_min (by norm_num) (by unfold Static.r; linarith only [hz])
  exact (show -1 ≤ -1 * ((dp:ℝ)/D) by linarith only [h1]).trans
    (mul_le_mul_of_nonneg_right hm h0)

/-- The scalar upper bound for a single accepted slope control. The
clipped anchor uses the upper z endpoint, common to all the controls.
The real parameter may differ from the downward-rounded integer parameter
by the certified blossom errors. -/
theorem checked_control {p : Param} {b₀ b₁ z₀ z₁ dp v : ℤ}
    {j d : Fin 11 → Fin 3 → Cost} {l : Fin 11 → Fin 3 → Dual}
    {b z ρ : ℝ} {h : Fin 11 → ℝ} {x : Fin 11 → ℝ → Static.V8} {a : Static.Param}
    (hc : calcControl p (boxRows b₀ b₁ z₀ z₁) z₁ dp (controlTerms j d l) = some v)
    (lo : endpoint b₀ ≤ b) (hi : b ≤ endpoint b₁)
    (lo' : endpoint z₀ ≤ z) (hi' : z ≤ endpoint z₁) (hz : 0 ≤ z)
    (hf : ∀ i u, u ∈ Set.Ioo (0:ℝ) 1 →
      Static.InCube (x i u) ∧ Static.Feasible (Static.pointRows b z) ρ (x i u))
    (hρ : 0 ≤ ρ) (hh : ∀ i, 115 ≤ 3060 * h i) (hsum : ∑ i, h i = 1)
    (ha : Static.Approx a p.toReal)
    (hj : ∀ i k, Static.ValidKernel (realKernels j i k))
    (hd : ∀ i k, Static.ValidKernel (realKernels d i k))
    (hS : ∑ i, Static.pairMean (realKernels j i) (realKernels d i) Static.Kernel.S ≤ 1)
    (hU : ∑ i, Static.pairMean (realKernels j i) (realKernels d i) Static.Kernel.U ≤
      ∑ i, Static.pairMean (realKernels j i) (realKernels d i) Static.Kernel.S)
    (hJ : ∑ i, Static.pairMean (realKernels j i) (realKernels d i) Static.Kernel.J ≤ 1)
    (hF : ∑ i, Static.pairMean (realKernels j i) (realKernels d i) Static.Kernel.F ≤ 1)
    (hdp : 0 ≤ dp ∧ dp ≤ D)
    (hint : ∀ i, IntervalIntegrable
      (Static.payoff (Static.allCoeffs a (realKernels j i) (realKernels d i)) (x i)) volume 0 1) :
    (p.A-a.am)*anchorFactor (endpoint z₁) dp +
    (∑ i, ∫ u in (0:ℝ)..1,
      Static.payoff (Static.allCoeffs a (realKernels j i) (realKernels d i)) (x i) u) -
    Static.r*(2-a.m+p.A) ≤ -(1:ℝ)/1000000 + 1000*ρ := by
  exact Static.checked_control lo hi lo' hi' hf
    (fun i k => validDual_real ((calcControl_spec hc).1 i k))
    hρ hh hsum ha hj hd hS hU hJ hF hint
    (anchorFactor_lower (hz.trans hi') hdp) (rounded_anchor p z₁ dp) (calcControl_real hc)

#print axioms checked_control

/-! ## The actual order of time controls in a leaf -/

/-- The entry of `kernel` for segment i, control k and the chosen location. -/
def segmentCost (g : Array Int) (isJ : Bool) (i : Fin 11) (k : Fin 3) : Cost :=
  let t := times[i.val]?.getD 0
  let t' := times[i.val+1]?.getD 0
  let off := if isJ then 0 else 22
  let left (n : Nat) := g[off+n]?.getD 0
  let right (n : Nat) := g[off+11+n]?.getD 0
  let p := ((List.range i.val).map fun n => left n + right n).sum
  cost t (t'-t) p (left i.val) (right i.val) isJ k.val

def segmentDual (l : ℕ → Dual) (i : Fin 11) (k : Fin 3) : Dual := l (3*i.val+k.val)

set_option maxHeartbeats 1000000 in
/-- The lists are definitionally equal, including the order of the 33 duals. -/
theorem kernel_terms (g : Array Int) (l : ℕ → Dual) :
    ((kernel g).zipIdx.map fun ((j,d),t) => (j,d,l t)) =
      controlTerms (segmentCost g true) (segmentCost g false) (segmentDual l) := by
  rfl

theorem dMass_bounds {g : Array Int} (hg : validMass g = true) :
    0 ≤ dMass g ∧ dMass g ≤ D := by
  simp only [validMass, Bool.and_eq_true, beq_iff_eq, ← Array.all_toList,
    List.all_eq_true, decide_eq_true_eq] at hg
  have h₁ : 0 ≤ (g.toList.take 22).sum :=
    List.sum_nonneg fun _ ha => hg.1.2 _ (List.mem_of_mem_take ha)
  have h₂ : 0 ≤ (g.toList.drop 22).sum :=
    List.sum_nonneg fun _ ha => hg.1.2 _ (List.mem_of_mem_drop ha)
  refine ⟨h₂, ?_⟩
  rw [← hg.2, ← List.sum_take_add_sum_drop g.toList 22]
  exact le_add_of_nonneg_left h₁

#print axioms kernel_terms
#print axioms dMass_bounds

end Stitch.IntCert
end

