import Packed.Base
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Group.Abs

/-! Per-lane integer bounds. A 45-bit nonnegative multiplier is
admissible. The residuals fit inside the signed lane, and all 33 bounds
can be summed without wrapping a positive upper bound. -/
namespace Stitch.Packed
open IntCert

def goodParam (p : Param) : Bool :=
  decide (|p.a| ≤ 10^15 ∧ |p.m| ≤ 10^15 ∧ |p.c| ≤ 10^15 ∧
    |p.am| ≤ 10^15 ∧ |p.ac| ≤ 10^15)

def goodRows (s : Rows) : Bool :=
  decide (|s.B| ≤ 10^15 ∧ |s.Z| ≤ 10^15 ∧ |s.bp| ≤ 10^15 ∧
    |s.zp| ≤ 10^15 ∧ |s.cap| ≤ 10^15)

def goodCost (c : Cost) : Bool :=
  decide (|c.w| ≤ 10^15 ∧ |c.S| ≤ 10^15 ∧ |c.U| ≤ 10^15 ∧
    |c.J| ≤ 10^15 ∧ |c.F| ≤ 10^15)

def fits (l : Dual) : Prop :=
  (0 ≤ l.l0 ∧ l.l0 < 2^45) ∧ (0 ≤ l.l1 ∧ l.l1 < 2^45) ∧
  (0 ≤ l.l2 ∧ l.l2 < 2^45) ∧ (0 ≤ l.l3 ∧ l.l3 < 2^45) ∧
  (0 ≤ l.l4 ∧ l.l4 < 2^45) ∧ (0 ≤ l.l5 ∧ l.l5 < 2^45)

def inside (x : Int) := -(H:Int) ≤ x ∧ x < (H:Int)

theorem dual_ok {l : Dual} (h : fits l) : validDual l = true := by
  unfold fits at h
  rw [validDual, decide_eq_true_eq]
  norm_num [LAM, K0, D]
  omega

private theorem product {x y : Int} (hx : |x| ≤ 10^15) (hy : |y| ≤ 10^15) :
    -(10:Int)^30 ≤ x*y ∧ x*y ≤ 10^30 := by
  rw [← abs_le, abs_mul]
  exact (mul_le_mul hx hy (abs_nonneg y) (by norm_num)).trans (by norm_num)

private theorem fitAbs {x : Int} (hx : 0 ≤ x ∧ x < 2^45) : |x| ≤ 10^15 := by
  rw [abs_le]
  omega

private theorem lane {x : Int} (hx : -(10:Int)^32 ≤ x ∧ x ≤ 10^32) :
    inside x ∧ max 0 x ≤ 10^32 := by
  norm_num [inside, H]
  omega

set_option maxHeartbeats 1500000 in
theorem residual_bounds {p : Param} {s : Rows} {j d : Cost} {l : Dual}
    (hp : goodParam p = true) (hs : goodRows s = true)
    (hj : goodCost j = true) (hd : goodCost d = true) (hl : fits l) :
    let v := residual s l (objective p j d)
    inside v.xj ∧ inside v.yj ∧ inside v.xj' ∧ inside v.yj' ∧
    inside v.xd ∧ inside v.yd ∧ inside v.xd' ∧ inside v.yd' ∧
    bound s l (objective p j d) ≤ (2:Int)^120 := by
  rw [goodParam, decide_eq_true_eq] at hp
  rw [goodRows, decide_eq_true_eq] at hs
  rw [goodCost, decide_eq_true_eq] at hj hd
  obtain ⟨_, hm, hc, ham, hac⟩ := hp
  obtain ⟨hB, hZ, hbp, hzp, hcap⟩ := hs
  obtain ⟨jw, jS, jU, jJ, jF⟩ := hj
  obtain ⟨dw, dS, dU, dJ, dF⟩ := hd
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hl
  have hP : |P| ≤ 10^15 := by norm_num [P]
  have h12 : |12*P| ≤ 10^15 := by norm_num [P]
  let v := residual s l (objective p j d)
  have xj : inside v.xj ∧ max 0 v.xj ≤ 10^32 := by
    apply lane
    dsimp only [v, residual, objective]
    have a := product h12 jw
    have b := product hm jS
    have c := product hc jU
    have e := product (fitAbs h0) hP
    have f := product (fitAbs h2) hZ
    omega
  have yj : inside v.yj ∧ max 0 v.yj ≤ 10^32 := by
    apply lane
    dsimp only [v, residual, objective]
    rw [mul_sub, mul_sub]
    have a := product ham jJ
    have b := product ham jS
    have c := product hac jF
    have e := product hac jU
    have f := product (fitAbs h0) hB
    have g := product (fitAbs h2) hP
    omega
  have xj' : inside v.xj' ∧ max 0 v.xj' ≤ 10^32 := by
    apply lane
    dsimp only [v, residual, objective]
    rw [sub_mul]
    have a := product hc jU
    have b := product (fitAbs h0) hP
    have c := product (fitAbs h4) hP
    have e := product (fitAbs h3) hZ
    omega
  have yj' : inside v.yj' ∧ max 0 v.yj' ≤ 10^32 := by
    apply lane
    dsimp only [v, residual, objective]
    rw [mul_sub, add_mul]
    have a := product hac jF
    have b := product hac jU
    have c := product (fitAbs h3) hP
    have e := product (fitAbs h4) hP
    omega
  have xd : inside v.xd ∧ max 0 v.xd ≤ 10^32 := by
    apply lane
    dsimp only [v, residual, objective]
    have a := product h12 dw
    have b := product hm dS
    have c := product hc dU
    have e := product (fitAbs h1) hP
    omega
  have yd : inside v.yd ∧ max 0 v.yd ≤ 10^32 := by
    apply lane
    dsimp only [v, residual, objective]
    rw [mul_sub, mul_sub]
    have a := product ham dJ
    have b := product ham dS
    have c := product hac dF
    have e := product hac dU
    have f := product (fitAbs h2) hP
    have g := product (fitAbs h1) hB
    omega
  have xd' : inside v.xd' ∧ max 0 v.xd' ≤ 10^32 := by
    apply lane
    dsimp only [v, residual, objective]
    rw [sub_mul]
    have a := product hc dU
    have b := product (fitAbs h1) hP
    have c := product (fitAbs h5) hP
    omega
  have yd' : inside v.yd' ∧ max 0 v.yd' ≤ 10^32 := by
    apply lane
    dsimp only [v, residual, objective]
    rw [mul_sub, sub_mul]
    have a := product hac dF
    have b := product hac dU
    have c := product (fitAbs h3) hP
    have e := product (fitAbs h5) hP
    omega
  refine ⟨xj.1,yj.1,xj'.1,yj'.1,xd.1,yd.1,xd'.1,yd'.1,?_⟩
  change rhs s l + positiveSum v ≤ _
  unfold rhs positiveSum
  simp only [add_mul]
  have a := product (fitAbs h0) hbp
  have b := product (fitAbs h1) hbp
  have c := product (fitAbs h2) hzp
  have e := product (fitAbs h3) hzp
  have f := product (fitAbs h4) hcap
  have g := product (fitAbs h5) hcap
  omega

#print axioms residual_bounds
#print axioms dual_ok
end Stitch.Packed
