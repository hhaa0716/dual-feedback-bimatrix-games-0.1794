import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Static part of the 897/5000 certificate

All numbers below denote exact reals. Coordinates agree with the eight
entries of `c` and the six entries of `d` in `verify.cpp`'s `calc`.
No assumptions on optimality or on the LP solver are needed.
-/

noncomputable section
namespace Stitch.Static

def r : ℝ := 897 / 5000
def R : ℝ := 1 - r
def q : ℝ := r / R

structure V8 where
  xj : ℝ
  yj : ℝ
  xj' : ℝ
  yj' : ℝ
  xd : ℝ
  yd : ℝ
  xd' : ℝ
  yd' : ℝ

def I (t : ℝ) : Prop := 0 ≤ t ∧ t ≤ 1

structure InCube (x : V8) : Prop where
  xj : I x.xj
  yj : I x.yj
  xj' : I x.xj'
  yj' : I x.yj'
  xd : I x.xd
  yd : I x.yd
  xd' : I x.xd'
  yd' : I x.yd'

structure Rows where
  B : ℝ
  Z : ℝ
  bp : ℝ
  zp : ℝ
  cap : ℝ

structure Feasible (s : Rows) (ρ : ℝ) (x : V8) : Prop where
  bj : x.xj + s.B * x.yj - x.xj' ≤ s.bp + ρ
  bd : x.xd + s.B * x.yd - x.xd' ≤ s.bp + ρ
  zj : x.yj + s.Z * x.xj - x.yd ≤ s.zp
  zj' : x.yj' + s.Z * x.xj' - x.yd' ≤ s.zp
  cj : x.xj' + x.yj' ≤ s.cap
  cd : x.xd' + x.yd' ≤ s.cap

/-- The pointwise constraints (4) of dynamic.md. -/
def pointRows (b z : ℝ) : Rows := ⟨b, z, R * b - r, R * z - r, 2 - q⟩

/-- The six fixed rows (C) of static.md, with the outer endpoint 0.218. -/
def boxRows (b₀ b₁ z₀ z₁ : ℝ) : Rows :=
  ⟨R * b₁ + r * b₀, R * z₁ + r * z₀, R * b₁ - r, R * z₁ - r, 2 - 218/1000⟩

theorem outer_domain : (218:ℝ)/1000 ≤ q ∧ 1/q ≤ (46:ℝ)/10 := by
  norm_num [q, R, r]

theorem slope_envelope {a₀ a a₁ t : ℝ} (lo : a₀ ≤ a) (hi : a ≤ a₁) (ht : I t) :
    (R * a₁ + r * a₀) * t - R * a₁ ≤ a * t - R * a := by
  unfold R r
  linarith only [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr ht.2),
    mul_nonneg (sub_nonneg.mpr lo) ht.1]

theorem relax {b₀ b b₁ z₀ z z₁ ρ : ℝ} {x : V8} (hx : InCube x)
    (lo : b₀ ≤ b) (hi : b ≤ b₁) (lo' : z₀ ≤ z) (hi' : z ≤ z₁)
    (h : Feasible (pointRows b z) ρ x) : Feasible (boxRows b₀ b₁ z₀ z₁) ρ x := by
  rcases h with ⟨bj, bd, zj, zj', cj, cd⟩
  simp only [pointRows] at bj bd zj zj' cj cd
  constructor <;> simp only [boxRows]
  · linarith only [bj, slope_envelope lo hi hx.yj]
  · linarith only [bd, slope_envelope lo hi hx.yd]
  · linarith only [zj, slope_envelope lo' hi' hx.xj]
  · linarith only [zj', slope_envelope lo' hi' hx.xj']
  · linarith only [cj, outer_domain.1]
  · linarith only [cd, outer_domain.1]

/-- Replacing z by z₁ in the anchor is safe for a nonnegative mass factor. -/
theorem anchor_envelope {z z₁ a : ℝ} (hz : z ≤ z₁) (ha : 0 ≤ a) :
    a * min 1 (z * (1 - 2*r) - r) ≤ a * min 1 (z₁ * (1 - 2*r) - r) := by
  apply mul_le_mul_of_nonneg_left _ ha
  apply min_le_min le_rfl
  unfold r
  linarith only [hz]

def dot (c x : V8) : ℝ :=
  c.xj*x.xj + c.yj*x.yj + c.xj'*x.xj' + c.yj'*x.yj' +
  c.xd*x.xd + c.yd*x.yd + c.xd'*x.xd' + c.yd'*x.yd'

def positiveSum (c : V8) : ℝ :=
  max 0 c.xj + max 0 c.yj + max 0 c.xj' + max 0 c.yj' +
  max 0 c.xd + max 0 c.yd + max 0 c.xd' + max 0 c.yd'

theorem one_coordinate {t : ℝ} (ht : I t) (c : ℝ) : c*t ≤ max 0 c := by
  rcases le_total c 0 with h | h
  · exact (mul_nonpos_of_nonpos_of_nonneg h ht.1).trans (le_max_left _ _)
  · exact (mul_le_of_le_one_right h ht.2).trans (le_max_right _ _)

theorem cube_support {x : V8} (hx : InCube x) (c : V8) : dot c x ≤ positiveSum c := by
  unfold dot positiveSum
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add (one_coordinate hx.xj _) (one_coordinate hx.yj _))
    (one_coordinate hx.xj' _)) (one_coordinate hx.yj' _)) (one_coordinate hx.xd _))
    (one_coordinate hx.yd _)) (one_coordinate hx.xd' _)) (one_coordinate hx.yd' _)

#print axioms relax
#print axioms anchor_envelope
#print axioms cube_support

/-- Multipliers for the two b rows, two z rows and two payoff caps, in order. -/
structure Dual where
  l0 : ℝ
  l1 : ℝ
  l2 : ℝ
  l3 : ℝ
  l4 : ℝ
  l5 : ℝ

structure Nonneg (l : Dual) : Prop where
  l0 : 0 ≤ l.l0
  l1 : 0 ≤ l.l1
  l2 : 0 ≤ l.l2
  l3 : 0 ≤ l.l3
  l4 : 0 ≤ l.l4
  l5 : 0 ≤ l.l5

/-- c − Mᵀl, expanded in exactly the order of the eight updates in calc. -/
def residual (s : Rows) (l : Dual) (c : V8) : V8 :=
  ⟨c.xj - (l.l0 + l.l2*s.Z),
   c.yj - (l.l0*s.B + l.l2),
   c.xj' + (l.l0 - l.l4) - l.l3*s.Z,
   c.yj' - (l.l3 + l.l4),
   c.xd - l.l1,
   c.yd + l.l2 - l.l1*s.B,
   c.xd' + (l.l1 - l.l5),
   c.yd' + (l.l3 - l.l5)⟩

def weightedRows (s : Rows) (l : Dual) (x : V8) : ℝ :=
  l.l0*(x.xj + s.B*x.yj - x.xj') +
  l.l1*(x.xd + s.B*x.yd - x.xd') +
  l.l2*(x.yj + s.Z*x.xj - x.yd) +
  l.l3*(x.yj' + s.Z*x.xj' - x.yd') +
  l.l4*(x.xj' + x.yj') + l.l5*(x.xd' + x.yd')

def rhs (s : Rows) (l : Dual) : ℝ :=
  (l.l0 + l.l1)*s.bp + (l.l2 + l.l3)*s.zp + (l.l4 + l.l5)*s.cap

def bound (s : Rows) (l : Dual) (c : V8) : ℝ :=
  rhs s l + positiveSum (residual s l c)

set_option maxHeartbeats 800000 in
theorem decompose (s : Rows) (l : Dual) (c x : V8) :
    dot c x = weightedRows s l x + dot (residual s l c) x := by
  simp only [weightedRows, dot, residual]
  ring

theorem weighted_le {s : Rows} {l : Dual} {ρ : ℝ} {x : V8}
    (hf : Feasible s ρ x) (hl : Nonneg l) :
    weightedRows s l x ≤ rhs s l + (l.l0 + l.l1)*ρ := by
  refine le_trans (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hf.bj hl.l0) (mul_le_mul_of_nonneg_left hf.bd hl.l1))
    (mul_le_mul_of_nonneg_left hf.zj hl.l2)) (mul_le_mul_of_nonneg_left hf.zj' hl.l3))
    (mul_le_mul_of_nonneg_left hf.cj hl.l4)) (mul_le_mul_of_nonneg_left hf.cd hl.l5)) ?_
  unfold rhs
  exact le_of_eq (by ring)

/-- (U) for the actual six rows, valid even for a negative right hand side. -/
theorem support_dual {s : Rows} {l : Dual} {ρ : ℝ} {x : V8}
    (hx : InCube x) (hf : Feasible s ρ x) (hl : Nonneg l) (c : V8) :
    dot c x ≤ bound s l c + (l.l0 + l.l1)*ρ := by
  rw [decompose s l, bound, add_right_comm (rhs s l)]
  exact add_le_add (weighted_le hf hl) (cube_support hx _)

/-- From dynamic (4) to a certified bound for one time control coefficient.
The lower bound on the segment length and the multiplier cap are precisely
the two checks in check_data and calc, in real units. -/
theorem local_certificate {b₀ b b₁ z₀ z z₁ ρ h : ℝ} {x : V8} {l : Dual}
    (hx : InCube x) (lo : b₀ ≤ b) (hi : b ≤ b₁) (lo' : z₀ ≤ z) (hi' : z ≤ z₁)
    (hf : Feasible (pointRows b z) ρ x) (hl : Nonneg l) (hρ : 0 ≤ ρ)
    (hcap : (l.l0 + l.l1)*3060 ≤ 1000*115) (hh : 115 ≤ 3060*h) (c : V8) :
    dot c x ≤ bound (boxRows b₀ b₁ z₀ z₁) l c + 1000*h*ρ := by
  refine (support_dual hx (relax hx lo hi lo' hi' hf) hl c).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith only [hcap, hh]) hρ)

#print axioms support_dual
#print axioms local_certificate


open MeasureTheory

def bern (u a b c : ℝ) : ℝ := (1-u)^2*a + (2*u*(1-u))*b + u^2*c

theorem bern_integral (a b c : ℝ) :
    (∫ u in (0:ℝ)..1, bern u a b c) = (a+b+c)/3 := by
  have e : (fun u => bern u a b c) =
      fun u => a + (2*b-2*a)*u + (a-2*b+c)*u^2 := by
    funext u
    unfold bern
    ring
  have h0 : IntervalIntegrable (fun _ : ℝ => a) volume 0 1 :=
    continuous_const.intervalIntegrable _ _
  have h1 : IntervalIntegrable (fun u : ℝ => (2*b-2*a)*u) volume 0 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun u : ℝ => (a-2*b+c)*u^2) volume 0 1 :=
    (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable _ _
  rw [e, intervalIntegral.integral_add (h0.add h1) h2, intervalIntegral.integral_add h0 h1,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow, integral_id]
  norm_num
  ring

def w (l u t : ℝ) : ℝ := 2*l + (2*u-2*l)*t

theorem w_mass (l u t : ℝ) :
    (∫ s in (0:ℝ)..t, w l u s) = 2*l*t + (u-l)*t^2 := by
  have h0 : IntervalIntegrable (fun _ : ℝ => 2*l) volume 0 t :=
    continuous_const.intervalIntegrable _ _
  have h1 : IntervalIntegrable (fun s : ℝ => (2*u-2*l)*s) volume 0 t :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  unfold w
  rw [intervalIntegral.integral_add h0 h1, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_id]
  norm_num
  ring
/-- Three controls of one segment, with its width already included in c.
The payoff vector is allowed to vary throughout the interval. -/
def payoff (c : Fin 3 → V8) (x : ℝ → V8) (u : ℝ) : ℝ :=
  bern u (dot (c 0) (x u)) (dot (c 1) (x u)) (dot (c 2) (x u))

def segmentBound (s : Rows) (l : Fin 3 → Dual) (c : Fin 3 → V8) : ℝ :=
  (bound s (l 0) (c 0) + bound s (l 1) (c 1) + bound s (l 2) (c 2))/3

theorem bern_mono {u a b c a' b' c' : ℝ} (hu : I u)
    (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') : bern u a b c ≤ bern u a' b' c' := by
  have hm : 0 ≤ 2*u*(1-u) := mul_nonneg (mul_nonneg (by norm_num) hu.1) (sub_nonneg.mpr hu.2)
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left ha (sq_nonneg _))
    (mul_le_mul_of_nonneg_left hb hm)) (mul_le_mul_of_nonneg_left hc (sq_nonneg _))

/-- Integration uses only open-interval constraints. Jump values are immaterial. -/
theorem integrate_bern {f : ℝ → ℝ} {a b c : ℝ}
    (hi : IntervalIntegrable f volume 0 1)
    (hf : ∀ u ∈ Set.Ioo (0:ℝ) 1, f u ≤ bern u a b c) :
    (∫ u in (0:ℝ)..1, f u) ≤ (a+b+c)/3 := by
  rw [← bern_integral]
  have hcont : Continuous (fun u => bern u a b c) := by
    unfold bern
    fun_prop
  exact intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hi
    (hcont.intervalIntegrable _ _) hf

theorem segment_certificate {b₀ b b₁ z₀ z z₁ ρ h : ℝ} {x : ℝ → V8}
    {l : Fin 3 → Dual} {c : Fin 3 → V8}
    (lo : b₀ ≤ b) (hi : b ≤ b₁) (lo' : z₀ ≤ z) (hi' : z ≤ z₁)
    (hf : ∀ u ∈ Set.Ioo (0:ℝ) 1, InCube (x u) ∧ Feasible (pointRows b z) ρ (x u))
    (hl : ∀ k, Nonneg (l k) ∧ ((l k).l0 + (l k).l1)*3060 ≤ 1000*115)
    (hρ : 0 ≤ ρ) (hh : 115 ≤ 3060*h)
    (hint : IntervalIntegrable (payoff c x) volume 0 1) :
    (∫ u in (0:ℝ)..1, payoff c x u) ≤ segmentBound (boxRows b₀ b₁ z₀ z₁) l c + 1000*h*ρ := by
  let B := fun k => bound (boxRows b₀ b₁ z₀ z₁) (l k) (c k)
  have hpt (u : ℝ) (hu : u ∈ Set.Ioo (0:ℝ) 1) (k : Fin 3) :
      dot (c k) (x u) ≤ B k + 1000*h*ρ :=
    local_certificate (hf u hu).1 lo hi lo' hi' (hf u hu).2 (hl k).1 hρ (hl k).2 hh (c k)
  refine (integrate_bern (a := B 0 + 1000*h*ρ) (b := B 1 + 1000*h*ρ)
    (c := B 2 + 1000*h*ρ) hint ?_).trans (le_of_eq ?_)
  · intro u hu
    exact bern_mono ⟨hu.1.le, hu.2.le⟩ (hpt u hu 0) (hpt u hu 1) (hpt u hu 2)
  · unfold B segmentBound
    ring

/-- Summing over any finite partition with widths totaling one charges
the slack exactly once. No independence between segments is required. -/
theorem partition_certificate {ι : Type*} [Fintype ι] {b₀ b b₁ z₀ z z₁ ρ : ℝ}
    {x : ι → ℝ → V8} {l : ι → Fin 3 → Dual} {c : ι → Fin 3 → V8} {h : ι → ℝ}
    (lo : b₀ ≤ b) (hi : b ≤ b₁) (lo' : z₀ ≤ z) (hi' : z ≤ z₁)
    (hf : ∀ i u, u ∈ Set.Ioo (0:ℝ) 1 → InCube (x i u) ∧ Feasible (pointRows b z) ρ (x i u))
    (hl : ∀ i k, Nonneg (l i k) ∧ ((l i k).l0 + (l i k).l1)*3060 ≤ 1000*115)
    (hρ : 0 ≤ ρ) (hh : ∀ i, 115 ≤ 3060 * h i) (hsum : ∑ i, h i = 1)
    (hint : ∀ i, IntervalIntegrable (payoff (c i) (x i)) volume 0 1) :
    (∑ i, ∫ u in (0:ℝ)..1, payoff (c i) (x i) u)
      ≤ (∑ i, segmentBound (boxRows b₀ b₁ z₀ z₁) (l i) (c i)) + 1000*ρ := by
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    segment_certificate lo hi lo' hi' (hf i) (hl i) hρ (hh i) (hint i))).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hsum, mul_one]

#print axioms bern_integral
#print axioms w_mass
#print axioms partition_certificate

/-! ## The time controls from kernel and the eight coefficients from calc -/

/-- The entries W, S, U, J, F are h times the functions in (B), in real units. -/
@[ext] structure Kernel where
  W : ℝ
  S : ℝ
  U : ℝ
  J : ℝ
  F : ℝ

structure Param where
  m : ℝ
  c : ℝ
  am : ℝ
  ac : ℝ

def mix (k : Fin 3 → Kernel) (t : ℝ) : Kernel :=
  ⟨bern t (k 0).W (k 1).W (k 2).W, bern t (k 0).S (k 1).S (k 2).S,
   bern t (k 0).U (k 1).U (k 2).U, bern t (k 0).J (k 1).J (k 2).J,
   bern t (k 0).F (k 1).F (k 2).F⟩

/-- The Boolean selects the early segment formula. J is h times the indicator. -/
def mkKernel (fast : Bool) (J W S : ℝ) : Kernel :=
  ⟨W, S, if fast then S else 7/12*W, J, if fast then J else 0⟩

/-- x and h are the start and width, p the prior mass, l and u the left
and right half masses. -/
def controls (fast : Bool) (J x h p l u : ℝ) (k : Fin 3) : Kernel :=
  let W := if k = 0 then 2*l else if k = 1 then l+u else 2*u
  let D := if k = 0 then 0 else if k = 1 then 2*l else l+3*u
  mkKernel fast J W (x*W + h*(p+D))

set_option maxHeartbeats 800000 in
/-- W = hg, S = h(tg+G), where the local coordinate is t and physical
time is x+h*t. This identity includes the prefix integral of the density. -/
theorem kernel_identity (fast : Bool) (J x h p l u t : ℝ) :
    mix (controls fast J x h p l u) t =
      mkKernel fast J (w l u t)
        ((x + h*t)*w l u t + h*(p + ∫ s in (0:ℝ)..t, w l u s)) := by
  rw [w_mass]
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  cases fast <;> ext <;> simp [mix, controls, mkKernel, bern, w, h20, h21] <;> ring

def objective (p : Param) (k : Kernel) (x y x' y' : ℝ) : ℝ :=
  (k.W - p.m*k.S)*x + p.am*(k.J-k.S)*y -
  p.c*k.U*(x'-x) + p.ac*(k.F-k.U)*(y'-y)

def coeff (p : Param) (j d : Kernel) : V8 :=
  ⟨j.W-p.m*j.S+p.c*j.U, p.am*(j.J-j.S)-p.ac*(j.F-j.U), -p.c*j.U, p.ac*(j.F-j.U),
   d.W-p.m*d.S+p.c*d.U, p.am*(d.J-d.S)-p.ac*(d.F-d.U), -p.c*d.U, p.ac*(d.F-d.U)⟩

theorem coeff_identity (p : Param) (j d : Kernel) (x : V8) :
    dot (coeff p j d) x =
      objective p j x.xj x.yj x.xj' x.yj' + objective p d x.xd x.yd x.xd' x.yd' := by
  simp only [dot, coeff, objective]
  ring

set_option maxHeartbeats 800000 in
theorem objective_mix (p : Param) (k : Fin 3 → Kernel) (t x y x' y' : ℝ) :
    objective p (mix k t) x y x' y' =
    bern t (objective p (k 0) x y x' y') (objective p (k 1) x y x' y')
      (objective p (k 2) x y x' y') := by
  simp only [objective, mix, bern]
  ring

theorem payoff_identity (p : Param) (j d : Fin 3 → Kernel) (x : ℝ → V8) (t : ℝ) :
    payoff (fun k => coeff p (j k) (d k)) x t =
      objective p (mix j t) (x t).xj (x t).yj (x t).xj' (x t).yj' +
      objective p (mix d t) (x t).xd (x t).yd (x t).xd' (x t).yd' := by
  simp only [payoff, coeff_identity, objective_mix, bern]
  ring

#print axioms kernel_identity
#print axioms payoff_identity

/-- Dynamic (3) with H and the short-window weight made explicit. -/
def dynamicF (A m θ ι t g G x y x' y' : ℝ) : ℝ :=
  let v := if t ≤ 7/12 then θ else 0
  let H := θ * min t (7/12)
  ((1-m*t)*g-m*G)*x + A*m*(ι-G-t*g)*y -
    m*(v*G+g*H)*(x'-x) + A*m*(v*(ι-G)-g*H)*(y'-y)

/-- With true parameters, one scaled kernel evaluates to h times (3). -/
theorem dynamic_identity (A m θ ι t h g G x y x' y' : ℝ) :
    objective ⟨m, m*θ, A*m, A*m*θ⟩
      (mkKernel (decide (t ≤ 7/12)) (h*ι) (h*g) (h*(t*g+G))) x y x' y' =
    h * dynamicF A m θ ι t g G x y x' y' := by
  by_cases ht : t ≤ 7/12
  · simp [objective, mkKernel, dynamicF, ht]
    ring
  · simp [objective, mkKernel, dynamicF, ht, min_eq_right (le_of_not_ge ht)]
    ring

#print axioms dynamic_identity

/-! ## Error propagation for one downward-rounded blossom term -/

def ulp : ℝ := 1/1000000000000

def Rounded (a b : ℝ) : Prop := 0 ≤ a-b ∧ a-b ≤ ulp

structure Approx (p p' : Param) : Prop where
  m : p.m = p'.m
  c : 0 ≤ p.c-p'.c ∧ p.c-p'.c ≤ 33/10*ulp
  am : Rounded p.am p'.am
  ac : 0 ≤ p.ac-p'.ac ∧ p.ac-p'.ac ≤ 17*ulp

theorem rounded_step {x L a b E y : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ L)
    (h : 0 ≤ a-b ∧ a-b ≤ E) (hy : Rounded (x*b) y) :
    0 ≤ x*a-y ∧ x*a-y ≤ L*E+ulp := by
  constructor
  · linarith only [mul_nonneg h0 h.1, hy.1]
  · linarith only [mul_le_mul h1 h.2 h.1 (h0.trans h1), hy.2]

/-- Given per-operation floor errors, propagate them through base, theta,
c, Am and Ac. The three occurrences of A need not have equal values. -/
theorem blossom_rounding {A v m base base' θ' c' am' ac' : ℝ}
    (hA : 0 ≤ A ∧ A ≤ 46/10) (hv : 0 ≤ v ∧ v ≤ 13/10) (hm : I m)
    (hb : Rounded base base') (ht : Rounded (v*base') θ') (hc : Rounded (m*θ') c')
    (ham : Rounded (A*m) am') (hac : Rounded (A*c') ac') :
    Approx ⟨m, m*(v*base), A*m, A*(m*(v*base))⟩ ⟨m, c', am', ac'⟩ := by
  have et := rounded_step hv.1 hv.2 hb ht
  have ec := rounded_step hm.1 hm.2 et hc
  have eac := rounded_step hA.1 hA.2 ec hac
  refine ⟨rfl, ⟨ec.1, ?_⟩, ham, ⟨eac.1, ?_⟩⟩
  · exact ec.2.trans (le_of_eq (by ring))
  · refine eac.2.trans ?_
    norm_num [ulp]

def allowance (k : Kernel) : ℝ :=
  33/10*ulp*k.U + ulp*(k.J+k.S) + 17*ulp*(k.F+k.U)

theorem cost_error {p p' : Param} {k : Kernel} {x y x' y' : ℝ}
    (ha : Approx p p') (hx : I x) (hy : I y) (hx' : I x') (hy' : I y')
    (hU : 0 ≤ k.U) (hS : 0 ≤ k.S) (hJ : 0 ≤ k.J) (hF : 0 ≤ k.F) :
    objective p k x y x' y' ≤ objective p' k x y x' y' + allowance k := by
  have e1 : k.U*(x-x') ≤ k.U :=
    mul_le_of_le_one_right hU (by linarith only [hx.2, hx'.1])
  have e2 : (k.J-k.S)*y ≤ k.J+k.S := by
    linarith only [mul_le_of_le_one_right hJ hy.2, mul_nonneg hS hy.1, hS]
  have e3 : (k.F-k.U)*(y'-y) ≤ k.F+k.U := by
    linarith only [mul_le_of_le_one_right hF hy'.2, mul_nonneg hF hy.1,
      mul_le_of_le_one_right hU hy.2, mul_nonneg hU hy'.1]
  have helper {a b c d : ℝ} (hab : 0 ≤ a ∧ a ≤ b) (hcd : c ≤ d) (hd : 0 ≤ d) :
      a*c ≤ b*d := (mul_le_mul_of_nonneg_left hcd hab.1).trans
        (mul_le_mul_of_nonneg_right hab.2 hd)
  unfold objective allowance
  rw [ha.m]
  linarith only [helper ha.c e1 hU, helper ha.am e2 (add_nonneg hJ hS),
    helper ha.ac e3 (add_nonneg hF hU)]

theorem anchor_error {p p' : Param} {A K : ℝ} (ha : Approx p p') (hK : -1 ≤ K) :
    (A-p.am)*K ≤ (A-p'.am)*K + ulp := by
  linarith only [mul_nonneg ha.am.1 (sub_nonneg.mpr hK), ha.am.2]

/-- S, U, J and F are aggregate nonnegative kernel masses, including both
locations. The final ulp accounts for the anchor. -/
theorem total_rounding {S U J F : ℝ} (hS : S ≤ 1) (hU : U ≤ S)
    (hJ : J ≤ 1) (hF : F ≤ 1) :
    33/10*ulp*U + ulp*(J+S) + 17*ulp*(F+U) + ulp ≤ 60*ulp := by
  unfold ulp
  linarith only [hS, hU, hJ, hF]

theorem margin {v ρ : ℝ} (h : v < -(5:ℝ)/1000000) :
    v + 60*ulp + 1000*ρ ≤ -(1:ℝ)/1000000 + 1000*ρ := by
  unfold ulp
  linarith only [h]

#print axioms blossom_rounding
#print axioms cost_error
#print axioms anchor_error
#print axioms total_rounding
#print axioms margin

/-! ## One accepted parameter control point, with all time segments -/

structure ValidKernel (k : Kernel) : Prop where
  U : 0 ≤ k.U
  S : 0 ≤ k.S
  J : 0 ≤ k.J
  F : 0 ≤ k.F

def pairMean (j d : Fin 3 → Kernel) (f : Kernel → ℝ) : ℝ :=
  ((f (j 0) + f (d 0)) + (f (j 1) + f (d 1)) + (f (j 2) + f (d 2)))/3

def allCoeffs (p : Param) (j d : Fin 3 → Kernel) (k : Fin 3) : V8 :=
  coeff p (j k) (d k)

theorem allowance_sum {ι : Type*} [Fintype ι] {j d : ι → Fin 3 → Kernel}
    (hS : ∑ i, pairMean (j i) (d i) Kernel.S ≤ 1)
    (hU : ∑ i, pairMean (j i) (d i) Kernel.U ≤ ∑ i, pairMean (j i) (d i) Kernel.S)
    (hJ : ∑ i, pairMean (j i) (d i) Kernel.J ≤ 1)
    (hF : ∑ i, pairMean (j i) (d i) Kernel.F ≤ 1) :
    (∑ i, pairMean (j i) (d i) allowance) + ulp ≤ 60*ulp := by
  have e (i : ι) :
      pairMean (j i) (d i) allowance =
      33/10*ulp*pairMean (j i) (d i) Kernel.U +
      ulp*(pairMean (j i) (d i) Kernel.J + pairMean (j i) (d i) Kernel.S) +
      17*ulp*(pairMean (j i) (d i) Kernel.F + pairMean (j i) (d i) Kernel.U) := by
    unfold pairMean allowance
    ring
  simp_rw [e]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
  exact total_rounding hS hU hJ hF

theorem corrected_segment {b₀ b b₁ z₀ z z₁ ρ h : ℝ} {x : ℝ → V8}
    {l : Fin 3 → Dual} {j d : Fin 3 → Kernel} {p p' : Param}
    (lo : b₀ ≤ b) (hi : b ≤ b₁) (lo' : z₀ ≤ z) (hi' : z ≤ z₁)
    (hf : ∀ u ∈ Set.Ioo (0:ℝ) 1, InCube (x u) ∧ Feasible (pointRows b z) ρ (x u))
    (hl : ∀ k, Nonneg (l k) ∧ ((l k).l0 + (l k).l1)*3060 ≤ 1000*115)
    (hρ : 0 ≤ ρ) (hh : 115 ≤ 3060*h) (ha : Approx p p')
    (hj : ∀ k, ValidKernel (j k)) (hd : ∀ k, ValidKernel (d k))
    (hint : IntervalIntegrable (payoff (allCoeffs p j d) x) volume 0 1) :
    (∫ u in (0:ℝ)..1, payoff (allCoeffs p j d) x u) ≤
    segmentBound (boxRows b₀ b₁ z₀ z₁) l (allCoeffs p' j d) + pairMean j d allowance + 1000*h*ρ := by
  let B := fun k => bound (boxRows b₀ b₁ z₀ z₁) (l k) (allCoeffs p' j d k)
  let D := fun k => B k + 1000*h*ρ + (allowance (j k) + allowance (d k))
  have hpt (u : ℝ) (hu : u ∈ Set.Ioo (0:ℝ) 1) (k : Fin 3) :
      dot (allCoeffs p j d k) (x u) ≤ D k := by
    obtain ⟨hx, hfeas⟩ := hf u hu
    have ej := cost_error ha hx.xj hx.yj hx.xj' hx.yj'
      (hj k).U (hj k).S (hj k).J (hj k).F
    have ed := cost_error ha hx.xd hx.yd hx.xd' hx.yd'
      (hd k).U (hd k).S (hd k).J (hd k).F
    have cert := local_certificate hx lo hi lo' hi' hfeas (hl k).1 hρ
      (hl k).2 hh (allCoeffs p' j d k)
    unfold D B
    refine le_trans ?_ (add_le_add cert le_rfl)
    simp only [allCoeffs, coeff_identity]
    linarith only [ej, ed]
  refine (integrate_bern (a := D 0) (b := D 1) (c := D 2) hint ?_).trans (le_of_eq ?_)
  · intro u hu
    exact bern_mono ⟨hu.1.le, hu.2.le⟩ (hpt u hu 0) (hpt u hu 1) (hpt u hu 2)
  · unfold D B segmentBound pairMean
    ring

#print axioms allowance_sum
#print axioms corrected_segment

/-- End-to-end inequality for one parameter control point. K includes the d
mass. An upwards-rounded anchor may be used in `passed`. The inputs include
kernel mass bounds, the approximation guarantee and the numerical test.
The theorem does not enumerate boxes or execute the integer verifier. -/
theorem checked_control {ι : Type*} [Fintype ι]
    {A b₀ b b₁ z₀ z z₁ ρ K anchor : ℝ} {p p' : Param}
    {x : ι → ℝ → V8} {l : ι → Fin 3 → Dual} {j d : ι → Fin 3 → Kernel} {h : ι → ℝ}
    (lo : b₀ ≤ b) (hi : b ≤ b₁) (lo' : z₀ ≤ z) (hi' : z ≤ z₁)
    (hf : ∀ i u, u ∈ Set.Ioo (0:ℝ) 1 → InCube (x i u) ∧ Feasible (pointRows b z) ρ (x i u))
    (hl : ∀ i k, Nonneg (l i k) ∧ ((l i k).l0 + (l i k).l1)*3060 ≤ 1000*115)
    (hρ : 0 ≤ ρ) (hh : ∀ i, 115 ≤ 3060 * h i) (hsum : ∑ i, h i = 1)
    (ha : Approx p p') (hj : ∀ i k, ValidKernel (j i k)) (hd : ∀ i k, ValidKernel (d i k))
    (hS : ∑ i, pairMean (j i) (d i) Kernel.S ≤ 1)
    (hU : ∑ i, pairMean (j i) (d i) Kernel.U ≤ ∑ i, pairMean (j i) (d i) Kernel.S)
    (hJ : ∑ i, pairMean (j i) (d i) Kernel.J ≤ 1)
    (hF : ∑ i, pairMean (j i) (d i) Kernel.F ≤ 1)
    (hint : ∀ i, IntervalIntegrable (payoff (allCoeffs p (j i) (d i)) (x i)) volume 0 1)
    (hK : -1 ≤ K) (hanchor : (A-p'.am)*K ≤ anchor)
    (passed : anchor + (∑ i, segmentBound (boxRows b₀ b₁ z₀ z₁) (l i)
      (allCoeffs p' (j i) (d i))) - r*(2-p'.m+A) < -(5:ℝ)/1000000) :
    (A-p.am)*K + (∑ i, ∫ u in (0:ℝ)..1, payoff (allCoeffs p (j i) (d i)) (x i) u)
    - r*(2-p.m+A) ≤ -(1:ℝ)/1000000 + 1000*ρ := by
  have H := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    corrected_segment lo hi lo' hi' (hf i) (hl i) hρ (hh i) ha (hj i) (hd i) (hint i))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, hsum, mul_one] at H
  rw [ha.m]
  linarith only [H, margin (ρ := ρ) passed, anchor_error (A := A) ha hK, hanchor,
    allowance_sum hS hU hJ hF]

#print axioms checked_control

/-! ## Scalar polarization on a parameter box

These lemmas work for the full scalar objective, including the anchor.
They require the five separate affine interpolation identities. Repetitions
in the 3! × 2! permutation average are collected before division.
-/

def CubicTest (lo hi B : ℝ) (g : ℝ → ℝ → ℝ → ℝ) : Prop :=
  g lo lo lo ≤ B ∧
  (g hi lo lo + g lo hi lo + g lo lo hi)/3 ≤ B ∧
  (g lo hi hi + g hi lo hi + g hi hi lo)/3 ≤ B ∧
  g hi hi hi ≤ B

structure Separate (lo hi a t : ℝ) (g : ℝ → ℝ → ℝ → ℝ) : Prop where
  first : ∀ y z, g a y z = (1-t)*g lo y z + t*g hi y z
  second : ∀ x z, g x a z = (1-t)*g x lo z + t*g x hi z
  third : ∀ x y, g x y a = (1-t)*g x y lo + t*g x y hi

theorem separate_average {lo hi a t : ℝ} {f g : ℝ → ℝ → ℝ → ℝ}
    (hf : Separate lo hi a t f) (hg : Separate lo hi a t g) :
    Separate lo hi a t (fun x y z => (f x y z + g x y z)/2) := by
  constructor
  · intro y z
    rw [hf.first, hg.first]
    ring
  · intro x z
    rw [hf.second, hg.second]
    ring
  · intro x y
    rw [hf.third, hg.third]
    ring

theorem cubic_test {lo hi a t B : ℝ} {g : ℝ → ℝ → ℝ → ℝ}
    (ht : I t) (hg : Separate lo hi a t g) (hc : CubicTest lo hi B g) :
    g a a a ≤ B := by
  obtain ⟨c0, c1, c2, c3⟩ := hc
  have hn := sub_nonneg.mpr ht.2
  have h0 := mul_le_mul_of_nonneg_left c0 (pow_nonneg hn 3)
  have h1 := mul_le_mul_of_nonneg_left c1 (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3)
    ht.1) (sq_nonneg (1-t)))
  have h2 := mul_le_mul_of_nonneg_left c2 (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3)
    hn) (sq_nonneg t))
  have h3 := mul_le_mul_of_nonneg_left c3 (pow_nonneg ht.1 3)
  rw [hg.first]
  simp_rw [hg.second, hg.third]
  linarith only [h0, h1, h2, h3]

/-- The twelve (3,2) control tests imply the diagonal bound everywhere
where the five affine identities hold, even with coincident endpoints. -/
theorem parameter_certificate {a₀ a₁ b₀ b₁ A b t u B : ℝ}
    {f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} (ht : I t) (hu : I u)
    (hA : ∀ v w, Separate a₀ a₁ A t (fun x y z => f x y z v w))
    (hb₁ : ∀ w, f A A A b w = (1-u)*f A A A b₀ w + u*f A A A b₁ w)
    (hb₂ : ∀ v, f A A A v b = (1-u)*f A A A v b₀ + u*f A A A v b₁)
    (c₀ : CubicTest a₀ a₁ B (fun x y z => f x y z b₀ b₀))
    (c₁ : CubicTest a₀ a₁ B (fun x y z => (f x y z b₀ b₁ + f x y z b₁ b₀)/2))
    (c₂ : CubicTest a₀ a₁ B (fun x y z => f x y z b₁ b₁)) :
    f A A A b b ≤ B := by
  have h0 := cubic_test ht (hA b₀ b₀) c₀
  have h1 := cubic_test ht (separate_average (hA b₀ b₁) (hA b₁ b₀)) c₁
  have h2 := cubic_test ht (hA b₁ b₁) c₂
  refine le_trans (le_of_eq ?_) ((bern_mono hu h0 h1 h2).trans (le_of_eq ?_))
  · rw [hb₁, hb₂, hb₂]
    unfold bern
    ring
  · unfold bern
    ring

#print axioms parameter_certificate

/-- Coefficients of an affine scalar functional in A, m, c, Am and Ac. -/
structure Functional where
  const : ℝ
  a : ℝ
  m : ℝ
  c : ℝ
  am : ℝ
  ac : ℝ

def polar (L : Functional) (m : ℝ → ℝ → ℝ) (v Θ : ℝ → ℝ) (x y z s t : ℝ) : ℝ :=
  L.const + L.a*x + L.m*m y s + L.c*(m y s*(v z*Θ t)) +
    L.am*(x*m y s) + L.ac*(x*(m y s*(v z*Θ t)))

set_option maxHeartbeats 800000 in
/-- Specialization to the blossom expression in static.md. Affinity of m
is needed branch by branch, and that of v and Θ on their knot intervals. -/
theorem blossom_certificate {a₀ a₁ b₀ b₁ A b t u B : ℝ}
    (L : Functional) (m : ℝ → ℝ → ℝ) (v Θ : ℝ → ℝ) (ht : I t) (hu : I u)
    (ha : A = (1-t)*a₀ + t*a₁)
    (hm₁ : ∀ s, m A s = (1-t)*m a₀ s + t*m a₁ s)
    (hm₂ : m A b = (1-u)*m A b₀ + u*m A b₁)
    (hv : v A = (1-t)*v a₀ + t*v a₁)
    (hΘ : Θ b = (1-u)*Θ b₀ + u*Θ b₁)
    (c₀ : CubicTest a₀ a₁ B (fun x y z => polar L m v Θ x y z b₀ b₀))
    (c₁ : CubicTest a₀ a₁ B (fun x y z =>
      (polar L m v Θ x y z b₀ b₁ + polar L m v Θ x y z b₁ b₀)/2))
    (c₂ : CubicTest a₀ a₁ B (fun x y z => polar L m v Θ x y z b₁ b₁)) :
    polar L m v Θ A A A b b ≤ B := by
  refine parameter_certificate (f := polar L m v Θ) ht hu ?_ ?_ ?_ c₀ c₁ c₂
  · intro s w
    constructor
    · intro y z
      unfold polar
      rw [ha]
      ring
    · intro x z
      unfold polar
      rw [hm₁]
      ring
    · intro x y
      unfold polar
      rw [hv]
      ring
  · intro w
    unfold polar
    rw [hm₂]
    ring
  · intro s
    unfold polar
    rw [hΘ]
    ring

#print axioms blossom_certificate

/-- One mathematical floor on the P-grid incurs at most one unit.
This statement concerns exact floors, independently of machine arithmetic. -/
theorem floor_rounded (a : ℝ) :
    Rounded a ((⌊1000000000000*a⌋ : ℝ) / 1000000000000) := by
  unfold Rounded ulp
  constructor
  · linarith only [Int.floor_le (1000000000000*a)]
  · linarith only [Int.lt_floor_add_one (1000000000000*a)]

def mean12 (p : Fin 12 → Param) : Param :=
  ⟨(∑ i, (p i).m)/12, (∑ i, (p i).c)/12, (∑ i, (p i).am)/12, (∑ i, (p i).ac)/12⟩

theorem mean_error {a b : Fin 12 → ℝ} {E : ℝ}
    (h : ∀ i, 0 ≤ a i-b i ∧ a i-b i ≤ E) :
    0 ≤ (∑ i, a i)/12 - (∑ i, b i)/12 ∧ (∑ i, a i)/12 - (∑ i, b i)/12 ≤ E := by
  have hlo : 0 ≤ ∑ i, (a i-b i) := Finset.sum_nonneg (fun i _ => (h i).1)
  have hhi : ∑ i, (a i-b i) ≤ ∑ _i : Fin 12, E :=
    Finset.sum_le_sum (fun i _ => (h i).2)
  rw [Finset.sum_sub_distrib] at hlo hhi
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    at hhi
  constructor <;> linarith only [hlo, hhi]

/-- The error bounds used by checked_control survive the average over
the twelve permutation terms of blossom. -/
theorem mean12_approx {p p' : Fin 12 → Param} (h : ∀ i, Approx (p i) (p' i)) :
    Approx (mean12 p) (mean12 p') := by
  constructor
  · exact congrArg (fun t : ℝ => t/12) (Finset.sum_congr rfl (fun i _ => (h i).m))
  · exact mean_error (a := fun i => (p i).c) (b := fun i => (p' i).c) (fun i => (h i).c)
  · exact mean_error (a := fun i => (p i).am) (b := fun i => (p' i).am) (fun i => (h i).am)
  · exact mean_error (a := fun i => (p i).ac) (b := fun i => (p' i).ac) (fun i => (h i).ac)

#print axioms floor_rounded
#print axioms mean12_approx

end Stitch.Static
end
