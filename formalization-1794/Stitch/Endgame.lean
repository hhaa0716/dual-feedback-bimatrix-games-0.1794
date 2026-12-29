import Stitch.Selection
import Stitch.Freeze
import Stitch.Means
import Stitch.Slot

/-!
Conditional dynamic reduction. The external static certificate enters
as StaticHyp. A failed run supplies the local inequalities in Event,
including the two frozen estimates on the coordinate neighbourhood.
The theorem itself selects one common event, checks feasibility of all
eight window payoffs, applies the *same* weights to both rows of the
comparison, and closes the exact rational budget.
-/
noncomputable section
namespace Stitch.Endgame
open Finset Windows Static Selection Means Matching Slot

def slope (a : ℝ) := q ≤ a ∧ a ≤ 1 / q
def cap (z : ℝ) := min 1 (z * (1 - 2*r) - r)
def g := Freeze.gamma
def mixMass (a b : ℝ) := 1 - g a b
def mixAt (K : ℕ) (a b : ℝ) (i : ℕ) := Freeze.masked a b (((i:ℝ)+1)/K)
def ρ : ℝ := ε + η
def mass (K : ℕ) (ω : ℕ → ℝ) := ∑ k ∈ range K, ω k

def contribution (K : ℕ) (a b ι : ℝ) (ω : ℕ → ℝ) (X Y X' Y' : ℕ → ℝ) :=
  ∑ i ∈ range K, cell K a (mixMass a b) ι ω (mixAt K a b) X Y (X'-X) (Y'-Y) i

/-- Discrete form of (5) for the actual step functions used by the algorithm.
The densities are chosen before the payoff path is quantified. -/
def StaticHyp (K : ℕ) : Prop :=
  ∀ a b z : ℝ, slope a → slope b → slope z → ∃ ωj ωd : ℕ → ℝ,
    (∀ i ∈ range K, 0 ≤ ωj i) ∧ (∀ i ∈ range K, 0 ≤ ωd i) ∧
    mass K ωj + mass K ωd = 1 ∧
    ∀ p : ℕ → V8, (∀ i ∈ range K, InCube (p i) ∧ Feasible (pointRows b z) ρ (p i)) →
      a * g a b * cap z * mass K ωd +
      contribution K a b 1 ωj (fun i => (p i).xj) (fun i => (p i).yj)
        (fun i => (p i).xj') (fun i => (p i).yj') +
      contribution K a b 0 ωd (fun i => (p i).xd) (fun i => (p i).yd)
        (fun i => (p i).xd') (fun i => (p i).yd') -
      r * (1 + g a b + a) ≤ -(1/10^6) + 1000*ρ

/-- Algebraic cancellation: the positive column prediction is paid only
once. Neither slot is required to be normalized individually. -/
theorem cancel {a γ cap' wj wd cj cd Y e : ℝ}
    (hn : wj+wd = 1)
    (hj : wj*(r*(1+γ+a) - a*γ*(1-1)*cap' - ρ - e) ≤ cj + a*(wj-1)*Y)
    (hd : wd*(r*(1+γ+a) - a*γ*(1-0)*cap' - ρ - e) ≤ cd + a*(wd-0)*Y) :
    -ρ-e ≤ a*γ*cap'*wd + cj + cd - r*(1+γ+a) := by
  have h := congrArg (fun t => t*(r*(1+γ+a)-ρ-e-a*Y)) hn

  linarith only [h, hj, hd]


theorem budget {a m Δ u : ℝ} (ha : slope a) (hm : I m)
    (hΔ : Δ ≤ 1/10^18) (hu : u ≤ 2/10^14) :
    1001*ρ + (a*(2*Δ+2*η) + (1+a)*m*u) < 2/10^8 := by
  have h₀ : 0 ≤ a := le_trans (show (0:ℝ) ≤ q by norm_num [q, R, r]) ha.1
  have h₁ : a ≤ 5 := ha.2.trans (by norm_num [q, R, r])
  have h₂ := mul_le_mul_of_nonneg_left hΔ h₀
  have h₃ := mul_le_mul_of_nonneg_left hu
    (mul_nonneg (add_nonneg zero_le_one h₀) hm.1)
  have h₄ := mul_le_of_le_one_right (add_nonneg zero_le_one h₀) hm.2
  unfold ρ ε η
  linarith only [h₁, h₂, h₃, h₄]

theorem blend_unit {x y : ℝ} (hx : I x) (hy : I y) {t : ℝ} (ht : Freeze.InUnit t) :
    I (x+t*(y-x)) := by
  constructor
  · linarith only [mul_nonneg (sub_nonneg.mpr ht.2) hx.1, mul_nonneg ht.1 hy.1]
  · linarith only [mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.mpr ht.2),
      mul_le_mul_of_nonneg_left hy.2 ht.1]

variable {L : Type*} [Fintype L] {T : ℕ} (W : History.Weights L T)
variable (B K D : ℕ) (Δ : ℝ) (x : ℕ → Bool → ℝ) (M : Fin (T+1) → ℝ)


def LocalBound (s : Fin T) (F : Fin (T+1) → ℝ) :=
  F 0 ≤ 1 ∧ ∀ v : Fin T, (∀ i, |x (s.val+1) i - x (v.val+1) i| ≤ 2*(D:ℝ)*Δ) →
    F v.succ ≤ ε

/-- The antecedents from (2), (9), (11). The two costs are -Z and the
violation of the second inequality, respectively. For each s the two
comparison columns remain fixed over all v. -/
structure Event (s : Fin T) where
  z : ℝ
  f : Fin (T+1) → V8
  hz : slope z
  ha : slope (x (s.val+1) false)
  hb : slope (x (s.val+1) true)
  cube : ∀ v, InCube (f v)
  fixed : ∀ v, Fixed z (f v)
  safeJ : r ≤ (f 0).xj
  safeD : r ≤ (f 0).xd
  anchor : (f 0).yj - (f 0).yd ≤ cap z
  best :
    let a := x (s.val+1) false
    let b := x (s.val+1) true
    M s.succ ≤ g a b*(f 0).yj +
      Slot.tail (full W) B K (mixMass a b) (mixAt K a b)
        (fun v => (f v).yj) (fun v => (f v).yj') s.succ + 2*Δ
  firstJ :
    let a := x (s.val+1) false
    let b := x (s.val+1) true
    LocalBound D Δ x s
      (Slot.cost (full W) B K r a (g a b) (mixMass a b) (f 0).xj (f 0).yj
        (mixAt K a b) M (fun v => (f v).xj) (fun v => (f v).yj)
        (fun v => (f v).xj') (fun v => (f v).yj'))
  firstD :
    let a := x (s.val+1) false
    let b := x (s.val+1) true
    LocalBound D Δ x s
      (Slot.cost (full W) B K r a (g a b) (mixMass a b) (f 0).xd (f 0).yd
        (mixAt K a b) M (fun v => (f v).xd) (fun v => (f v).yd)
        (fun v => (f v).xd') (fun v => (f v).yd'))
  secondJ : LocalBound D Δ x s
    (fun v => violation (x (s.val+1) true) (f v).xj (f v).yj (f v).xj')
  secondD : LocalBound D Δ x s
    (fun v => violation (x (s.val+1) true) (f v).xd (f v).yd (f v).xd')


set_option maxHeartbeats 1200000 in
/-- Core implication of sections 5-7. The failed-run hypotheses carry
no conclusion about simultaneous window averages or probabilities. -/
theorem no_failed_run (hB : 0 < B) (hK : 0 < K)
    (hBK : 1/(B:ℝ) + 1/(K:ℝ) ≤ 2/10^14)
    (hD : ∀ k ∈ range K, len B k ≤ D)
    (hT : horizon D (Fintype.card L) ≤ T)
    (hΔ : 0 ≤ Δ) (hsmall : Δ ≤ 1/10^18)
    (hM : ∀ s, I (M s)) (y : L → Bool → ℝ) (hnear : History.Near W x y Δ)
    (cert : StaticHyp K) (failed : ∀ s, Event W B K D Δ x M s) : False := by
  obtain ⟨s, hs⟩ := all_windows W hT M hM x y hnear hΔ
  let E := failed s
  let a := x (s.val+1) false
  let b := x (s.val+1) true
  let m := mixMass a b
  let γ := g a b
  let θ := mixAt K a b
  let F := E.f
  let Q := full W
  let cur := Slot.tail Q B K m θ (fun v => (F v).yj) (fun v => (F v).yj') s.succ
  have ha : 0 ≤ a := (show 0 ≤ q by norm_num [q, R, r]).trans E.ha.1
  have hg : I γ := Freeze.gamma_unit a b
  have hm : I m := ⟨sub_nonneg.mpr hg.2, sub_le_self _ hg.1⟩
  have ht (i) : Freeze.InUnit (θ i) := Freeze.masked_unit _ _ _
  have hn (k) : 0 < len B k := pow_pos hB _
  have hnn (u v) : 0 ≤ Q u v := History.Q_nonneg W (Nat.le_of_lt_succ u.isLt) _
  have hrow (u) : ∑ v, Q u v = 1 := by
    rw [show (∑ v, Q u v) = ∑ i ∈ range (T+1), History.Q W u.val i from
      Fin.sum_univ_eq_sum_range (fun i => History.Q W u.val i) _]
    exact History.Q_row W (Nat.le_of_lt_succ u.isLt)
  obtain ⟨wj, wd, hj, hd, hnorm, hstatic⟩ := cert a b E.z E.ha E.hb E.hz
  have narrow {G : Fin (T+1) → ℝ} (h : LocalBound D Δ x s G) (k) (hk : k ∈ range K) :
      window Q (len B k) G s.succ ≤ ρ :=
    (hs _ (hn k) (hD k hk)).2 G h.1 h.2
  have best (k) (hk : k ∈ range K) :
      window Q (len B k) M s.succ ≤ γ*(F 0).yj + cur + (2*Δ + 2*η) := by
    rw [← add_assoc]
    exact (hs _ (hn k) (hD k hk)).1.trans (add_le_add E.best le_rfl)
  let p := fun i => mean8 Q (len B i) s.succ F
  have upper := hstatic p (fun i hi =>
    average Q hnn hrow (hn i) s.succ F E.cube E.fixed
      (narrow E.secondJ i hi) (narrow E.secondD i hi))

  have j := slot Q hnn hrow hB hK s.succ (ι := 1) (cap := cap E.z) (cur := cur)
    (yc := (F 0).yj) (y₀ := (F 0).yj) ha hm.1 hg.1 wj θ M
    (fun v => (F v).xj) (fun v => (F v).yj) (fun v => (F v).xj') (fun v => (F v).yj') hj
    (fun i v => blend_unit (E.cube v).xj (E.cube v).xj' (ht i))
    (fun i v => blend_unit (E.cube v).yj (E.cube v).yj' (ht i))
    E.safeJ (by simp) rfl best (narrow E.firstJ)
  have d := slot Q hnn hrow hB hK s.succ (ι := 0) (cap := cap E.z) (cur := cur)
    (yc := (F 0).yj) (y₀ := (F 0).yd) ha hm.1 hg.1 wd θ M
    (fun v => (F v).xd) (fun v => (F v).yd) (fun v => (F v).xd') (fun v => (F v).yd') hd
    (fun i v => blend_unit (E.cube v).xd (E.cube v).xd' (ht i))
    (fun i v => blend_unit (E.cube v).yd (E.cube v).yd' (ht i))
    E.safeD (by simpa only [sub_zero, one_mul] using E.anchor) (by simp) best (narrow E.firstD)
  rw [← sub_add_eq_sub_sub] at j d
  have lower := cancel hnorm j d
  have total := lower.trans upper
  have small := budget E.ha hm hsmall hBK
  linarith only [total, small]

#print axioms no_failed_run


def base : ℕ := 10^14
def windows : ℕ := 765*12*10^12
def depth (B K : ℕ) := 2*B^K

theorem depth_bound (hB : 0 < B) (k : ℕ) (hk : k ∈ range K) :
    len B k ≤ depth B K :=
  (Nat.pow_le_pow_right hB (show k+1 ≤ K from mem_range.mp hk)).trans
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))

theorem constants :
    0 < base ∧ 0 < windows ∧ (1/(base:ℝ) + 1/(windows:ℝ) ≤ 2/10^14) ∧
    windows % 3060 = 0 ∧ windows % 12 = 0 ∧ r < 18/100 := by
  norm_num [base, windows, r]

/-- The constants are substituted only after the symbolic argument. -/
theorem no_failed_run_1794
    (hT : horizon (depth base windows) (Fintype.card L) ≤ T)
    (hΔ : 0 ≤ Δ) (hmesh : Δ*((depth base windows:ℕ) + (1:ℝ)) ≤ 1/10^18)
    (hM : ∀ s, I (M s)) (y : L → Bool → ℝ) (hnear : History.Near W x y Δ)
    (cert : StaticHyp windows)
    (failed : ∀ s, Event W base windows (depth base windows) Δ x M s) : False := by
  have hsmall : Δ ≤ 1/10^18 := by
    have hh := mul_nonneg hΔ (Nat.cast_nonneg (α := ℝ) (depth base windows))
    linarith only [hh, hmesh]
  exact no_failed_run W base windows (depth base windows) Δ x M constants.1
    constants.2.1 constants.2.2.1 (depth_bound base windows constants.1)
    hT hΔ hsmall hM y hnear cert failed

#print axioms no_failed_run_1794
end Stitch.Endgame

