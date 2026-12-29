import Fixed.Input
import Fixed.Caps

/-! From strict LP failures at the relaxed threshold to all the inequalities of
the dynamic obstruction. Only the right-hand side of the dual test changes.
In particular the slope range and the original payoffs remain unchanged. -/
namespace Stitch.Weak
open Prediction Interpolation Application
open Endgame (base windows depth)

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L] {T : ℕ}
variable [Nonempty J] {A B : I → J → ℝ}

theorem feedback {p : Prob I} {π : Game.Dist (I × Bool)} (h : Dual A B p π)
    (e : Game.Dist J) :
    r * (1 + Game.slope π) <
      Game.pay A (Game.normalize π) e - Game.pay A (asDist p) e +
      Game.slope π * (Game.best (Game.flipM B) (asDist p) - Game.pay B (asDist p) e) := by
  have hp : r < Game.pay (Game.D A B (asDist p)) π e :=
    (Game.avg_strict e h).trans_eq (Game.pay_cols _ _ _)
  rw [Game.dual_identity, Game.reg, Game.pay_flip] at hp
  apply lt_of_mul_lt_mul_left _ (Game.mass_pos π).le
  have hm : Game.mass π * (r * (1 + Game.slope π)) = r := by
    linarith only [congrArg (fun z => r * z) (Game.slope_id π).2]
  rw [hm]
  exact hp

theorem positive_slack {p : Prob I} {π : Game.Dist (I × Bool)} (h : Dual A B p π)
    (e : Prob J) :
    0 < slack A B r p (prob (Game.normalize π)) (Game.slope π) e := by
  rw [slack, best_eq]
  exact sub_pos.mpr (feedback h (asDist e))

/-- Absorb the change of threshold and both interpolation errors uniformly
over the entire slope range. -/
theorem absorb {a : ℝ} (ha : a ≤ Game.L) :
    Static.r*(1+a) - 25/10^18 ≤ r*(1+a) - err Game.L (1/10^18) := by
  norm_num [r, Game.r, Game.R, Game.L, Static.r, err] at ha ⊢
  linarith only [ha]

theorem estimates (H : Run L I T) (hA : Game.Box A) (hB : Game.Box B) {Δ : ℝ} (t : Fin T)
    (hc : (H.step t).Valid H.vertex Δ)
    (hf₁ : ∀ k, Dual A B (H.firstInput t k) ((H.step t).π₁ k))
    (hf₂ : ∀ k, Dual A B (H.secondInput t k) ((H.step t).π₂ k)) :
    let a := H.data.x (t.val+1) 0
    let b := H.data.x (t.val+1) 1
    Endgame.slope a ∧ Endgame.slope b ∧
    ∀ e : Game.Dist J,
      (Static.r*(1+a)-25/10^18 ≤
        (Freeze.avg (H.data.u t.succ) (column A e) -
          Freeze.avg (actual H.data t.val) (column A e)) +
        a*(H.M B t.succ - Freeze.avg (actual H.data t.val) (column B e))) ∧
      (Static.r*(1+b)-25/10^18 ≤
        (Freeze.avg (H.data.v t.succ) (column A e) -
          Freeze.avg (H.data.u t.succ) (column A e)) +
        b*(H.N B t - Freeze.avg (H.data.u t.succ) (column B e))) := by
  dsimp only
  rw [H.x_step, H.u_step, H.v_step, H.actual_eq, H.M_step]
  let c := H.step t
  have hd : (0:ℝ) ≤ 1 / 10^18 := by norm_num
  obtain ⟨ha, hb, hj⟩ := two_layers (R := A) (C := B) hA hB r
    (q := Game.q) (L := Game.L) Game.q_pos.le hd c.l₀ c.l₁ c.l₂ c.cv c.cw
    (H.p t) c.u₁ c.u₂ c.a c.b
    (fun k => Game.slope_range (c.π₁ k)) (fun k => Game.slope_range (c.π₂ k))
    (grid_near hd hc.first c.l₁) (grid_near hd hc.second c.l₂)
    (fun k => positive_slack (hf₁ k)) (fun k => positive_slack (hf₂ k))
    hc.fixA hc.fixB
  refine ⟨slope_of_range ha, slope_of_range hb, fun e => ?_⟩
  obtain ⟨h₁,h₂⟩ := hj (prob e)
  rw [best_eq] at h₁ h₂
  exact ⟨(absorb ha.2).trans h₁, (absorb hb.2).trans h₂⟩

variable [Nonempty I]

omit [Nonempty J] in
/-- A single transposed LP reply controls every mixed row. The loss in this
inequality is at most (1+z) times the LP gap. At the anchor the security
estimate consumes an additional z times that gap. -/
theorem transposed (hA : Game.Box A) (hB : Game.Box B) {s : Game.Dist I}
    (hs : ∀ j, r < Game.avg s (fun i => A i j)) {j : J} {π : Game.Dist (J × Bool)}
    (hπ : Dual (Game.flipM B) (Game.flipM A) (prob (Game.point j)) π) :
    let e := Game.normalize π
    let z := Game.slope π
    Game.pay B s (Game.point j) - Game.pay B s e ≤ Endgame.cap z + 1/10^22 ∧
    ∀ p : Game.Dist I, Game.pay B p (Game.point j) + z * Game.pay A p (Game.point j) -
      Game.pay B p e ≤ Static.R*z - Static.r + 1/10^22 := by
  intro e z
  have hz : 0 ≤ z := Game.q_pos.le.trans (Game.slope_range π).1
  have hL : z ≤ 5 := (Game.slope_range π).2.trans Game.L_eq.2.le
  have hu (p : Game.Dist I) :
      Game.pay B p (Game.point j) + z * Game.pay A p (Game.point j) - Game.pay B p e ≤
        (1-r)*z - r := by
    have h := feedback hπ p
    rw [Game.pay_flip, Game.pay_flip, Game.pay_flip] at h
    change r * (1+z) < Game.pay B p e - Game.pay B p (Game.point j) +
      z * (Game.best A (Game.point j) - Game.pay A p (Game.point j)) at h
    linarith only [h, mul_le_mul_of_nonneg_left (Game.best_le hA (Game.point j)) hz]
  constructor
  · unfold Endgame.cap
    rcases le_total 1 (z * (1 - 2*Static.r) - Static.r) with h | h
    · rw [min_eq_left h]
      exact ((sub_le_self _ (Game.pay_box hB s e).1).trans
        (Game.pay_box hB s (Game.point j)).2).trans (le_add_of_nonneg_right (by norm_num))
    · rw [min_eq_right h]
      have ha := mul_le_mul_of_nonneg_left (safe hs (Game.point j)) hz
      have hb := hu s
      norm_num [r, Game.r, Static.r] at ha hb ⊢
      linarith only [ha, hb, hL]
  · intro p
    apply (hu p).trans
    norm_num [r, Game.r, Static.r, Static.R]
    linarith only [hL]

theorem compare (H : Run L I T) (hA : Game.Box A) (hB : Game.Box B)
    (hs : ∀ j, r < Game.avg H.anchor (fun i => A i j))
    (hj : ∀ j, ∃ π, Dual (Game.flipM B) (Game.flipM A) (prob (Game.point j)) π)
    (t : Fin T) :
    ∃ j e : Game.Dist J, ∃ z : ℝ,
      Endgame.slope z ∧ H.M B t.succ = Freeze.avg (actual H.data t.val) (column B j) ∧
      Freeze.avg H.data.anchor (column B j) - Freeze.avg H.data.anchor (column B e) ≤
        Endgame.cap z + 1/10^22 ∧
      ∀ p, Freeze.Prob p → Freeze.avg p (column B j) + z * Freeze.avg p (column A j) -
        Freeze.avg p (column B e) ≤ Static.R*z - Static.r + 1/10^22 := by
  let p := asDist (H.played t)
  let j := Game.br (Game.flipM B) p
  obtain ⟨π, hπ⟩ := hj j
  obtain ⟨hcap, hu⟩ := transposed hA hB hs hπ
  refine ⟨Game.point j, Game.normalize π, Game.slope π, slope_of_range (Game.slope_range π),
    ?_, hcap, fun _ hw => hu (fromLaw hw)⟩
  rw [H.M_step, H.actual_eq]
  exact payoff_best B p

theorem input (H : Run L I T) (hA : Game.Box A) (hB : Game.Box B)
    (hs : ∀ j, r < Game.avg H.anchor (fun i => A i j))
    (hi : ∀ i, ∃ π, Dual A B (prob (Game.point i)) π)
    (hj : ∀ j, ∃ π, Dual (Game.flipM B) (Game.flipM A) (prob (Game.point j)) π)
    {Δ : ℝ} (hΔ : Mesh Δ)
    (hc : ∀ t, (H.step t).Valid H.vertex Δ)
    (h₁ : ∀ t k, Dual A B (H.firstInput t k) ((H.step t).π₁ k))
    (h₂ : ∀ t k, Dual A B (H.secondInput t k) ((H.step t).π₂ k)) :
    Robust.Input H.data base (depth base windows) Δ (column A) (column B) (H.M B) (H.N B) := by
  have hh := fun t => estimates H hA hB t (hc t) (h₁ t) (h₂ t)
  refine {
    lengths := fun _ => rfl
    mesh := hΔ.2
    nonneg := hΔ.1
    near := H.near hc
    u₀ := rfl
    v₀ := rfl
    row := fun e i => mean_bounds (prob e) (hA i)
    col := fun e i => mean_bounds (prob e) (hB i)
    safe := safe hs
    capUV := fun e _ hp => mixed_cap hA hB hi (fromLaw hp) e
    best := H.M_unit hB
    bestU := fun t => (best_unit hB (asDist (H.step t).u)).2
    root := payoff_le_best B H.anchor
    bestAt := ?_
    slopeA := fun t => (hh t).1
    slopeB := fun t => (hh t).2.1
    compare := compare H hA hB hs hj
    first := fun t e => ((hh t).2.2 e).1
    second := fun t e => ((hh t).2.2 e).2 }
  intro t e
  rw [H.M_step, H.actual_eq]
  exact payoff_le_best B (asDist (H.played t)) e

#print axioms input
end Stitch.Weak
