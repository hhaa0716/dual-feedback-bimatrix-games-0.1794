import Fixed.Sharp

/-!
Transfer from approximate oracle inequalities to the exact static constraints.
For each original column, keep two copies. Both row payoffs move towards 3/10,
but the two column payoffs move towards 0 and 1 respectively. We select the
first copy for the score and the second for comparison. All copies are tested
along the same trace, so the resulting events share a single score function.
-/
namespace Stitch.Robust
noncomputable section
open Prediction Endgame Static Freeze Selection
open Reduction (axis slope_ends)
variable {L U J : Type*} [Fintype L] [Fintype U] {T K : ℕ}

private def nudge (c x : ℝ) : ℝ := (1 - 1/10^19)*x + (1/10^19)*c

private def tint (c : ℝ) (x : U → ℝ) := fun i => nudge c (x i)

private def bump (b : Bool) : ℝ := if b then 1 else 0

private theorem bump_unit (b : Bool) : InUnit (bump b) := by
  cases b <;> norm_num [InUnit, bump]

private theorem avg_tint {p : U → ℝ} (hp : Prob p) (c : ℝ) (x : U → ℝ) :
    avg p (tint c x) = nudge c (avg p x) := by
  unfold avg tint nudge
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp.2, one_mul]
  rw [Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem nudge_unit {x c : ℝ} (hc : InUnit c) (hx : InUnit x) :
    InUnit (nudge c x) := by
  unfold nudge
  constructor <;> linarith only [hc.1, hc.2, hx.1, hx.2]

private theorem nudge_safe {x : ℝ} (h : r - 1/10^24 ≤ x) :
    r ≤ nudge (3/10) x := by
  unfold nudge
  unfold r at h ⊢
  linarith only [h]

private theorem nudge_cap {x y c : ℝ} (hc : c ≤ 1)
    (h : x + y ≤ 2-q + 1/10^23) : nudge (3/10) x + nudge c y ≤ 2-q := by
  unfold nudge
  norm_num [q, R, r] at h ⊢
  linarith only [h, hc]

private theorem nudge_anchor {y w z : ℝ} (hz : 0 ≤ z)
    (h : y - w ≤ cap z + 1/10^22) : nudge 0 y - nudge 1 w ≤ cap z := by
  have hb : -(1/2 : ℝ) ≤ cap z := by
    unfold cap
    apply le_min <;> norm_num [r]
    linarith only [hz]
  unfold nudge
  linarith only [h, hb]

private theorem nudge_compare {x y w z : ℝ} (hz : 0 ≤ z)
    (h : y + z*x - w ≤ R*z-r + 1/10^22) :
    nudge 0 y + z*nudge (3/10) x - nudge 1 w ≤ R*z-r := by
  unfold nudge
  norm_num [R, r] at h ⊢
  linarith only [h, hz]

private theorem nudge_feedback {x y m w a c : ℝ} (ha : slope a) (hc : c ≤ 1)
    (h : r*(1+a)-25/10^18 ≤ (x-y) + a*(m-w)) :
    r*(1+a)-3/10^17 ≤
      (nudge (3/10) x - nudge (3/10) y) + a*(nudge 0 m - nudge c w) := by
  obtain ⟨han, hL⟩ := slope_ends ha
  have hmul := mul_le_of_le_one_right han hc
  unfold nudge
  unfold r at h ⊢
  linarith only [h, hL, hmul]


private def score (M : State T → ℝ) (t : State T) :=
  if t = 0 then 1 else nudge 0 (M t)

private theorem score_succ (M : State T → ℝ) (t : Fin T) :
    score M t.succ = nudge 0 (M t.succ) := if_neg (Fin.succ_ne_zero t)

private theorem prob_at (d : Data L U T K) (t : Fin T) :
    Prob (actual d t.val) := by
  have ht : t.val + 1 ≤ T := t.isLt
  rw [actual_eq_event d ht]
  exact (event d ht).prob_actual

theorem sharpen {d : Data L U T K} {B D : ℕ} {Δ : ℝ} {P C : J → U → ℝ}
    {M : State T → ℝ} {N : Fin T → ℝ} (h : Input d B D Δ P C M N) :
    ∃ (P' C' : J × Bool → U → ℝ) (M' : State T → ℝ) (N' : Fin T → ℝ),
      Sharp d B D Δ P' C' M' N' := by
  have hrow : InUnit (3/10) := by norm_num [InUnit]
  have hcol (j : J × Bool) (t : U) : InUnit (tint (bump j.2) (C j.1) t) :=
    nudge_unit (bump_unit _) (h.col _ _)
  refine ⟨fun j => tint (3/10) (P j.1), fun j => tint (bump j.2) (C j.1),
    score M, fun t => nudge 0 (N t),
    h.lengths, h.mesh, h.nonneg, h.near, h.u₀, h.v₀,
    fun _ _ => nudge_unit hrow (h.row _ _), hcol, ?_, ?_, ?_, ?_, ?_,
    h.slopeA, h.slopeB, ?_, ?_, ?_⟩
  · intro j
    rw [avg_tint d.ha]
    exact nudge_safe (h.safe _)
  · intro j p hp
    rw [avg_tint hp, avg_tint hp]
    exact nudge_cap (bump_unit _).2 (h.capUV _ p hp)
  · intro t
    unfold score
    split
    · norm_num [InUnit]
    · exact nudge_unit (by norm_num [InUnit]) (h.best t)
  · intro t
    unfold nudge
    linarith only [h.bestU t]
  · intro j
    simpa only [score, if_true] using (avg_unit d.ha (hcol j)).2
  · intro s
    obtain ⟨j, e, z, hz, hb, hc, hp⟩ := h.compare s
    refine ⟨(j, false), (e, true), z, hz, ?_, ?_, ?_⟩
    · rw [score_succ, hb, avg_tint (prob_at d s)]
      rfl
    · rw [avg_tint d.ha, avg_tint d.ha]
      exact nudge_anchor (slope_ends hz).1 hc
    · intro p hprob
      rw [avg_tint hprob, avg_tint hprob, avg_tint hprob]
      exact nudge_compare (slope_ends hz).1 (hp p hprob)
  · intro t j
    simp only [avg_tint (d.hu t.succ), avg_tint (prob_at d t), score_succ]
    exact nudge_feedback (h.slopeA t) (bump_unit _).2 (h.first t j.1)
  · intro t j
    simp only [avg_tint (d.hu t.succ), avg_tint (d.hv t.succ)]
    exact nudge_feedback (h.slopeB t) (bump_unit _).2 (h.second t j.1)

/-- Exclusion of any full failed trace with approximate oracle inequalities. -/
theorem dynamic_discrete_1794 {T : ℕ}
    {d : Data L U T windows} {Δ : ℝ} {P C : J → U → ℝ}
    {M : State T → ℝ} {N : Fin T → ℝ}
    (cert : Endgame.StaticHyp windows)
    (hT : horizon (depth base windows) (Fintype.card L) ≤ T)
    (h : Input d base (depth base windows) Δ P C M N) : False := by
  obtain ⟨_, _, M', _, hs⟩ := sharpen h
  apply no_failed_run_1794 d.weights Δ (fun t => axis (d.x t)) M' hT
    hs.nonneg hs.mesh hs.best (fun l => axis (d.vertex l)) _ cert
  · exact fun s => Classical.choice (event_exists hs s)
  · intro t ht hT' l hl i
    exact hs.near ht hT' l hl (if i then 1 else 0)

#print axioms dynamic_discrete_1794

end
end Stitch.Robust

