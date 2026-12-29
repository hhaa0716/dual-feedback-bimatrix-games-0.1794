import Stitch.Minimax
import Stitch.Interpolation
import Stitch.Reduction

/-!
# From the LPs of a finite bimatrix game to the dynamic obstruction

A run records only the safe row, the original vertex labels and, for
each selected nested triangle, its barycentric data and the two triples
of raw dual strategies. The update weights, feedback rows, labels,
predictions, best-response values and every payoff in `Reduction.Input`
are constructed below. There is no hypothesis of (8), (9) or (11).

The fixed-point equalities are local hypotheses. No assertion about
finding these triangles or about bit complexity is needed to exclude a
complete failed run.
-/

noncomputable section
namespace Stitch.Application
open Prediction Interpolation

open Endgame (base windows depth)

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L] {T K : ℕ}

/-- Conversions between the LP and interpolation probability vectors
preserve weights definitionally. -/
def prob (p : Game.Dist I) : Prob I := ⟨p.w, p.nn, p.total⟩
def asDist (p : Prob I) : Game.Dist I := ⟨p.w, p.nonneg, p.mass⟩
def fromLaw {w : I → ℝ} (h : Freeze.Prob w) : Game.Dist I := ⟨w, h.1, h.2⟩

theorem law (p : Prob I) : Freeze.Prob p.w := ⟨p.nonneg, p.mass⟩

/-- Barycentric averaging over three vertices, pushed to the global
label set. This also handles repeated labels on a degenerate triangle. -/
def push (p : Prob (Fin 3)) (label : Fin 3 → L) : Prob L :=
  mix p fun k => prob (Game.point (label k))

theorem push_mean (p : Prob (Fin 3)) (label : Fin 3 → L) (f : L → ℝ) :
    mean (push p label) f = mean p (fun k => f (label k)) := by
  rw [push, mean_mix]
  congr 1
  exact funext fun k => Game.avg_point (label k) f

theorem push_support {p : Prob (Fin 3)} {label : Fin 3 → L} {l : L}
    (h : 0 < (push p label).w l) : ∃ k, label k = l := by
  classical
  by_contra! hn
  have he : (push p label).w l = 0 := by
    simp [push, mix, prob, Game.point, mean, fun k => Ne.symm (hn k)]
  exact h.ne' he

/-- Data of the chosen second-level triangle and its two parents.
The pure-column LP inequalities are checked separately. -/
structure Round (L I : Type) [Fintype I] where
  label : Fin 3 → L
  cv : Fin 3 → Prob (Fin 3)
  cw : Fin 3 → Prob (Fin 3)
  l₂ : Prob (Fin 3)
  π₁ : Fin 3 → Game.Dist (I × Bool)
  π₂ : Fin 3 → Game.Dist (I × Bool)

namespace Round

variable (c : Round L I)

def l₁ := mix c.l₂ c.cw
def l₀ := mix c.l₁ c.cv
def globalWeights := push c.l₀ c.label
def a (k : Fin 3) := Game.slope (c.π₁ k)
def b (k : Fin 3) := Game.slope (c.π₂ k)
def u₁ (k : Fin 3) := prob (Game.normalize (c.π₁ k))
def u₂ (k : Fin 3) := prob (Game.normalize (c.π₂ k))
def u := mix c.l₁ c.u₁
def v := mix c.l₂ c.u₂
def x (vertex : L → Label) : Label :=
  fun i => mean c.l₀ (fun k => vertex (c.label k) i)

/-- Pairwise diameter in the original triangle, two local grid cells
and the two affine equations of the fixed point. -/
structure Valid (vertex : L → Label) (Δ : ℝ) : Prop where
  diameter : ∀ k k' i, |vertex (c.label k) i - vertex (c.label k') i| ≤ Δ
  first : GridCell (1 / 10^18) c.cv
  second : GridCell (1 / 10^18) c.cw
  fixA : mean c.l₁ c.a = c.x vertex 0
  fixB : mean c.l₂ c.b = c.x vertex 1

theorem near {vertex : L → Label} {Δ : ℝ} (hc : c.Valid vertex Δ)
    (l : L) (hl : 0 < c.globalWeights.w l) (i : Fin 2) :
    |c.x vertex i - vertex l i| ≤ Δ := by
  obtain ⟨k, rfl⟩ := push_support hl
  unfold x
  rw [← mean_const c.l₀ (vertex (c.label k) i)]
  exact Freeze.avg_dist (law c.l₀) (fun j _ => hc.diameter j k i)

end Round

/-- The only game data stored apart from the selected triangles is
the initial row. The matrices are common to all the tests. -/
structure Run (L I : Type) [Fintype I] (T : ℕ) where
  anchor : Game.Dist I
  vertex : L → Label
  step : Fin T → Round L I

namespace Run
variable (H : Run L I T)

def weights : History.Weights L T where
  w s := if h : s - 1 < T then (H.step ⟨s - 1, h⟩).globalWeights.w else fun _ => 0
  nonneg := by
    intro s hs ht
    rw [dif_pos (show s - 1 < T by omega)]
    exact Prob.nonneg _
  total := by
    intro s hs ht
    rw [dif_pos (show s - 1 < T by omega)]
    exact Prob.mass _

def x (s : ℕ) : Label :=
  if h : s - 1 < T then (H.step ⟨s - 1, h⟩).x H.vertex else fun _ => 0

def u : State T → Game.Dist I := Fin.cases H.anchor fun t => asDist (H.step t).u
def v : State T → Game.Dist I := Fin.cases H.anchor fun t => asDist (H.step t).v

/-- The window lengths, root rows, two feedback sequences and the
completed history all come from this same run. -/
def data : Data L I T windows where
  weights := H.weights
  n i := Windows.len base i.val
  hK := by norm_num [windows]
  hn i := pow_pos (by norm_num [base]) _
  vertex := H.vertex
  x := H.x
  anchor := H.anchor.w
  u s := (H.u s).w
  v s := (H.v s).w
  ha := ⟨H.anchor.nn, H.anchor.total⟩
  hu s := ⟨(H.u s).nn, (H.u s).total⟩
  hv s := ⟨(H.v s).nn, (H.v s).total⟩

theorem weights_step (t : Fin T) :
    H.data.weights.w (t.val+1) = (H.step t).globalWeights.w := by
  simp only [data, weights, Nat.add_sub_cancel, dif_pos t.isLt]

theorem x_step (t : Fin T) :
    H.data.x (t.val+1) = (H.step t).x H.vertex := by
  simp only [data, x, Nat.add_sub_cancel, dif_pos t.isLt]

theorem u_step (t : Fin T) : H.data.u t.succ = (H.step t).u.w := by
  simp only [data, u, Fin.cases_succ, asDist]

theorem v_step (t : Fin T) : H.data.v t.succ = (H.step t).v.w := by
  simp only [data, v, Fin.cases_succ, asDist]

theorem near {Δ : ℝ} (hv : ∀ t, (H.step t).Valid H.vertex Δ) :
    History.Near H.data.weights H.data.x H.data.vertex Δ := by
  rintro (_ | s) hs ht l hl i
  · exact (lt_irrefl 0 hs).elim
  let t : Fin T := ⟨s, ht⟩
  rw [H.weights_step t] at hl
  rw [H.x_step t]
  exact (H.step t).near (hv t) l hl i

end Run

/-- Conditional prediction at one original vertex, before drawing a
label. Its law is the one in (6), including the offset starting at zero. -/
def prediction (d : Data L I T K) (t : Fin T) (l : L) : Prob I :=
  let w := event d (show t.val + 1 ≤ T from t.isLt)
  let f := Freeze.predRow (w.μ l) w.anchor w.u w.v (Freeze.gamma (w.X l) (w.Y l))
    (fun i => Freeze.masked (w.X l) (w.Y l) (w.scale i))
  let h : Freeze.Prob f := Freeze.prob_blendRow (Freeze.gamma_unit _ _) w.ha
    (Freeze.prob_mix (w.hμ l) fun i =>
      Freeze.prob_blendRow (Freeze.masked_unit _ _ _) (w.hv i) (w.hu i))
  ⟨f, h.1, h.2⟩

theorem prediction_buffer (d : Data L I T K) (t : Fin T) (l : L) (i : I) :
    (prediction d t l).w i =
      buffer (transition d.weights) d.n (d.anchor i)
        (Freeze.gamma (d.vertex l 0) (d.vertex l 1))
        (signal (fun j => d.u j i) (fun j => d.v j i)
          (fun k => Freeze.masked (d.vertex l 0) (d.vertex l 1) (scale k)))
        (history d.weights t.val l) := by
  rw [buffer_eq_pred]
  rfl

namespace Run
variable (H : Run L I T)

def p (t : Fin T) (k : Fin 3) := prediction H.data t ((H.step t).label k)

def played (t : Fin T) := mix (H.step t).l₀ (H.p t)

/-- The three-vertex prediction used by the nested LPs is exactly the
actual prediction used for all mixed comparison columns in the reduction. -/
theorem actual_eq (t : Fin T) :
    actual H.data t.val = (H.played t).w := by
  funext i
  rw [actual_eq_event H.data (show t.val + 1 ≤ T from t.isLt)]
  change Freeze.avg (H.data.weights.w (t.val+1))
    (fun l => (prediction H.data t l).w i) = _
  rw [H.weights_step]
  exact push_mean (H.step t).l₀ (H.step t).label (fun l => (prediction H.data t l).w i)

def firstInput (t : Fin T) (k : Fin 3) := mix ((H.step t).cv k) (H.p t)
def secondInput (t : Fin T) (k : Fin 3) := mix ((H.step t).cw k) (H.step t).u₁

end Run

variable [Nonempty J] {A B : I → J → ℝ}

/-- The maximum in the interpolation estimates is attained by the
same pure column that the finite game calls a best response. -/
theorem best_eq (B : I → J → ℝ) (p : Prob I) :
    best B p = Game.best (Game.flipM B) (asDist p) := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ (fun j _ => Game.le_best (Game.flipM B) (asDist p) j)
  · exact Finset.le_sup' (fun j => mean p fun i => B i j)
      (Finset.mem_univ (Game.br (Game.flipM B) (asDist p)))

/-- The strict dual constraint on the original zero-sum matrix D for
the prescribed LP record. No normalized feedback inequality is assumed. -/
def Dual (A B : I → J → ℝ) (p : Prob I) (π : Game.Dist (I × Bool)) : Prop :=
  ∀ j, Game.r < Game.avg π (fun k => Game.D A B (asDist p) k j)

theorem dual_slack {p : Prob I} {π : Game.Dist (I × Bool)} (h : Dual A B p π)
    (e : Prob J) :
    0 < slack A B Game.r p (prob (Game.normalize π)) (Game.slope π) e := by
  rw [slack, best_eq]
  exact sub_pos.mpr ((Game.feedback_of_dual A B (asDist p) π h).2.2 (asDist e))

theorem slope_of_range {z : ℝ} (h : Game.q ≤ z ∧ z ≤ Game.L) :
    Endgame.slope z :=
  ⟨h.1, h.2.trans_eq Game.L_eq.1⟩

theorem error_bound : err Game.L (1 / 10^18) ≤ 3 / 10^17 := by
  norm_num [err, Game.L, Game.R, Game.r]


/-- Mixed columns are the comparison indices for `Reduction.Input`.
Evaluating one such index on a row is the original matrix payoff. -/
def column (B : I → J → ℝ) (e : Game.Dist J) (i : I) := Game.avg e (B i)

omit [Nonempty J] in
theorem payoff (B : I → J → ℝ) (p : Game.Dist I) (e : Game.Dist J) :
    Freeze.avg p.w (column B e) = Game.pay B p e := rfl

theorem payoff_le_best (B : I → J → ℝ) (p : Game.Dist I) (e : Game.Dist J) :
    Game.pay B p e ≤ Game.best (Game.flipM B) p := by
  rw [← Game.pay_flip]
  exact Game.avg_upper e (Game.le_best _ _)

theorem payoff_best (B : I → J → ℝ) (p : Game.Dist I) :
    Game.best (Game.flipM B) p =
      Game.pay B p (Game.point (Game.br (Game.flipM B) p)) := by
  rw [← Game.pay_flip, Game.pay, Game.avg_point]
  rfl

theorem best_unit (hB : Game.Box B) (p : Game.Dist I) :
    Freeze.InUnit (Game.best (Game.flipM B) p) :=
  ⟨Game.avg_lower p (fun i => (hB i _).1), Game.best_le (Game.box_flip hB) p⟩

namespace Run
variable (H : Run L I T)

/-- The actual best reply takes the anchor at state 0. -/
def M (B : I → J → ℝ) : State T → ℝ :=
  Fin.cases (Game.best (Game.flipM B) H.anchor)
    fun t => Game.best (Game.flipM B) (asDist (H.played t))

def N (B : I → J → ℝ) (t : Fin T) :=
  Game.best (Game.flipM B) (asDist (H.step t).u)

theorem M_step (B : I → J → ℝ) (t : Fin T) :
    H.M B t.succ = Game.best (Game.flipM B) (asDist (H.played t)) := by
  simp only [M, Fin.cases_succ]

theorem M_unit (hB : Game.Box B) (s : State T) : Freeze.InUnit (H.M B s) := by
  induction s using Fin.cases with
  | zero => exact best_unit hB H.anchor
  | succ t => rw [M_step]; exact best_unit hB _

/-- Both triples of LP constraints are imposed at their own inputs. -/
structure FailedAt (A B : I → J → ℝ) (t : Fin T) : Prop where
  first : ∀ k, Dual A B (H.firstInput t k) ((H.step t).π₁ k)
  second : ∀ k, Dual A B (H.secondInput t k) ((H.step t).π₂ k)

/-- Derive (8) simultaneously for all mixed columns from the raw dual
strategies at six vertices and the two local fixed-point equalities. -/
theorem estimates (hA : Game.Box A) (hB : Game.Box B) {Δ : ℝ} (t : Fin T)
    (hc : (H.step t).Valid H.vertex Δ) (hf : H.FailedAt A B t) :
    let a := H.data.x (t.val+1) 0
    let b := H.data.x (t.val+1) 1
    Endgame.slope a ∧ Endgame.slope b ∧
    ∀ e : Game.Dist J,
      (Static.r*(1+a)-3/10^17 ≤
        (Freeze.avg (H.data.u t.succ) (column A e) -
          Freeze.avg (actual H.data t.val) (column A e)) +
        a*(H.M B t.succ - Freeze.avg (actual H.data t.val) (column B e))) ∧
      (Static.r*(1+b)-3/10^17 ≤
        (Freeze.avg (H.data.v t.succ) (column A e) -
          Freeze.avg (H.data.u t.succ) (column A e)) +
        b*(H.N B t - Freeze.avg (H.data.u t.succ) (column B e))) := by
  dsimp only
  rw [H.x_step, H.u_step, H.v_step, H.actual_eq, H.M_step]
  let c := H.step t
  have hd : (0:ℝ) ≤ 1 / 10^18 := by norm_num
  obtain ⟨ha, hb, hj⟩ := two_layers (R := A) (C := B) hA hB Game.r
    (q := Game.q) (L := Game.L) Game.q_pos.le hd c.l₀ c.l₁ c.l₂ c.cv c.cw
    (H.p t) c.u₁ c.u₂ c.a c.b
    (fun k => Game.slope_range (c.π₁ k)) (fun k => Game.slope_range (c.π₂ k))
    (grid_near hd hc.first c.l₁) (grid_near hd hc.second c.l₂)
    (fun k => dual_slack (hf.first k)) (fun k => dual_slack (hf.second k))
    hc.fixA hc.fixB
  refine ⟨slope_of_range ha, slope_of_range hb, fun e => ?_⟩
  obtain ⟨h₁,h₂⟩ := hj (prob e)
  rw [best_eq] at h₁ h₂
  exact ⟨(sub_le_sub_left error_bound _).trans h₁, (sub_le_sub_left error_bound _).trans h₂⟩

/-- Apply the pure-column reply prepared at initialization to one
maximizer at the current row. The same reply and slope work on every
mixed row, including the anchor. -/
theorem compare
    (hg : ∀ j, ∃ d z, Game.ColFeedback A B H.anchor j d z) (t : Fin T) :
    ∃ j e : Game.Dist J, ∃ z : ℝ,
      Endgame.slope z ∧ H.M B t.succ = Freeze.avg (actual H.data t.val) (column B j) ∧
      Freeze.avg H.data.anchor (column B j) - Freeze.avg H.data.anchor (column B e) ≤
        Endgame.cap z ∧
      ∀ p, Freeze.Prob p → Freeze.avg p (column B j) + z * Freeze.avg p (column A j) -
        Freeze.avg p (column B e) ≤ Static.R*z - Static.r := by
  let p := asDist (H.played t)
  let j := Game.br (Game.flipM B) p
  obtain ⟨e, z, hz, hL, hu, hcap⟩ := hg j
  refine ⟨Game.point j, e, z, slope_of_range ⟨hz, hL⟩, ?_, hcap, ?_⟩
  · rw [H.M_step, H.actual_eq]
    exact payoff_best B p
  · intro w hw
    rw [add_sub_right_comm]
    exact hu (fromLaw hw)

end Run

variable [Nonempty I]

/-- Initial row test failure and transposed column duals. The latter
can either be supplied as direct LP records or obtained from minimax. -/
def Prepared (A B : I → J → ℝ) (s : Game.Dist I) : Prop :=
  Game.Safe A s ∧
  (∀ i, Game.Fails A B (Game.point i)) ∧
  (∀ j, ∃ π, Dual (Game.flipM B) (Game.flipM A) (prob (Game.point j)) π)

theorem prepare (mc : Game.Minimax (J × Bool) I)
    {s : Game.Dist I} (hs : Game.Safe A s)
    (hi : ∀ i, Game.Fails A B (Game.point i))
    (hj : ∀ j, Game.Fails (Game.flipM B) (Game.flipM A) (Game.point j)) :
    Prepared A B s := by
  refine ⟨hs, hi, fun j => ?_⟩
  rcases mc (Game.D (Game.flipM B) (Game.flipM A) (Game.point j)) with ⟨p,hp⟩ | ⟨π,hπ⟩
  · exact ((hj j p).not_ge ((Game.fixed_iff _ _ _ _).mp hp)).elim
  · exact ⟨π,hπ⟩

theorem replies (hA : Game.Box A) (hB : Game.Box B)
    {s : Game.Dist I} (h : Prepared A B s) :
    ∀ j, ∃ d z, Game.ColFeedback A B s j d z := by
  intro j
  obtain ⟨π, hπ⟩ := h.2.2 j
  exact ⟨_, _, Game.transpose_feedback hA hB h.1
    (Game.feedback_of_dual _ _ (Game.point j) π hπ)⟩

/-- Mesh size allowed by the paper's constants. -/
def Mesh (Δ : ℝ) : Prop := 0 ≤ Δ ∧ Δ*((depth base windows : ℝ)+1) ≤ 1/10^18

theorem Run.input (H : Run L I T) (hA : Game.Box A) (hB : Game.Box B)
    (init : Prepared A B H.anchor) {Δ : ℝ} (hΔ : Mesh Δ)
    (hc : ∀ t, (H.step t).Valid H.vertex Δ)
    (hf : ∀ t, H.FailedAt A B t) :
    Reduction.Input H.data base (depth base windows) Δ (column A) (column B) (H.M B) (H.N B) := by
  have hh := fun t => H.estimates hA hB t (hc t) (hf t)
  refine {
    lengths := fun _ => rfl
    mesh := hΔ.2
    nonneg := hΔ.1
    near := H.near hc
    u₀ := rfl
    v₀ := rfl
    row := fun e i => mean_bounds (prob e) (hA i)
    col := fun e i => mean_bounds (prob e) (hB i)
    safe := init.1
    capUV := fun e _ hp => Game.mixed_cap hA hB init.2.1 (fromLaw hp) e
    best := H.M_unit hB
    bestU := fun t => (best_unit hB (asDist (H.step t).u)).2
    root := payoff_le_best B H.anchor
    bestAt := ?_
    slopeA := fun t => (hh t).1
    slopeB := fun t => (hh t).2.1
    compare := H.compare (replies hA hB init)
    first := fun t e => ((hh t).2.2 e).1
    second := fun t e => ((hh t).2.2 e).2 }
  intro t e
  rw [H.M_step, H.actual_eq]
  exact payoff_le_best B (asDist (H.played t)) e

/-- A complete failed run of the vertex LPs cannot exist for this
bimatrix game. Only the local geometry, fixed-point equations and raw
LP constraints are required in addition to the static hypothesis. -/
theorem no_failed_trace (cert : Endgame.StaticHyp windows)
    (H : Run L I T) (hT : Selection.horizon (depth base windows) (Fintype.card L) ≤ T)
    (hA : Game.Box A) (hB : Game.Box B) (init : Prepared A B H.anchor)
    {Δ : ℝ} (hΔ : Mesh Δ) (hc : ∀ t, (H.step t).Valid H.vertex Δ)
    (hf : ∀ t, H.FailedAt A B t) : False :=
  Reduction.dynamic_discrete_1794 cert hT (H.input hA hB init hΔ hc hf)

#print axioms Run.estimates
#print axioms Run.input
#print axioms no_failed_trace

section Continuation
omit [Nonempty I] [Nonempty J]

/-- Geometric fixed-point requirement, independent of game payoffs.
The same output is used wherever an LP input is repeated. Arbitrary
vertex predictions and arbitrary deterministic responses are allowed.
The conclusion concerns one nested triangle only. -/
def FixedPoint (vertex : L → Label) (Δ : ℝ) : Prop :=
  ∀ (U : Type) [Fintype U] (p : L → Prob U)
    (oracle : Prob U → Game.Dist (U × Bool)),
    ∃ c : Round L U, c.Valid vertex Δ ∧
      (∀ k, c.π₁ k = oracle (mix (c.cv k) (fun i => p (c.label i)))) ∧
      (∀ k, c.π₂ k = oracle (mix (c.cw k) c.u₁))

/-- The oracle is evaluated after taking the three vertex predictions.
The arguments for the second call use the normalized first replies. -/
def Follows (oracle : Prob I → Game.Dist (I × Bool))
    (p : L → Prob I) (c : Round L I) : Prop :=
  (∀ k, c.π₁ k = oracle (mix (c.cv k) (fun i => p (c.label i)))) ∧
  (∀ k, c.π₂ k = oracle (mix (c.cw k) c.u₁))

namespace Run
variable {H F : Run L I T} {t : Fin T}

/-- Causality for one original vertex. In particular, updating the
record of the current round cannot change its LP inputs at level one. -/
theorem prediction_prefix (ha : H.anchor = F.anchor) (hv : H.vertex = F.vertex)
    (hs : ∀ j, j < t → H.step j = F.step j) :
    prediction H.data t = prediction F.data t := by
  have hw (k : ℕ) (hk : k < t.val) : H.data.weights.w (k+1) = F.data.weights.w (k+1) := by
    let j : Fin T := ⟨k, hk.trans t.isLt⟩
    rw [H.weights_step j, F.weights_step j, hs j hk]
  have hb (k : ℕ) (hk : k ≤ t.val) :
      History.A H.data.weights k = History.A F.data.weights k := by
    induction k with
    | zero => funext l v; rw [History.A, History.A]
    | succ k ih =>
      funext l v
      rw [History.A, History.A, hw k hk, ih (Nat.le_of_succ_le hk)]
  have hG (j : State T) (hj : j.val ≤ t.val) :
      transition F.data.weights j = transition H.data.weights j := by
    funext v
    unfold transition
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      rw [Fin.val_succ, History.Q, History.Q, hw j.val hj, hb j.val (Nat.le_of_succ_le hj)]
  have hr (j : State T) (hj : j.val ≤ t.val) :
      F.data.u j = H.data.u j ∧ F.data.v j = H.data.v j := by
    cases j using Fin.cases with
    | zero => change F.anchor.w = H.anchor.w ∧ F.anchor.w = H.anchor.w; rw [ha]; exact ⟨rfl,rfl⟩
    | succ j =>
      rw [F.u_step, H.u_step, F.v_step, H.v_step, hs j hj]
      exact ⟨rfl, rfl⟩
  have hhist (l : L) :
      history H.data.weights t.val l = history F.data.weights t.val l := by
    funext j
    simp only [history, hb t.val le_rfl]
  have hanchor : H.data.anchor = F.data.anchor := congrArg Game.Dist.w ha
  have hvertex : H.data.vertex = F.data.vertex := hv
  have hn : F.data.n = H.data.n := rfl
  have ext_weights {p q : Prob I} (h : p.w = q.w) : p = q := by
    cases p; cases q; congr
  funext l
  apply ext_weights
  funext i
  rw [prediction_buffer, prediction_buffer, hn, ← hanchor, ← hvertex, ← hhist]
  symm
  refine online_buffer H.data.weights _ _ _ _ t.isLt.le l hG ?_
  intro k j hj
  simp only [signal, (hr j hj).1, (hr j hj).2]

end Run

/-- Build an entire trace by finite induction. Arbitrary future records
are allowed while filling in a prefix. The preceding theorem proves
that replacing one of these placeholders leaves every earlier test
unchanged and also preserves the current original vertex predictions. -/
theorem build_run {vertex : L → Label} {Δ : ℝ}
    (geom : FixedPoint vertex Δ) (T : ℕ) (s : Game.Dist I)
    (oracle : Prob I → Game.Dist (I × Bool)) :
    ∃ H : Run L I T, H.anchor = s ∧ H.vertex = vertex ∧
      ∀ t, (H.step t).Valid H.vertex Δ ∧ Follows oracle (prediction H.data t) (H.step t) := by
  have start : ∃ c : Round L I, c.Valid vertex Δ :=
    (geom I (fun _ => prob s) oracle).imp (fun _ h => h.1)
  have partialRun (n : ℕ) (hn : n ≤ T) :
      ∃ H : Run L I T, H.anchor = s ∧ H.vertex = vertex ∧
        ∀ t : Fin T, t.val < n →
          (H.step t).Valid H.vertex Δ ∧ Follows oracle (prediction H.data t) (H.step t) := by
    induction n with
    | zero =>
      obtain ⟨c,_⟩ := start
      exact ⟨⟨s, vertex, fun _ => c⟩, rfl, rfl, fun t ht => (Nat.not_lt_zero t.val ht).elim⟩
    | succ n ih =>
      obtain ⟨H, ha, hv, hp⟩ := ih (Nat.le_of_succ_le hn)
      let t : Fin T := ⟨n, hn⟩
      obtain ⟨c, hc, h₁, h₂⟩ := geom I (prediction H.data t) oracle
      let F : Run L I T := ⟨H.anchor, H.vertex, fun j => if j = t then c else H.step j⟩
      have prev (j : Fin T) (hj : j < t) : F.step j = H.step j := if_neg hj.ne
      have keep (j : Fin T) (hj : j ≤ t) : prediction F.data j = prediction H.data j :=
        Run.prediction_prefix rfl rfl (fun k hk => prev k (hk.trans_le hj))
      refine ⟨F, ha, hv, fun j hj => ?_⟩
      have hle : j ≤ t := Nat.le_of_lt_succ hj
      rw [keep j hle]
      rcases hle.eq_or_lt with he | hlt
      · subst j
        rw [show F.step t = c from if_pos rfl, show F.vertex = vertex from hv]
        exact ⟨hc, h₁, h₂⟩
      · rw [prev j hlt]
        exact hp j hlt
  obtain ⟨H,ha,hv,h⟩ := partialRun T le_rfl
  exact ⟨H,ha,hv,fun t => h t t.isLt⟩

end Continuation

#print axioms Run.prediction_prefix
#print axioms build_run


/-- Feasibility of the minimizer's LP on the original matrix D. -/
def Passed (A B : I → J → ℝ) (p : Prob I) : Prop :=
  ∃ e : Game.Dist J, ∀ k, Game.avg e (Game.D A B (asDist p) k) ≤ Game.r

/-- A successful LP query gives a pair at the advertised tolerance
by the weighted-regret equivalence followed by the actual repair. -/
theorem repair_pass (hA : Game.Box A) (hB : Game.Box B)
    {p : Prob I} (h : Passed A B p) : ∃ u e, Game.Nash A B u e := by
  obtain ⟨y, hy⟩ := h
  exact Game.repair hA hB (asDist p) y ((Game.fixed_iff _ _ _ _).mp hy)

omit [Nonempty I] in
theorem incompatible {p : Prob I} {π : Game.Dist (I × Bool)} (h : Dual A B p π) :
    ¬ Passed A B p := by
  rintro ⟨e, he⟩
  have hr : Game.r < Game.pay (Game.D A B (asDist p)) π e :=
    (Game.avg_strict e h).trans_eq (Game.pay_cols _ _ _)
  exact hr.not_ge (Game.avg_upper π he)

/-- Fill the response function even on queries which would exit.
Those dummy entries will never be needed for a failed test. -/
theorem oracle_exists (A B : I → J → ℝ) :
    ∃ oracle : Prob I → Game.Dist (I × Bool),
      ∀ p, Passed A B p ∨ Dual A B p (oracle p) := by
  have test (p : Prob I) : ∃ π, Passed A B p ∨ Dual A B p π := by
    rcases Game.finite_minimax _ _ (Game.D A B (asDist p)) with h | ⟨π,hπ⟩
    · exact ⟨Game.point (Classical.arbitrary I, false), Or.inl h⟩
    · exact ⟨π, Or.inr hπ⟩
  exact ⟨fun p => (test p).choose, fun p => (test p).choose_spec⟩

namespace Run

/-- A second-layer test is used only if every needed first-layer LP
has a dual response. -/
def Hit (H : Run L I T) (A B : I → J → ℝ) (t : Fin T) : Prop :=
  (∃ k, Passed A B (H.firstInput t k)) ∨
  ((∀ k, Dual A B (H.firstInput t k) ((H.step t).π₁ k)) ∧
    ∃ k, Passed A B (H.secondInput t k))

omit [Nonempty I] in
theorem outcome (H : Run L I T) {oracle : Prob I → Game.Dist (I × Bool)}
    (ho : ∀ p, Passed A B p ∨ Dual A B p (oracle p))
    (t : Fin T) (hf : Follows oracle (prediction H.data t) (H.step t)) :
    H.Hit A B t ∨ H.FailedAt A B t := by
  by_cases h : ∃ k, Passed A B (H.firstInput t k)
  · exact Or.inl (Or.inl h)
  have h₁ (k) : Dual A B (H.firstInput t k) ((H.step t).π₁ k) := by
    rw [hf.1 k]
    exact (ho _).resolve_left (fun hk => h ⟨k,hk⟩)
  by_cases g : ∃ k, Passed A B (H.secondInput t k)
  · exact Or.inl (Or.inr ⟨h₁,g⟩)
  refine Or.inr ⟨h₁, fun k => ?_⟩
  rw [hf.2 k]
  exact (ho _).resolve_left (fun hk => g ⟨k,hk⟩)

theorem hit_repair {H : Run L I T} {t : Fin T} (hA : Game.Box A) (hB : Game.Box B)
    (h : H.Hit A B t) : ∃ p y, Game.Nash A B p y := by
  rcases h with ⟨_,h⟩ | ⟨_,_,h⟩ <;> exact repair_pass hA hB h

end Run

/-- Recorded vertex tests have an earliest success, with valid raw LP
certificates on all earlier rounds. This conclusion applies to *any*
consistent oracle and any choice of valid local fixed points. -/
theorem first_success (cert : Endgame.StaticHyp windows)
    (H : Run L I T) (hT : Selection.horizon (depth base windows) (Fintype.card L) ≤ T)
    (hA : Game.Box A) (hB : Game.Box B) (init : Prepared A B H.anchor)
    {Δ : ℝ} (hΔ : Mesh Δ) (hc : ∀ t, (H.step t).Valid H.vertex Δ)
    {oracle : Prob I → Game.Dist (I × Bool)}
    (ho : ∀ p, Passed A B p ∨ Dual A B p (oracle p))
    (hf : ∀ t, Follows oracle (prediction H.data t) (H.step t)) :
    ∃ t, (∀ j, j < t → H.FailedAt A B j) ∧ H.Hit A B t := by
  classical
  have he := not_forall.mp (no_failed_trace cert H hT hA hB init hΔ hc)
  let S := Finset.univ.filter fun t => ¬ H.FailedAt A B t
  have hn : S.Nonempty := by
    obtain ⟨t,ht⟩ := he
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩⟩
  obtain ⟨t,ht,hmin⟩ := Finset.exists_min_image S id hn
  refine ⟨t, ?_, (H.outcome ho t (hf t)).resolve_right (Finset.mem_filter.mp ht).2⟩
  intro j hj
  by_contra h
  exact hj.not_ge (hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))

/-- Starting with just the anchor and the initial test results, construct
the recorded prefix and certify a successful vertex by the horizon. -/
theorem successful_vertex (cert : Endgame.StaticHyp windows)
    {vertex : L → Label} {Δ : ℝ} (hΔ : Mesh Δ) (geom : FixedPoint vertex Δ)
    (hT : Selection.horizon (depth base windows) (Fintype.card L) ≤ T)
    (hA : Game.Box A) (hB : Game.Box B) {s : Game.Dist I} (init : Prepared A B s) :
    ∃ H : Run L I T, H.anchor = s ∧ H.vertex = vertex ∧
      (∀ t, (H.step t).Valid H.vertex Δ) ∧
      ∃ t, (∀ j, j < t → H.FailedAt A B j) ∧ H.Hit A B t := by
  obtain ⟨oracle,ho⟩ := oracle_exists A B
  obtain ⟨H, ha, hv, hh⟩ := build_run geom T s oracle
  have hc := fun t => (hh t).1
  exact ⟨H, ha, hv, hc, first_success cert H hT hA hB (ha.symm ▸ init)
    hΔ hc ho (fun t => (hh t).2)⟩

theorem safe_game (cert : Endgame.StaticHyp windows)
    {vertex : L → Label} {Δ : ℝ} (hΔ : Mesh Δ) (geom : FixedPoint vertex Δ)
    (hA : Game.Box A) (hB : Game.Box B) {s : Game.Dist I} (hs : Game.Safe A s)
    (hi : ∀ i, Game.Fails A B (Game.point i))
    (hj : ∀ j, Game.Fails (Game.flipM B) (Game.flipM A) (Game.point j)) :
    ∃ p y, Game.Nash A B p y := by
  have init := prepare (Game.finite_minimax _ _) hs hi hj
  obtain ⟨H, _, _, _, t, _, hit⟩ := successful_vertex cert hΔ geom le_rfl hA hB init
  exact Run.hit_repair hA hB hit

/-- Finite bimatrix result conditional on the static inequality and
the geometric fixed-point requirement. Both player orderings, all
initial tests and the final regret repair are included. -/
theorem game_1794 (cert : Endgame.StaticHyp windows)
    {vertex : L → Label} {Δ : ℝ} (hΔ : Mesh Δ) (geom : FixedPoint vertex Δ)
    (hA : Game.Box A) (hB : Game.Box B) :
    ∃ p y, Game.Nash A B p y := by
  rcases Game.safety_test_finite hA hB with h | hs
  · exact h
  rcases Game.pure_tests hA hB with h | hi
  · exact h
  rcases Game.pure_tests (Game.box_flip hB) (Game.box_flip hA) with ⟨y,p,h₁,h₂⟩ | hj
  · exact ⟨p,y,h₂,h₁⟩
  rcases hs with ⟨s,hs⟩ | ⟨s,hs⟩
  · exact safe_game cert hΔ geom hA hB hs hi hj
  · obtain ⟨y,p,h₁,h₂⟩ := safe_game cert hΔ geom (Game.box_flip hB) (Game.box_flip hA) hs hj hi
    exact ⟨p,y,h₂,h₁⟩

#print axioms first_success
#print axioms successful_vertex
#print axioms game_1794

end Stitch.Application
end

