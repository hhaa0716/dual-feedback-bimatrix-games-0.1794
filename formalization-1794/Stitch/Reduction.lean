import Stitch.Evaluate
import Stitch.Density

/-!
Dynamic reduction from the two inequalities (8) before any parameter freezing.
J may include all mixed columns. All columns test the same actual sequence
of distributions and the same two best-response values at each real event.
-/
namespace Stitch.Reduction
noncomputable section
open Prediction Endgame Static Freeze Selection
variable {L U J : Type*} [Fintype L] [Fintype U] {T K : ℕ}

def axis (z : Label) (i : Bool) := z (if i then 1 else 0)

structure Input (d : Data L U T K) (B D : ℕ) (Δ : ℝ) (P C : J → U → ℝ)
    (M : State T → ℝ) (N : Fin T → ℝ) : Prop where
  lengths : ∀ i : Fin K, d.n i = Windows.len B i.val
  mesh : Δ*((D:ℝ)+1) ≤ 1/10^18
  nonneg : 0 ≤ Δ
  near : History.Near d.weights d.x d.vertex Δ
  u₀ : d.u 0 = d.anchor
  v₀ : d.v 0 = d.anchor
  row : ∀ j t, InUnit (P j t)
  col : ∀ j t, InUnit (C j t)
  safe : ∀ j, r ≤ avg d.anchor (P j)
  capUV : ∀ j p, Prob p → avg p (P j) + avg p (C j) ≤ 2-q
  best : ∀ t, InUnit (M t)
  bestU : ∀ t, N t ≤ 1
  root : ∀ j, avg d.anchor (C j) ≤ M 0
  bestAt : ∀ (t : Fin T) j, avg (actual d t.val) (C j) ≤ M t.succ
  slopeA : ∀ t : Fin T, slope (d.x (t.val+1) 0)
  slopeB : ∀ t : Fin T, slope (d.x (t.val+1) 1)
  compare : ∀ s : Fin T, ∃ j e : J, ∃ z : ℝ,
    slope z ∧ M s.succ = avg (actual d s.val) (C j) ∧
    avg d.anchor (C j) - avg d.anchor (C e) ≤ cap z ∧
    ∀ p, Prob p → avg p (C j) + z*avg p (P j) - avg p (C e) ≤ R*z-r

  first : ∀ (t : Fin T) j, let a := d.x (t.val+1) 0;
    r*(1+a)-3/10^17 ≤
      (avg (d.u t.succ) (P j) - avg (actual d t.val) (P j)) +
      a*(M t.succ - avg (actual d t.val) (C j))
  second : ∀ (t : Fin T) j, let b := d.x (t.val+1) 1;
    r*(1+b)-3/10^17 ≤
      (avg (d.v t.succ) (P j) - avg (d.u t.succ) (P j)) +
      b*(N t - avg (d.u t.succ) (C j))

variable {d : Data L U T K} {B D : ℕ} {Δ : ℝ} {P C : J → U → ℝ}
  {M : State T → ℝ} {N : Fin T → ℝ}
  (h : Input d B D Δ P C M N)

theorem slope_ends {a : ℝ} (ha : slope a) : 0 ≤ a ∧ a ≤ 8206/1794 :=
  ⟨(by norm_num [q, R, r] : (0:ℝ) ≤ q).trans ha.1,
    ha.2.trans (by norm_num [q, R, r])⟩

theorem rate : r = 1794/10000 := by norm_num [r]

def negZ (d : Data L U T K) (B : ℕ) (M : State T → ℝ)
    (s : Fin T) (p c : U → ℝ) :=
  let a := d.x (s.val+1) 0
  let b := d.x (s.val+1) 1
  Slot.cost (full d.weights) B K r a (g a b) (mixMass a b)
    (avg (d.u 0) p) (avg (d.u 0) c) (mixAt K a b) M
    (fun t => avg (d.u t) p) (fun t => avg (d.u t) c)
    (fun t => avg (d.v t) p) (fun t => avg (d.v t) c)

include h

theorem costs (s : Fin T) (j : J) :
    LocalBound D Δ (fun t => axis (d.x t)) s (negZ d B M s (P j) (C j)) ∧
    LocalBound D Δ (fun t => axis (d.x t)) s (fun v =>
      Means.violation (d.x (s.val+1) 1) (avg (d.u v) (P j))
        (avg (d.u v) (C j)) (avg (d.v v) (P j))) := by
  let X := d.x (s.val+1)
  obtain ⟨ha, hL⟩ := slope_ends (h.slopeA s)
  obtain ⟨hb, hL'⟩ := slope_ends (h.slopeB s)
  have identity (v : State T) :
      negZ d B M s (P j) (C j) v =
        -((avg (d.u v) (P j) - avg (fixed d v X) (P j)) +
          X 0 * (M v - avg (fixed d v X) (C j)) - (1794/10000)*(1+X 0)) := by
    rw [Evaluate.fixed_avg d B h.lengths, Evaluate.fixed_avg d B h.lengths]
    simp only [negZ, Slot.cost, h.u₀, rate, X]
    ring
  have root := root_exact (X := avg d.anchor (P j)) ha hL hb hL' (h.root j) (avg_unit d.ha (h.col j)).2
  have real (t : Fin T) (hd : ∀ i, |axis X i - axis (d.x (t.val+1)) i| ≤ 2*(D:ℝ)*Δ) :
      negZ d B M s (P j) (C j) t.succ ≤ ε ∧
      Means.violation (X 1) (avg (d.u t.succ) (P j))
        (avg (d.u t.succ) (C j)) (avg (d.v t.succ) (P j)) ≤ ε := by
    have h₁ := h.first t j
    have h₂ := h.second t j
    have h₃ := h.bestAt t j
    have ht : t.val+1 ≤ T := t.isLt
    simp only [actual_eq_event d ht, rate] at h₁ h₂ h₃
    have hh := (event d ht).freeze_event (event_near d h.near ht)
      (A := X 0) (b := X 1) (hd false) (hd true) (Nat.cast_nonneg D)
      h.nonneg h.mesh le_rfl ha hL (slope_ends (h.slopeB t)).1 (h.row j) (h.col j)
      h₃ (h.best t.succ).2 (h.bestU t) (avg_unit (d.hu t.succ) (h.col j)) h₁ h₂
    rw [identity]
    have he : fixed d t.succ X = (event d ht).frozen (X 0) (X 1) := fixed_eq_event d ht X
    rw [he]
    refine ⟨neg_le.mpr hh.1, ?_⟩
    unfold Means.violation R ε
    rw [rate]
    linarith only [hh.2]
  refine ⟨⟨?_, fun t hd => (real t hd).1⟩, ⟨?_, fun t hd => (real t hd).2⟩⟩
  · rw [identity, fixed_root d h.u₀ h.v₀, h.u₀]
    exact neg_le.mpr root.1
  · simp only [Means.violation, h.u₀, h.v₀, R, rate]
    linarith only [root.2]


theorem event_exists (s : Fin T) :
    Nonempty (Endgame.Event d.weights B K D Δ (fun t => axis (d.x t)) M s) := by
  obtain ⟨j, e, z, hz, hbest, hcap, hcomp⟩ := h.compare s
  let f : State T → V8 := fun t =>
    ⟨avg (d.u t) (P j), avg (d.u t) (C j), avg (d.v t) (P j), avg (d.v t) (C j),
     avg (d.u t) (P e), avg (d.u t) (C e), avg (d.v t) (P e), avg (d.v t) (C e)⟩
  obtain ⟨hj₁, hj₂⟩ := costs h s j
  obtain ⟨hd₁, hd₂⟩ := costs h s e
  refine ⟨⟨z, f, hz, h.slopeA s, h.slopeB s, ?_, ?_, ?_, ?_, ?_, ?_,
    hj₁, hd₁, hj₂, hd₂⟩⟩
  · intro t
    exact ⟨avg_unit (d.hu t) (h.row j), avg_unit (d.hu t) (h.col j),
      avg_unit (d.hv t) (h.row j), avg_unit (d.hv t) (h.col j),
      avg_unit (d.hu t) (h.row e), avg_unit (d.hu t) (h.col e),
      avg_unit (d.hv t) (h.row e), avg_unit (d.hv t) (h.col e)⟩
  · intro t
    exact ⟨hcomp _ (d.hu t), hcomp _ (d.hv t), h.capUV j _ (d.hv t), h.capUV e _ (d.hv t)⟩
  · simpa only [f, h.u₀] using h.safe j
  · simpa only [f, h.u₀] using h.safe e
  · simpa only [f, h.u₀] using hcap
  · have ht : s.val+1 ≤ T := s.isLt
    let X := d.x (s.val+1)
    have bound : |avg (actual d s.val) (C j) - avg (fixed d s.succ X) (C j)| ≤ 2*Δ := by
      have he : fixed d s.succ X = (event d ht).frozen (X 0) (X 1) := fixed_eq_event d ht X
      rw [actual_eq_event d ht, he]
      exact ((event d ht).payoff_bounds (event_near d h.near ht)
        (A := X 0) (b := X 1) (D := 0)
        (by simp [X]) (by simp [X]) (h.col j)).1
    rw [← hbest, Evaluate.fixed_avg d B h.lengths] at bound
    have hb := sub_le_iff_le_add'.mp (abs_le.mp bound).2
    simp only [f, h.u₀]
    exact hb

#print axioms costs
#print axioms event_exists
end


open Prediction Endgame Selection
/-- From the actual two-step, unfrozen feedback estimates, the starting
column comparisons, and the integral form of (5), no full failed trace
exists by the horizon of the paper. -/
theorem dynamic_1794 {L U J : Type*} [Fintype L] [Fintype U] {T : ℕ}
    {d : Data L U T windows} {Δ : ℝ} {P C : J → U → ℝ}
    {M : State T → ℝ} {N : Fin T → ℝ}
    (cert : Density.IntegralHyp windows)
    (hT : horizon (depth base windows) (Fintype.card L) ≤ T)
    (h : Input d base (depth base windows) Δ P C M N) : False := by
  apply no_failed_run_1794 d.weights Δ (fun t => axis (d.x t)) M hT
    h.nonneg h.mesh h.best (fun l => axis (d.vertex l)) _ (Density.discrete cert)
  · exact fun s => Classical.choice (event_exists h s)
  · intro t ht hT' l hl i
    exact h.near ht hT' l hl (if i then 1 else 0)

#print axioms dynamic_1794
theorem dynamic_discrete_1794 {L U J : Type*} [Fintype L] [Fintype U] {T : ℕ}
    {d : Data L U T windows} {Δ : ℝ} {P C : J → U → ℝ}
    {M : State T → ℝ} {N : Fin T → ℝ}
    (cert : Endgame.StaticHyp windows)
    (hT : horizon (depth base windows) (Fintype.card L) ≤ T)
    (h : Input d base (depth base windows) Δ P C M N) : False := by
  apply no_failed_run_1794 d.weights Δ (fun t => axis (d.x t)) M hT
    h.nonneg h.mesh h.best (fun l => axis (d.vertex l)) _ cert
  · exact fun s => Classical.choice (event_exists h s)
  · intro t ht hT' l hl i
    exact h.near ht hT' l hl (if i then 1 else 0)


#print axioms dynamic_discrete_1794
end Stitch.Reduction

