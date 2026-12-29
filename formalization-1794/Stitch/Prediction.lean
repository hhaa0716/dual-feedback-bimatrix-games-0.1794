import Stitch.History
import Stitch.Windows
import Stitch.Freeze
import Mathlib.Algebra.BigOperators.Fin

/-!
# Online and frozen predictions (dynamic.md §§3–5)

All identities hold coordinatewise, or after applying any scalar payoff test.
State zero belongs to the state space. Cell i : Fin K is cell i.val + 1 in
the manuscript. The h summand of the buffer uses h transitions after drawing
from the buffer. Starting at the current event takes one extra transition.
-/

namespace Stitch.Prediction
noncomputable section

open Finset History Windows

variable {L : Type*} [Fintype L] {T K : ℕ}
abbrev State (T : ℕ) := Fin (T + 1)

variable (W : Weights L T)

/-- The completed transition on exactly the states 0,...,T. -/
def transition (s v : State T) := Q W s.val v.val

/-- History held just before event t+1. -/
def history (t : ℕ) (l : L) (v : State T) := A W t l v.val

theorem transition_prob (s : State T) : Freeze.Prob (transition W s) := by
  refine ⟨fun v => Q_nonneg W (Nat.le_of_lt_succ s.isLt) v.val, ?_⟩
  exact (Fin.sum_univ_eq_sum_range (Q W s.val) _).trans
    (Q_row W (Nat.le_of_lt_succ s.isLt))

theorem history_prob {t : ℕ} (ht : t ≤ T) (l : L) : Freeze.Prob (history W t l) := by
  refine ⟨fun v => buffer_nonneg W ht l v.val, ?_⟩
  exact (Fin.sum_univ_eq_sum_range (A W t l) _).trans (buffer_sum W ht l)

theorem transition_mix {t : ℕ} (ht : t + 1 ≤ T) :
    transition W ⟨t + 1, Nat.lt_succ_of_le ht⟩ =
      Freeze.mix (W.w (t + 1)) (history W t) := by
  funext v
  simp only [transition, Q, Freeze.mix, Freeze.avg, history]

/-- The action used in the window estimates is exactly multiplication by
the matrix powers from History. -/
theorem run_eq_power (f : State T → ℝ) (h : ℕ) (s : State T) :
    run (transition W) f h s = ∑ v : State T, power W h s.val v.val * f v := by
  induction h generalizing s with
  | zero => simp [run, power, Fin.val_inj, ite_mul]
  | succ h ih =>
    have step (v : State T) :
        power W (h+1) s.val v.val =
          ∑ u : State T, transition W s u * power W h u.val v.val := by
      rw [power_succ_left W h (Nat.le_of_lt_succ s.isLt)]
      exact (Fin.sum_univ_eq_sum_range (fun u => Q W s.val u * power W h u v.val) _).symm
    rw [run]
    simp only [ih, step, sum_mul, mul_sum, mul_assoc]
    rw [sum_comm]

variable (n : Fin K → ℕ) (a γ : ℝ) (w : Fin K → State T → ℝ)

/-- Equation (6) for an arbitrary buffer H and arbitrary completion G. -/
def buffer (G : State T → State T → ℝ) (n : Fin K → ℕ)
    (a γ : ℝ) (w : Fin K → State T → ℝ) (H : State T → ℝ) :=
  γ * a + (1 - γ) / K * ∑ i, (∑ h ∈ range (n i), ∑ v, H v * run G (w i) h v) / n i

/-- Section 5, with window i running from 1 through n i inclusive. -/
def frozen (s : State T) :=
  γ * a + (1 - γ) / K * ∑ i, window (transition W) (n i) (w i) s

theorem frozen_eq_buffer (s : State T) :
    frozen W n a γ w s = buffer (transition W) n a γ w (transition W s) := by
  simp only [frozen, window, Windows.avg, buffer, run]

/-- The pre-update mixture (7), evaluated with one common parameter,
gives the positive-time windows with that same parameter. -/
theorem mixed_buffer_eq_frozen {t : ℕ} (ht : t + 1 ≤ T) :
    buffer (transition W) n a γ w (Freeze.mix (W.w (t+1)) (history W t)) =
      frozen W n a γ w ⟨t + 1, Nat.lt_succ_of_le ht⟩ := by
  rw [frozen_eq_buffer, transition_mix W ht]

theorem run_root (f : State T → ℝ) (h : ℕ) :
    run (transition W) f h 0 = f 0 := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [run]
    simpa [transition, Q, ite_mul, Fin.val_eq_zero_iff] using ih

theorem frozen_root (hK : 0 < K) (hn : ∀ i, 0 < n i) (hw : ∀ i, w i 0 = a) :
    frozen W n a γ w 0 = a := by
  have hwin (i : Fin K) : window (transition W) (n i) (w i) 0 = a := by
    simp only [window, Windows.avg, run_root, hw, sum_const, card_range, nsmul_eq_mul]
    rw [mul_comm, mul_div_cancel_right₀ _ (Nat.cast_pos.mpr (hn i)).ne']
  simp only [frozen, hwin, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, div_mul_cancel₀ _ (Nat.cast_pos.mpr hK).ne']
  ring

/-- Changing future rows of the transition and future entries of the signal
does not affect any power applied at an already recorded state. -/
theorem run_prefix {t : ℕ} {G : State T → State T → ℝ} {f g : State T → ℝ}
    (hG : ∀ u : State T, u.val ≤ t → G u = transition W u)
    (hf : ∀ u : State T, u.val ≤ t → g u = f u)
    (h : ℕ) (s : State T) (hs : s.val ≤ t) :
    run G g h s = run (transition W) f h s := by
  induction h generalizing s with
  | zero => exact hf s hs
  | succ h ih =>
    simp only [run, hG s hs]
    refine sum_congr rfl fun v _ => ?_
    by_cases hv : v.val ≤ t
    · rw [ih v hv]
    · rw [show transition W s v = 0 from
        Q_future W (Nat.le_of_lt_succ s.isLt) (hs.trans_lt (lt_of_not_ge hv))]
      simp

/-- In particular equation (6) can be computed before row t+1 and its
feedback exist, with arbitrary placeholders for all unknown entries. -/
theorem online_buffer {t : ℕ} (ht : t ≤ T) (l : L)
    {G : State T → State T → ℝ} {g : Fin K → State T → ℝ}
    (hG : ∀ u : State T, u.val ≤ t → G u = transition W u)
    (hg : ∀ i (u : State T), u.val ≤ t → g i u = w i u) :
    buffer G n a γ g (history W t l) = buffer (transition W) n a γ w (history W t l) := by
  unfold buffer
  congr 2
  refine sum_congr rfl fun i _ => ?_
  congr 1
  refine sum_congr rfl fun h _ => sum_congr rfl fun v _ => ?_
  by_cases hv : v.val ≤ t
  · rw [run_prefix W hG (hg i) h v hv]
  · rw [show history W t l v = 0 from A_future W ht (lt_of_not_ge hv) l]
    simp

/-- The law used in Freeze.pred, marginalizing out the offset h.
Its outcome is a pair (window index, past state). -/
def joint (H : State T → ℝ) (x : Fin K × State T) :=
  (∑ h ∈ range (n x.1), ∑ u : State T, H u * power W h u.val x.2.val) / n x.1 / K

private theorem sum_quot {ι : Type*} (s : Finset ι) (f : ι → ℝ) (b : ℝ) :
    (∑ i ∈ s, f i / b) = (∑ i ∈ s, f i) / b := by
  simp only [div_eq_mul_inv, ← sum_mul]

theorem joint_test (H : State T → ℝ) :
    Freeze.avg (joint W n H) (fun x => w x.1 x.2) =
      (∑ i, (∑ h ∈ range (n i), ∑ u, H u * run (transition W) (w i) h u) / n i) / K := by
  unfold Freeze.avg
  rw [Fintype.sum_prod_type]
  simp only [joint, div_mul_eq_mul_div, sum_quot]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  congr 1
  simp only [sum_mul, run_eq_power, mul_sum, mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem joint_prob {H : State T → ℝ} (hH : Freeze.Prob H)
    (hK : 0 < K) (hn : ∀ i, 0 < n i) : Freeze.Prob (joint W n H) := by
  constructor
  · intro x
    refine div_nonneg (div_nonneg ?_ (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    exact sum_nonneg fun h _ => sum_nonneg fun u _ =>
      mul_nonneg (hH.1 u) (power_nonneg W h u.val x.2.val)
  · have hc (h : ℕ) (u : State T) : run (transition W) (fun _ => 1) h u = 1 := by
      rw [run_eq_power]
      simp only [mul_one]
      exact (Fin.sum_univ_eq_sum_range (power W h u.val) _).trans
        (power_row W h (Nat.le_of_lt_succ u.isLt))
    have ht := joint_test W n (fun _ _ => 1) H
    have hn' (i : Fin K) : (n i : ℝ) / n i = 1 := div_self (Nat.cast_pos.mpr (hn i)).ne'
    simpa only [Freeze.avg, hc, mul_one, hH.2, sum_const, card_univ, Fintype.card_fin,
      card_range, nsmul_eq_mul, hn', div_self (show (K : ℝ) ≠ 0 from (Nat.cast_pos.mpr hK).ne')] using ht

theorem joint_mix (p : L → ℝ) (H : L → State T → ℝ) :
    joint W n (Freeze.mix p H) = Freeze.mix p (fun l => joint W n (H l)) := by
  funext x
  simp only [joint, Freeze.mix, Freeze.avg, ← mul_div_assoc, sum_quot,
    sum_mul, mul_sum, ← mul_assoc]
  congr 2
  rw [sum_comm (s := univ) (t := range (n x.1))]
  exact sum_congr rfl fun _ _ => sum_comm

/-- The signal from (6). The coefficient τ already incorporates the cutoff. -/
def signal (u v : State T → ℝ) (τ : Fin K → ℝ) (i : Fin K) (s : State T) :=
  u s + τ i * (v s - u s)

theorem buffer_eq_pred (u v : State T → ℝ) (τ : Fin K → ℝ) (H : State T → ℝ) :
    buffer (transition W) n a γ (signal u v τ) H =
      Freeze.pred (joint W n H) a (fun x => u x.2) (fun x => v x.2) γ (fun x => τ x.1) := by
  have he (x : Fin K × State T) :
      Freeze.blend (τ x.1) (v x.2) (u x.2) = signal u v τ x.1 x.2 := by
    unfold Freeze.blend signal
    ring
  unfold Freeze.pred
  simp only [he, joint_test]
  unfold buffer Freeze.blend
  ring

theorem frozen_eq_pred_mix {t : ℕ} (ht : t + 1 ≤ T)
    (u v : State T → ℝ) (τ : Fin K → ℝ) :
    frozen W n a γ (signal u v τ) ⟨t + 1, Nat.lt_succ_of_le ht⟩ =
      Freeze.pred (Freeze.mix (W.w (t+1)) (fun l => joint W n (history W t l)))
        a (fun x => u x.2) (fun x => v x.2) γ (fun x => τ x.1) := by
  rw [← mixed_buffer_eq_frozen W n a γ _ ht, buffer_eq_pred, joint_mix]

theorem weight_prob {t : ℕ} (ht : t + 1 ≤ T) : Freeze.Prob (W.w (t+1)) :=
  ⟨W.nonneg (Nat.succ_pos t) ht, W.total (Nat.succ_pos t) ht⟩

/-- A common parameter can be moved outside the barycentric interpolation.
Changing the parameter between vertices instead incurs the TV error below. -/
theorem frozen_eq_average {t : ℕ} (ht : t + 1 ≤ T)
    (u v : State T → ℝ) (τ : Fin K → ℝ) :
    frozen W n a γ (signal u v τ) ⟨t + 1, Nat.lt_succ_of_le ht⟩ =
      Freeze.avg (W.w (t+1)) (fun l =>
        buffer (transition W) n a γ (signal u v τ) (history W t l)) := by
  rw [frozen_eq_pred_mix W n a γ ht, Freeze.pred_mix (weight_prob W ht)]
  simp only [buffer_eq_pred]


/-- Full coordinate identity (6)–(7) with arbitrary placeholders after t.
The equality uses one common parameter. The left side samples h=0,...,nᵢ-1,
and the right side uses exactly powers 1,...,nᵢ of the completed Q. -/
theorem online_eq_power {t : ℕ} (ht : t + 1 ≤ T)
    (u v : State T → ℝ) (τ : Fin K → ℝ)
    {G : State T → State T → ℝ} {u₀ v₀ : State T → ℝ}
    (hG : ∀ j : State T, j.val ≤ t → G j = transition W j)
    (hu : ∀ j : State T, j.val ≤ t → u₀ j = u j)
    (hv : ∀ j : State T, j.val ≤ t → v₀ j = v j) :
    Freeze.avg (W.w (t+1)) (fun l =>
      buffer G n a γ (signal u₀ v₀ τ) (history W t l)) =
    γ * a + (1 - γ) / K * ∑ i, (∑ h ∈ range (n i), ∑ s : State T,
      power W (h+1) (t+1) s.val * (u s + τ i * (v s - u s))) / n i := by
  have hs (i : Fin K) (j : State T) (hj : j.val ≤ t) :
      signal u₀ v₀ τ i j = signal u v τ i j := by
    rw [signal, signal, hu j hj, hv j hj]
  have he (l : L) := online_buffer W n a γ (signal u v τ) (Nat.le_of_succ_le ht) l hG hs
  simp only [he]
  rw [← frozen_eq_average W n a γ ht]
  simp only [frozen, window, Windows.avg, run_eq_power, signal]

section Rows

variable {R : Type*} (anchor : R → ℝ) (u v : State T → R → ℝ)

/-- Actual interpolated row, with a different pair (g l, τ l) per vertex. -/
def actualRow (t : ℕ) (g : L → ℝ) (τ : L → Fin K → ℝ) (r : R) :=
  Freeze.avg (W.w (t+1)) fun l =>
    buffer (transition W) n (anchor r) (g l)
      (signal (fun s => u s r) (fun s => v s r) (τ l)) (history W t l)

/-- Frozen row starting at s, with a single pair (g, τ). -/
def frozenRow (s : State T) (g : ℝ) (τ : Fin K → ℝ) (r : R) :=
  frozen W n (anchor r) g (signal (fun j => u j r) (fun j => v j r) τ) s

theorem actualRow_eq (t : ℕ) (g : L → ℝ) (τ : L → Fin K → ℝ) :
    actualRow W n anchor u v t g τ =
      Freeze.mix (W.w (t+1)) (fun l =>
        Freeze.predRow (joint W n (history W t l)) anchor
          (fun x => u x.2) (fun x => v x.2) (g l) (fun x => τ l x.1)) := by
  funext r
  simp only [actualRow, buffer_eq_pred]
  rfl

theorem frozenRow_eq {t : ℕ} (ht : t + 1 ≤ T) (g : ℝ) (τ : Fin K → ℝ) :
    frozenRow W n anchor u v ⟨t + 1, Nat.lt_succ_of_le ht⟩ g τ =
      Freeze.predRow (Freeze.mix (W.w (t+1)) (fun l => joint W n (history W t l)))
        anchor (fun x => u x.2) (fun x => v x.2) g (fun x => τ x.1) := by
  funext r
  unfold frozenRow
  rw [frozen_eq_pred_mix W n _ _ ht]
  rfl

/-- Specialize Freeze.tv_bounds to the concrete buffers and to the same
transition matrix used by Windows. The hypotheses concern the coefficients
at active vertices, the event's own label and the frozen label. -/
theorem prediction_tv [Fintype R] {t : ℕ} (ht : t + 1 ≤ T)
    (hK : 0 < K) (hn : ∀ i, 0 < n i)
    {g : L → ℝ} {τ : L → Fin K → ℝ} {g₀ gf δ D : ℝ} {τ₀ τf : Fin K → ℝ}
    (ha : Freeze.Prob anchor) (hu : ∀ s, Freeze.Prob (u s)) (hv : ∀ s, Freeze.Prob (v s))
    (hg₀ : Freeze.InUnit g₀) (hgf : Freeze.InUnit gf)
    (hτ₀ : ∀ i, Freeze.InUnit (τ₀ i)) (hτ : ∀ l i, Freeze.InUnit (τ l i))
    (hg : ∀ l, 0 < W.w (t+1) l → |g l - g₀| ≤ δ)
    (hm : ∀ l, 0 < W.w (t+1) l → ∀ i, |τ l i - τ₀ i| ≤ δ)
    (hg' : |g₀ - gf| ≤ 2*D*δ) (hm' : ∀ i, |τ₀ i - τf i| ≤ 2*D*δ) :
    let actual := actualRow W n anchor u v t g τ
    let fixedRow := frozenRow W n anchor u v ⟨t+1, Nat.lt_succ_of_le ht⟩
    Freeze.TV actual (fixedRow g₀ τ₀) ≤ 2*δ ∧
      Freeze.TV actual (fixedRow gf τf) ≤ (2+4*D)*δ := by
  dsimp only
  rw [actualRow_eq, frozenRow_eq W n anchor u v ht, frozenRow_eq W n anchor u v ht]
  exact Freeze.tv_bounds
    (μ := fun l => joint W n (history W t l))
    (u := fun x => u x.2) (v := fun x => v x.2)
    (τ := fun l x => τ l x.1) (τ₀ := fun x => τ₀ x.1) (τf := fun x => τf x.1)
    (weight_prob W ht)
    (fun l => joint_prob W n (history_prob W (Nat.le_of_succ_le ht) l) hK hn)
    ha (fun x => hu x.2) (fun x => hv x.2) hg₀ hgf (fun x => hτ₀ x.1)
    (fun l x => hτ l x.1) hg (fun l hl x => hm l hl x.1) hg' (fun x => hm' x.1)

end Rows

section Events

variable {R : Type*} [Fintype R]

/-- Two label coordinates, interpreted as (A,b) in that order. -/
abbrev Label := Fin 2 → ℝ

/-- Data shared by *all* events and frozen parameters. -/
structure Data (L R : Type*) [Fintype L] [Fintype R] (T K : ℕ) where
  weights : Weights L T
  n : Fin K → ℕ
  hK : 0 < K
  hn : ∀ i, 0 < n i
  vertex : L → Label
  x : ℕ → Label
  anchor : R → ℝ
  u : State T → R → ℝ
  v : State T → R → ℝ
  ha : Freeze.Prob anchor
  hu : ∀ j, Freeze.Prob (u j)
  hv : ∀ j, Freeze.Prob (v j)

variable (d : Data L R T K)

def scale (i : Fin K) : ℝ := ((i.val + 1 : ℕ) : ℝ) / K

def event {t : ℕ} (ht : t + 1 ≤ T) : Freeze.Local (Fin K × State T) L R where
  p := d.weights.w (t+1)
  μ := fun l => joint d.weights d.n (history d.weights t l)
  X := fun l => d.vertex l 0
  Y := fun l => d.vertex l 1
  scale := fun x => scale x.1
  anchor := d.anchor
  u := fun x => d.u x.2
  v := fun x => d.v x.2
  hp := weight_prob d.weights ht
  hμ := fun l => joint_prob d.weights d.n
    (history_prob d.weights (Nat.le_of_succ_le ht) l) d.hK d.hn
  ha := d.ha
  hu := fun x => d.hu x.2
  hv := fun x => d.hv x.2

/-- Row actually played at event t+1, using histories recorded at time t. -/
def actual (t : ℕ) :=
  actualRow d.weights d.n d.anchor d.u d.v t
    (fun l => Freeze.gamma (d.vertex l 0) (d.vertex l 1))
    (fun l i => Freeze.masked (d.vertex l 0) (d.vertex l 1) (scale i))

def fixed (s : State T) (x : Label) :=
  frozenRow d.weights d.n d.anchor d.u d.v s
    (Freeze.gamma (x 0) (x 1)) (fun i => Freeze.masked (x 0) (x 1) (scale i))


/-- Replacing unknown rows and feedback by arbitrary placeholders is valid
also for the actual, vertex-dependent prediction at event t+1. -/
theorem actual_eq_online {t : ℕ} (ht : t + 1 ≤ T)
    {G : State T → State T → ℝ} {u₀ v₀ : State T → R → ℝ}
    (hG : ∀ j : State T, j.val ≤ t → G j = transition d.weights j)
    (hu : ∀ j : State T, j.val ≤ t → u₀ j = d.u j)
    (hv : ∀ j : State T, j.val ≤ t → v₀ j = d.v j) (r : R) :
    actual d t r =
      Freeze.avg (d.weights.w (t+1)) fun l =>
        buffer G d.n (d.anchor r) (Freeze.gamma (d.vertex l 0) (d.vertex l 1))
          (signal (fun j => u₀ j r) (fun j => v₀ j r)
            (fun i => Freeze.masked (d.vertex l 0) (d.vertex l 1) (scale i)))
          (history d.weights t l) := by
  unfold actual actualRow Freeze.avg
  refine sum_congr rfl fun l _ => ?_
  congr 1
  symm
  refine online_buffer d.weights _ _ _ _ (Nat.le_of_succ_le ht) l hG ?_
  intro i j hj
  simp only [signal, hu j hj, hv j hj]

theorem fixed_root (hu : d.u 0 = d.anchor) (hv : d.v 0 = d.anchor) (x : Label) :
    fixed d 0 x = d.anchor := by
  funext r
  unfold fixed frozenRow
  refine frozen_root d.weights d.n _ _ _ d.hK d.hn ?_
  intro i
  simp [signal, hu, hv]

theorem actual_eq_event {t : ℕ} (ht : t + 1 ≤ T) :
    actual d t = (event d ht).actual := by
  unfold actual
  rw [actualRow_eq]
  rfl

theorem fixed_eq_event {t : ℕ} (ht : t + 1 ≤ T) (x : Label) :
    fixed d ⟨t + 1, Nat.lt_succ_of_le ht⟩ x = (event d ht).frozen (x 0) (x 1) := by
  unfold fixed
  rw [frozenRow_eq _ _ _ _ _ ht]
  rfl

theorem event_near {δ : ℝ} (h : Near d.weights d.x d.vertex δ)
    {t : ℕ} (ht : t + 1 ≤ T) :
    (event d ht).Near (d.x (t+1) 0) (d.x (t+1) 1) δ := by
  intro l hl
  exact ⟨h (Nat.succ_pos t) ht l hl 0, h (Nat.succ_pos t) ht l hl 1⟩

/-- Equations (9) and (10) for real event t+1 reached from s in ≤ D steps. -/
theorem path_tv {δ : ℝ} (h : Near d.weights d.x d.vertex δ) (hδ : 0 ≤ δ)
    {s t k D : ℕ} (hs : s ≤ T) (ht : t + 1 ≤ T) (hk : k ≤ D)
    (hp : 0 < power d.weights k s (t+1)) :
    let j : State T := ⟨t+1, Nat.lt_succ_of_le ht⟩
    Freeze.TV (actual d t) (fixed d j (d.x (t+1))) ≤ 2*δ ∧
      Freeze.TV (actual d t) (fixed d j (d.x s)) ≤ (2+4*(D : ℝ))*δ := by
  have hd := path_drift d.weights d.x d.vertex δ h hδ hk hs (Nat.succ_pos t) hp
  dsimp only
  rw [actual_eq_event d ht, fixed_eq_event d ht, fixed_eq_event d ht]
  exact (event d ht).tv (event_near d h ht) (hd 0) (hd 1)

/-- Equation (11) with the actual feedback payoffs, conditional on (8),
the bounds on maximal payoffs and slopes, and the mesh and error budgets. -/
theorem path_freeze_event {δ ε₀ M M' : ℝ} {r c : R → ℝ}
    (h : Near d.weights d.x d.vertex δ) (hδ : 0 ≤ δ)
    {s t k D : ℕ} (hs : s ≤ T) (ht : t + 1 ≤ T) (hk : k ≤ D)
    (hp : 0 < power d.weights k s (t+1))
    (hmesh : δ*((D : ℝ)+1) ≤ 1/10^18) (hint : ε₀ ≤ 3/10^17)
    (hA : 0 ≤ d.x s 0) (hAL : d.x s 0 ≤ 8206/1794) (hb₀ : 0 ≤ d.x (t+1) 1)
    (hr : ∀ i, Freeze.InUnit (r i)) (hc : ∀ i, Freeze.InUnit (c i))
    (hM : Freeze.avg (actual d t) c ≤ M) (hMu : M ≤ 1) (hM' : M' ≤ 1) :
    let j : State T := ⟨t+1, Nat.lt_succ_of_le ht⟩
    let X := Freeze.avg (d.u j) r
    let Y := Freeze.avg (d.u j) c
    let X' := Freeze.avg (d.v j) r
    let q := fixed d j (d.x s)
    (1794/10000)*(1+d.x (t+1) 0)-ε₀ ≤
        (X-Freeze.avg (actual d t) r)+d.x (t+1) 0*(M-Freeze.avg (actual d t) c) →
    (1794/10000)*(1+d.x (t+1) 1)-ε₀ ≤ (X'-X)+d.x (t+1) 1*(M'-Y) →
    -(1/10^14) ≤ (X-Freeze.avg q r)+d.x s 0*(M-Freeze.avg q c)-(1794/10000)*(1+d.x s 0) ∧
      X+d.x s 1*Y-X' ≤ d.x s 1*(1-1794/10000)-1794/10000+1/10^14 := by
  intro j X Y X' q h8a h8b
  have hd := path_drift d.weights d.x d.vertex δ h hδ hk hs (Nat.succ_pos t) hp
  rw [actual_eq_event d ht] at h8a hM
  unfold q j
  rw [fixed_eq_event d ht]
  exact (event d ht).freeze_event (event_near d h ht) (hd 0) (hd 1)
    (Nat.cast_nonneg D) hδ hmesh hint hA hAL hb₀ hr hc hM hMu hM'
    (Freeze.avg_unit (d.hu j) hc) h8a h8b

end Events

end

#print axioms online_eq_power
#print axioms run_eq_power
#print axioms online_buffer
#print axioms mixed_buffer_eq_frozen
#print axioms frozen_root
#print axioms frozen_eq_average
#print axioms joint_prob
#print axioms prediction_tv
#print axioms actual_eq_online
#print axioms fixed_root
#print axioms path_tv
#print axioms path_freeze_event

end Stitch.Prediction

