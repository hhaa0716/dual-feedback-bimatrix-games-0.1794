import Stitch.QBase
import Stitch.QFreeze
import Stitch.Application

/-!
# Rationality of the online history recursion

A prefix of rational round records is enough. Transition probabilities
and signals outside that prefix may be arbitrary reals. The proof uses
the exact triangular support of the history matrix.
-/
noncomputable section
namespace Stitch.Rational
open Prediction Application Interpolation

variable {I L : Type} [Fintype I] {T K : ℕ}

/-- Rational inputs of a recorded round. -/
structure QRound (c : Round L I) : Prop where
  cv : ∀ i, QProb (c.cv i)
  cw : ∀ i, QProb (c.cw i)
  l₂ : QProb c.l₂
  π₁ : ∀ i, QDist (c.π₁ i)
  π₂ : ∀ i, QDist (c.π₂ i)

namespace QRound
variable {c : Round L I}

theorem l₁ (h : QRound c) : QProb c.l₁ :=
  q_mix c.l₂ c.cw h.l₂ h.cw

theorem l₀ (h : QRound c) : QProb c.l₀ :=
  q_mix c.l₁ c.cv h.l₁ h.cv

theorem weights [Fintype L] (h : QRound c) : QProb c.globalWeights :=
  q_mix c.l₀ (fun k => prob (Game.point (c.label k))) h.l₀ (fun k => q_point (c.label k))

theorem u (h : QRound c) : QProb c.u :=
  q_mix c.l₁ c.u₁ h.l₁ (fun k => q_normalize (c.π₁ k) (h.π₁ k))

theorem v (h : QRound c) : QProb c.v :=
  q_mix c.l₂ c.u₂ h.l₂ (fun k => q_normalize (c.π₂ k) (h.π₂ k))

end QRound

variable [Fintype L]

private theorem q_delta (a b : ℕ) : Q (if a = b then 1 else 0) := by
  split
  · exact q_one
  · exact q_zero

private theorem q_range {f : ℕ → ℝ} (n : ℕ) (h : ∀ j, Q (f j)) :
    Q (∑ j ∈ Finset.range n, f j) := by
  induction n with
  | zero => simpa using q_zero
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact ih.add (h n)

/-- A finite buffer only requires rational entries in the past. -/
theorem buffer_rat (W : History.Weights L T) (n : Fin K → ℕ)
    (t : ℕ) (ht : t ≤ T) (l : L) {a γ : ℝ} (ha : Q a) (hg : Q γ)
    (hw : ∀ j, j < t → ∀ k, Q (W.w (j+1) k))
    {w : Fin K → State T → ℝ} (hs : ∀ i (s : State T), s.val ≤ t → Q (w i s)) :
    Q (buffer (transition W) n a γ w (history W t l)) := by
  have hA (j : ℕ) (hj : j ≤ t) (k : L) (v : ℕ) : Q (History.A W j k v) := by
    induction j with
    | zero => rw [History.A]; exact q_delta v 0
    | succ j ih =>
      rw [History.A]
      have hw' := hw j hj k
      exact ((q_one.sub hw').mul (ih (Nat.le_of_succ_le hj))).add
        (hw'.mul (q_delta v (j+1)))
  have hG (s : State T) (hj : s.val ≤ t) (v : State T) : Q (transition W s v) := by
    unfold transition
    cases s using Fin.cases with
    | zero => rw [Fin.val_zero, History.Q]; exact q_delta v.val 0
    | succ j =>
      rw [Fin.val_succ, History.Q]
      exact q_sum fun k => (hw j.val hj k).mul (hA j.val (Nat.le_of_succ_le hj) k v.val)
  have hr (i : Fin K) (h : ℕ) (s : State T) (hj : s.val ≤ t) :
      Q (Windows.run (transition W) (w i) h s) := by
    induction h generalizing s with
    | zero => exact hs i s hj
    | succ h ih =>
      rw [Windows.run]
      apply q_sum
      intro v
      by_cases hv : v.val ≤ t
      · exact (hG s hj v).mul (ih v hv)
      · rw [show transition W s v = 0 from
          History.Q_future W (hj.trans ht) (hj.trans_lt (lt_of_not_ge hv)), zero_mul]
        exact q_zero
  unfold buffer
  refine (hg.mul ha).add (((q_one.sub hg).div (q_nat K)).mul ?_)
  apply q_sum
  intro i
  refine Q.div ?_ (q_nat (n i))
  apply q_range
  intro h
  apply q_sum
  intro v
  by_cases hv : v.val ≤ t
  · exact (hA t le_rfl l v.val).mul (hr i h v hv)
  · rw [show history W t l v = 0 from History.A_future W ht (lt_of_not_ge hv) l, zero_mul]
    exact q_zero

/-- The actual conditional prediction before round t is rational if the
anchor, labels and earlier rounds are rational. -/
theorem prediction_rat (H : Run L I T) (t : Fin T) (ha : QDist H.anchor)
    (hv : ∀ l i, Q (H.vertex l i)) (hs : ∀ j, j < t → QRound (H.step j)) (l : L) :
    QProb (prediction H.data t l) := by
  intro i
  rw [prediction_buffer]
  refine buffer_rat H.data.weights H.data.n t.val t.isLt.le l (ha i)
    (q_gamma (hv l 0) (hv l 1)) ?_ ?_
  · intro k hk m
    let j : Fin T := ⟨k, hk.trans t.isLt⟩
    rw [H.weights_step j]
    exact (hs j hk).weights m
  · intro k s hj
    have h : Q (H.data.u s i) ∧ Q (H.data.v s i) := by
      cases s using Fin.cases with
      | zero => exact ⟨ha i, ha i⟩
      | succ j =>
        rw [H.u_step, H.v_step]
        exact ⟨(hs j hj).u i, (hs j hj).v i⟩
    exact h.1.add ((q_masked (hv l 0) (hv l 1) (scale k)).mul (h.2.sub h.1))

#print axioms buffer_rat
#print axioms prediction_rat

end Stitch.Rational
end
