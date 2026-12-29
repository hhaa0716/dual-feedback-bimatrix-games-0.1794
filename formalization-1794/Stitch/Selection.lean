import Stitch.Counting
import Stitch.History
import Stitch.Windows
import Mathlib.Algebra.BigOperators.Fin

/-! Connect the label update to the counting argument with no independent
hypotheses about the transition matrix. Fin T indexes the T real events,
Fin (T + 1) includes the initial record at index zero. -/
namespace Stitch.Selection
open Finset Counting History Windows
noncomputable section
variable {L : Type*} [Fintype L] {T : ℕ} (W : Weights L T)

def chain : Chain (Fin T) where
  Q s v := Q W (s.val + 1) (v.val + 1)
  root s := Q W (s.val + 1) 0
  nn s _ := Q_nonneg W s.isLt _
  rn s := Q_nonneg W s.isLt _
  row s := by
    have hs := Q_row W (Nat.succ_le_of_lt s.isLt)
    rw [sum_range_succ'] at hs
    rw [add_comm, ← Fin.sum_univ_eq_sum_range (fun v => Q W (s.val + 1) (v + 1)) T] at hs
    exact hs
  col v := by
    have hv := column_real W (Nat.succ_pos v.val)
    rw [← Fin.sum_univ_eq_sum_range (fun s => Q W (s + 1) (v.val + 1)) T] at hv
    exact hv

theorem root_budget : (∑ s, (chain W).root s) ≤ (Fintype.card L : ℝ) := by
  have hh := column_root W
  rw [← Fin.sum_univ_eq_sum_range (fun s => Q W (s + 1) 0) T] at hh
  exact hh

def full (s v : Fin (T+1)) : ℝ := Q W s.val v.val

theorem initial (F : Fin (T+1) → ℝ) (n : ℕ) :
    run (full W) F n 0 = F 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run]
    dsimp only
    rw [Fin.sum_univ_succ]
    simp [full, Q]
    exact ih

theorem run_walk (F : Fin (T+1) → ℝ) (n : ℕ) (s : Fin T) :
    run (full W) F n s.succ = walk (chain W) (fun i => F i.succ) (F 0) n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [run]
    dsimp only
    rw [Fin.sum_univ_succ, initial, walk]
    simp only [ih]
    rfl






theorem path_positive {n : ℕ} {s v : Fin T} (hp : Path (chain W) s n v) :
    0 < power W n (s.val+1) (v.val+1) := by
  induction hp with
  | stop s => simp [power]
  | @step s u v n h _ ih =>
    rw [power_succ_left W n (Nat.succ_le_of_lt s.isLt)]
    refine lt_of_lt_of_le (mul_pos (show 0 < Q W (s.val+1) (u.val+1) from h) ih) ?_
    exact single_le_sum
      (f := fun i => Q W (s.val+1) i * power W n i (v.val+1))
      (fun i _ => mul_nonneg (Q_nonneg W s.isLt i) (power_nonneg W n i _))
      (mem_range.mpr (Nat.succ_lt_succ u.isLt))

def η : ℝ := 1/10^11
def ε : ℝ := 1/10^14

/-- The ceilings of the original recurrence are redundant since 1/η is
an integer. Use symbolic D throughout. -/
def rounds (D V : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => D * (V + rounds D V n) * 10^11

theorem exact_rounds (D V n : ℕ) : bound D V η n = (rounds D V n : ℝ) := by
  induction n with
  | zero => simp [bound, rounds]
  | succ n ih =>
    rw [bound, ih, rounds]
    norm_num [η, div_eq_mul_inv]

def horizon (D V : ℕ) := rounds D V (10^11+1) + 1


theorem choose_history {D : ℕ} (hT : horizon D (Fintype.card L) ≤ T)
    (M : Fin (T+1) → ℝ) (hM : ∀ s, 0 ≤ M s ∧ M s ≤ 1) :
    ∃ s : Fin T, hit (chain W) (fun v => M v.succ) (M s.succ + η) D s < η := by
  have hn : 1 < ((10^11+1 : ℕ) : ℝ) * η := by norm_num [η]
  refine quiet (chain W) (fun v => M v.succ) (root_budget W) (by norm_num [η])
    (fun v => (hM v.succ).1) (fun v => (hM v.succ).2) hn ?_
  rw [exact_rounds, Fintype.card_fin, Nat.cast_lt]
  exact hT

theorem avg_upper {n : ℕ} (hn : 0 < n) {f : ℕ → ℝ} {b : ℝ}
    (h : ∀ t, t < n → f (t+1) ≤ b) : avg n f ≤ b := by
  unfold avg
  rw [div_le_iff₀ (Nat.cast_pos.mpr hn)]
  have ht := sum_le_sum (s := range n) (fun t hmem => h t (mem_range.mp hmem))
  simpa [nsmul_eq_mul, mul_comm] using ht


/-- Every window from this starting point controls M and *all* costs with
a uniform bound on real states inside the indicated coordinate rectangle.
The costs may depend on the chosen start, comparison column and window. -/
theorem all_windows {D : ℕ} (hT : horizon D (Fintype.card L) ≤ T)
    (M : Fin (T+1) → ℝ) (hM : ∀ s, 0 ≤ M s ∧ M s ≤ 1)
    {I : Type*} (x : ℕ → I → ℝ) (y : L → I → ℝ) {Δ : ℝ}
    (hn : Near W x y Δ) (hΔ : 0 ≤ Δ) :
    ∃ s : Fin T, ∀ n : ℕ, 0 < n → n ≤ D →
      window (full W) n M s.succ ≤ M s.succ + 2*η ∧
      ∀ F : Fin (T+1) → ℝ, F 0 ≤ 1 →
        (∀ v : Fin T, (∀ i, |x (s.val+1) i - x (v.val+1) i| ≤ 2*(D:ℝ)*Δ) →
          F v.succ ≤ ε) →
        window (full W) n F s.succ ≤ ε + η := by
  obtain ⟨s, hs⟩ := choose_history W hT M hM
  refine ⟨s, ?_⟩
  intro n hn₀ hnD
  let m : Fin T → ℝ := fun v => M v.succ
  let b := M s.succ + η
  have hb : 0 ≤ b := add_nonneg (hM s.succ).1 (by norm_num [η])
  have hex (t : ℕ) (ht : t < n) : hit (chain W) m b (t+1) s ≤ η :=
    (hit_length (chain W) m b s (show t+1 ≤ D from Nat.le_trans ht hnD)).trans hs.le

  constructor
  · apply avg_upper hn₀
    intro t ht
    rw [run_walk]
    refine (walk_value (chain W) m b (fun v => (hM v.succ).2) hb (hM 0).2 t s).trans ?_
    have hh := hex t ht
    exact (add_le_add le_rfl hh).trans_eq (by unfold b; ring)
  · intro F h₀ hf
    apply avg_upper hn₀
    intro t ht
    rw [run_walk]
    refine (walk_cost (chain W) m b (f := fun v => F v.succ) (δ := ε)
      h₀ (by norm_num [ε]) (t+1) s ?_).trans (add_le_add le_rfl (hex t ht))
    intro v path
    exact hf v (path_drift W x y Δ hn hΔ (Nat.le_trans ht hnD)
      s.isLt (Nat.succ_pos _) (path_positive W path))

#print axioms run_walk
#print axioms choose_history
#print axioms all_windows
end
end Stitch.Selection

