import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section

open Finset

namespace Stitch.Windows

/-! Section 6. Time starts at 1. Cell indices in `range K` start at 0,
so the cell with index i in this file has length B^(i+1). -/

/-- Mean over the positive times 1, ..., n. -/
def avg (n : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ t ∈ range n, f (t + 1)) / n

/-- Mean over both positive time indices, with outer window k and inner window i. -/
def doubleAvg (k i : ℕ) (f : ℕ → ℝ) : ℝ :=
  avg k (fun h => avg i (fun l => f (h + l)))

private theorem block_bounds (f : ℕ → ℝ) (hf : ∀ t, 0 ≤ f t ∧ f t ≤ 1) (d : ℕ) :
    0 ≤ ∑ t ∈ range d, f t ∧ (∑ t ∈ range d, f t) ≤ (d : ℝ) := by
  refine ⟨sum_nonneg (fun t _ => (hf t).1), ?_⟩
  calc
    _ ≤ ∑ _ ∈ range d, (1 : ℝ) := sum_le_sum (fun t _ => (hf t).2)
    _ = _ := by simp [nsmul_eq_mul]

/-- The two length-n blocks differ by the difference of two length-d blocks.
The argument works even when d is larger than n. -/
theorem shift_bound (f : ℕ → ℝ) (hf : ∀ t, 0 ≤ f t ∧ f t ≤ 1)
    {n : ℕ} (hn : 0 < n) (d : ℕ) :
    |avg n (fun l => f (d + l)) - avg n f| ≤ (d : ℝ) / n := by
  have hid := sum_range_add (fun t => f (t + 1)) d n
  rw [Nat.add_comm d n, sum_range_add] at hid
  simp only [Nat.add_assoc] at hid
  have h₀ := block_bounds (fun t => f (t + 1)) (fun t => hf _) d
  have h₁ := block_bounds (fun t => f (n + (t + 1))) (fun t => hf _) d
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  unfold avg
  rw [div_sub_div_same, abs_div, abs_of_nonneg hn'.le]
  apply div_le_div_of_nonneg_right _ hn'.le
  apply abs_le.mpr
  constructor <;> linarith

theorem avg_close (f : ℕ → ℝ) {n : ℕ} (hn : 0 < n) (c b : ℝ)
    (h : ∀ t, 0 < t → t ≤ n → |f t - c| ≤ b) :
    |avg n f - c| ≤ b := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hc : avg n (fun _ => c) = c := by
    simp only [avg, sum_const, card_range, nsmul_eq_mul]
    rw [mul_comm, mul_div_cancel_right₀ _ hn'.ne']
  calc
    _ = |avg n f - avg n (fun _ => c)| := by rw [hc]
    _ = |∑ t ∈ range n, (f (t + 1) - c)| / n := by
      simp only [avg, sum_sub_distrib, div_sub_div_same, abs_div, abs_of_nonneg hn'.le]
    _ ≤ (∑ _ ∈ range n, b) / n := by
      apply div_le_div_of_nonneg_right _ hn'.le
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t ht =>
        h (t + 1) (Nat.succ_pos _) (mem_range.mp ht))
    _ = b := by
      rw [sum_const, card_range, nsmul_eq_mul, mul_comm, mul_div_cancel_right₀ _ hn'.ne']

theorem double_comm (k i : ℕ) (f : ℕ → ℝ) : doubleAvg k i f = doubleAvg i k f := by
  simp only [doubleAvg, avg, div_eq_mul_inv, ← sum_mul]
  rw [sum_comm, mul_right_comm]
  congr 2
  apply sum_congr rfl
  intro t _
  apply sum_congr rfl
  intro u _
  rw [Nat.add_comm (u + 1) (t + 1)]

theorem double_right (f : ℕ → ℝ) (hf : ∀ t, 0 ≤ f t ∧ f t ≤ 1)
    {k i : ℕ} (hk : 0 < k) (hi : 0 < i) :
    |doubleAvg k i f - avg i f| ≤ (k : ℝ) / i := by
  apply avg_close _ hk
  intro t _ ht
  exact (shift_bound f hf hi t).trans
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr ht) (Nat.cast_nonneg _))

theorem double_left (f : ℕ → ℝ) (hf : ∀ t, 0 ≤ f t ∧ f t ≤ 1)
    {k i : ℕ} (hk : 0 < k) (hi : 0 < i) :
    |doubleAvg k i f - avg k f| ≤ (i : ℝ) / k := by
  rw [double_comm]
  exact double_right f hf hi hk


/-- Length of the cell with zero-based index i. -/
def len (B i : ℕ) := B ^ (i + 1)

private theorem len_pos {B : ℕ} (hB : 0 < B) (i : ℕ) : 0 < len B i :=
  pow_pos hB _

private theorem ratio_bound {B k i : ℕ} (hB : 0 < B) (h : k < i) :
    (len B k : ℝ) / len B i ≤ 1 / (B : ℝ) := by
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr (len_pos hB i)) (Nat.cast_pos.mpr hB),
    one_mul, ← Nat.cast_mul, Nat.cast_le]
  unfold len
  rw [← pow_succ]
  exact Nat.pow_le_pow_right hB (Nat.succ_le_succ h)

/-- Geometric windows in either order. -/
theorem off_diagonal (f : ℕ → ℝ) (hf : ∀ t, 0 ≤ f t ∧ f t ≤ 1)
    {B k i : ℕ} (hB : 0 < B) (h : k ≠ i) :
    |doubleAvg (len B k) (len B i) f - avg (len B (max k i)) f| ≤ 1 / (B : ℝ) := by
  rcases lt_or_gt_of_ne h with hki | hik
  · rw [max_eq_right hki.le]
    exact (double_right f hf (len_pos hB k) (len_pos hB i)).trans (ratio_bound hB hki)
  · rw [max_eq_left hik.le]
    exact (double_left f hf (len_pos hB k) (len_pos hB i)).trans (ratio_bound hB hik)

theorem diagonal (f : ℕ → ℝ) (hf : ∀ t, 0 ≤ f t ∧ f t ≤ 1) {n : ℕ} (hn : 0 < n) :
    |doubleAvg n n f - avg n f| ≤ 1 := by
  have h := double_right f hf hn hn
  rwa [div_self (Nat.cast_pos.mpr hn).ne'] at h


/-- Regroup the square by the larger index. The first prefix sum includes the
diagonal, and the second excludes it. The inner weights can depend on i. -/
theorem regroup_max (K : ℕ) (ω θ F : ℕ → ℝ) :
    (∑ k ∈ range K, ∑ i ∈ range K, ω k * θ i * F (max k i)) =
      ∑ j ∈ range K, (ω j * (∑ i ∈ range (j + 1), θ i) +
        θ j * (∑ k ∈ range j, ω k)) * F j := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, sum_range_succ (fun j =>
      (ω j * (∑ i ∈ range (j + 1), θ i) + θ j * (∑ k ∈ range j, ω k)) * F j)]
    have hrow :
        (∑ i ∈ range (K + 1), ω K * θ i * F (max K i)) =
        ω K * (∑ i ∈ range (K + 1), θ i) * F K := by
      rw [mul_sum, sum_mul]
      apply sum_congr rfl
      intro i hi
      rw [max_eq_left (Nat.le_of_lt_succ (mem_range.mp hi))]
    have hcol :
        (∑ k ∈ range K, ω k * θ K * F (max k K)) =
        θ K * (∑ k ∈ range K, ω k) * F K := by
      rw [mul_comm (θ K), sum_mul, sum_mul]
      apply sum_congr rfl
      intro k hk
      rw [max_eq_right (mem_range.mp hk).le]
    rw [hrow]
    have hsplit (k : ℕ) :
        (∑ i ∈ range (K + 1), ω k * θ i * F (max k i)) =
          (∑ i ∈ range K, ω k * θ i * F (max k i)) + ω k * θ K * F (max k K) :=
      sum_range_succ _ _
    simp only [hsplit, sum_add_distrib]
    rw [ih, hcol]
    ring

/-- Unmixed contribution before multiplication by 1/K. -/
theorem regroup_unmixed (K : ℕ) (ω F : ℕ → ℝ) :
    (∑ k ∈ range K, ∑ i ∈ range K, ω k * F (max k i)) =
      ∑ j ∈ range K, (ω j * ((j : ℝ) + 1) + (∑ k ∈ range j, ω k)) * F j := by
  simpa [nsmul_eq_mul] using regroup_max K ω (fun _ => 1) F


section Transition
variable {S : Type*} [Fintype S] (Q : S → S → ℝ)

/-- Finite-state transition, with the initial state included in S. -/
def run (f : S → ℝ) : ℕ → S → ℝ
  | 0 => f
  | n + 1 => fun s => ∑ v, Q s v * run f n v

def window (n : ℕ) (f : S → ℝ) (s : S) : ℝ := avg n (fun t => run Q f t s)

theorem run_bounds (hnn : ∀ s v, 0 ≤ Q s v) (hsum : ∀ s, (∑ v, Q s v) = 1)
    (f : S → ℝ) (hf : ∀ s, 0 ≤ f s ∧ f s ≤ 1) (t : ℕ) (s : S) :
    0 ≤ run Q f t s ∧ run Q f t s ≤ 1 := by
  induction t generalizing s with
  | zero => exact hf s
  | succ t ih =>
    rw [run]
    refine ⟨sum_nonneg (fun v _ => mul_nonneg (hnn s v) (ih v).1), ?_⟩
    calc
      _ ≤ ∑ v, Q s v * 1 :=
        sum_le_sum (fun v _ => mul_le_mul_of_nonneg_left (ih v).2 (hnn s v))
      _ = 1 := by simp [hsum]

/-- Moving a finite window through h steps of Q only needs linearity. -/
theorem run_window (i h : ℕ) (f : S → ℝ) (s : S) :
    run Q (window Q i f) h s = avg i (fun l => run Q f (h + l) s) := by
  induction h generalizing s with
  | zero => simp [run, window]
  | succ h ih =>
    rw [run]
    have hstep (t : ℕ) : run Q f (h.succ + t) s = ∑ v, Q s v * run Q f (h + t) v := by
      rw [Nat.succ_add, run]
    simp only [ih, avg, hstep, div_eq_mul_inv,
      ← mul_assoc, ← sum_mul]
    simp only [mul_sum]
    rw [sum_comm]

theorem window_window (k i : ℕ) (f : S → ℝ) (s : S) :
    window Q k (window Q i f) s = doubleAvg k i (fun t => run Q f t s) := by
  rw [window, doubleAvg]
  simp only [run_window]

/-- Pointwise off-diagonal estimate on the actual composed windows. -/
theorem window_off_diagonal (hnn : ∀ s v, 0 ≤ Q s v) (hsum : ∀ s, (∑ v, Q s v) = 1)
    (f : S → ℝ) (hf : ∀ s, 0 ≤ f s ∧ f s ≤ 1) (s : S)
    {B k i : ℕ} (hB : 0 < B) (h : k ≠ i) :
    |window Q (len B k) (window Q (len B i) f) s -
      window Q (len B (max k i)) f s| ≤ 1 / (B : ℝ) := by
  rw [window_window]
  exact off_diagonal _ (fun t => run_bounds Q hnn hsum f hf t s) hB h

end Transition


section Weighted
variable {S : Type*} [Fintype S] (Q : S → S → ℝ)

/-- Difference after collapsing the inner windows. The signal can depend
on the inner index (in particular, its mixture fraction need not be fixed). -/
def collapseError (B K : ℕ) (s : S) (f : ℕ → S → ℝ) (k : ℕ) : ℝ :=
  (∑ i ∈ range K, (window Q (len B k) (window Q (len B i) (f i)) s -
    window Q (len B (max k i)) (f i) s)) / K

/-- One diagonal contribution in each row of the double sum. -/
theorem collapse_bound (hnn : ∀ s v, 0 ≤ Q s v) (hsum : ∀ s, (∑ v, Q s v) = 1)
    {B K k : ℕ} (hB : 0 < B) (hK : 0 < K) (hk : k ∈ range K)
    (s : S) (f : ℕ → S → ℝ) (hf : ∀ i v, 0 ≤ f i v ∧ f i v ≤ 1) :
    |collapseError Q B K s f k| ≤ 1 / (B : ℝ) + 1 / (K : ℝ) := by
  have hK' : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  have hB' : 0 ≤ 1 / (B : ℝ) := div_nonneg zero_le_one (Nat.cast_nonneg _)
  unfold collapseError
  rw [abs_div, abs_of_nonneg hK'.le, div_le_iff₀ hK']
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ range K, (1 / (B : ℝ) + if i = k then (1 : ℝ) else 0) := by
      apply sum_le_sum
      intro i _
      by_cases hi : i = k
      · subst i
        rw [if_pos rfl, max_self, window_window]
        exact (diagonal _ (fun t => run_bounds Q hnn hsum (f k) (hf k) t s)
          (len_pos hB k)).trans (le_add_of_nonneg_left hB')
      · rw [if_neg hi, add_zero]
        exact window_off_diagonal Q hnn hsum (f i) (hf i) s hB (Ne.symm hi)
    _ = _ := by
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, add_mul,
        div_mul_cancel₀ _ hK'.ne', mul_comm]
      simp [hk]

variable {E : Type*} [Fintype E]

/-- A joint distribution on the response index and outer index.
Each density need not have unit mass separately. -/
def totalError (B K : ℕ) (s : S) (ω : E → ℕ → ℝ) (f : E → ℕ → S → ℝ) : ℝ :=
  ∑ e, ∑ k ∈ range K, ω e k * collapseError Q B K s (f e) k

theorem total_bound (hnn : ∀ s v, 0 ≤ Q s v) (hsum : ∀ s, (∑ v, Q s v) = 1)
    {B K : ℕ} (hB : 0 < B) (hK : 0 < K) (s : S) (ω : E → ℕ → ℝ)
    (hω : ∀ e k, k ∈ range K → 0 ≤ ω e k) (hmass : (∑ e, ∑ k ∈ range K, ω e k) = 1)
    (f : E → ℕ → S → ℝ) (hf : ∀ e i v, 0 ≤ f e i v ∧ f e i v ≤ 1) :
    |totalError Q B K s ω f| ≤ 1 / (B : ℝ) + 1 / (K : ℝ) := by
  unfold totalError
  calc
    _ ≤ ∑ e, ∑ k ∈ range K, ω e k * (1 / (B : ℝ) + 1 / (K : ℝ)) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
      intro e _
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
      intro k hk
      rw [abs_mul, abs_of_nonneg (hω e k hk)]
      exact mul_le_mul_of_nonneg_left
        (collapse_bound Q hnn hsum hB hK hk s (f e) (hf e)) (hω e k hk)
    _ = _ := by simp only [← sum_mul, hmass, one_mul]

theorem row_column_bound (hnn : ∀ s v, 0 ≤ Q s v) (hsum : ∀ s, (∑ v, Q s v) = 1)
    {B K : ℕ} (hB : 0 < B) (hK : 0 < K) (s : S) (ω : E → ℕ → ℝ)
    (hω : ∀ e k, k ∈ range K → 0 ≤ ω e k) (hmass : (∑ e, ∑ k ∈ range K, ω e k) = 1)
    (f g : E → ℕ → S → ℝ) (hf : ∀ e i v, 0 ≤ f e i v ∧ f e i v ≤ 1)
    (hg : ∀ e i v, 0 ≤ g e i v ∧ g e i v ≤ 1)
    {A m : ℝ} (hA : 0 ≤ A) (hm : 0 ≤ m) :
    |m * (totalError Q B K s ω f + A * totalError Q B K s ω g)| ≤
      (1 + A) * m * (1 / (B : ℝ) + 1 / (K : ℝ)) := by
  rw [abs_mul, abs_of_nonneg hm, mul_comm (1 + A), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hm
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hA, add_mul, one_mul]
  exact add_le_add (total_bound Q hnn hsum hB hK s ω hω hmass f hf)
    (mul_le_mul_of_nonneg_left (total_bound Q hnn hsum hB hK s ω hω hmass g hg) hA)

end Weighted


#print axioms shift_bound
#print axioms double_comm
#print axioms double_right
#print axioms double_left
#print axioms off_diagonal
#print axioms diagonal
#print axioms regroup_max
#print axioms regroup_unmixed
#print axioms window_window
#print axioms window_off_diagonal
#print axioms collapse_bound
#print axioms total_bound
#print axioms row_column_bound

end Stitch.Windows
