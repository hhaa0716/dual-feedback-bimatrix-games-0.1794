import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Label histories

Real events are 1 through T. The buffer A t l is recorded *after* event t.
Column estimates exclude state zero from the starting events. Row sums and
powers include its self-loop.
-/
namespace Stitch.History

open Finset

variable {L : Type*} [Fintype L] {T : ℕ}

/-- Barycentric coordinates are assumed only at real events. -/
structure Weights (L : Type*) [Fintype L] (T : ℕ) where
  w : ℕ → L → ℝ
  nonneg : ∀ {s : ℕ}, 0 < s → s ≤ T → ∀ l, 0 ≤ w s l
  total : ∀ {s : ℕ}, 0 < s → s ≤ T → ∑ l, w s l = 1

variable (W : Weights L T)

theorem weight_le_one {s : ℕ} (hs : 0 < s) (hT : s ≤ T) (l : L) :
    W.w s l ≤ 1 := by
  exact (single_le_sum (f := W.w s) (fun i _ => W.nonneg hs hT i) (mem_univ l)).trans_eq
    (W.total hs hT)

/-- Equation (7), second line. -/
def A : ℕ → L → ℕ → ℝ
  | 0, _, v => if v = 0 then 1 else 0
  | t + 1, l, v => (1 - W.w (t + 1) l) * A t l v +
      W.w (t + 1) l * (if v = t + 1 then 1 else 0)

/-- Equation (7), first line, with the absorbing root. -/
def Q : ℕ → ℕ → ℝ
  | 0, v => if v = 0 then 1 else 0
  | t + 1, v => ∑ l, W.w (t + 1) l * A W t l v

theorem buffer_nonneg {t : ℕ} (ht : t ≤ T) (l : L) (v : ℕ) : 0 ≤ A W t l v := by
  induction t with
  | zero => simp only [A]; split <;> simp
  | succ t ih =>
    rw [A]
    exact add_nonneg
      (mul_nonneg (sub_nonneg.mpr (weight_le_one W (Nat.succ_pos t) ht l))
        (ih (Nat.le_of_succ_le ht)))
      (mul_nonneg (W.nonneg (Nat.succ_pos t) ht l) (by split <;> simp))

theorem buffer_sum {t : ℕ} (ht : t ≤ T) (l : L) :
    ∑ v ∈ range (T + 1), A W t l v = 1 := by
  induction t with
  | zero => simp [A]
  | succ t ih =>
    have hmem : t + 1 ∈ range (T + 1) := mem_range.mpr (Nat.lt_succ_of_le ht)
    simp only [A, sum_add_distrib, ← mul_sum, ih (Nat.le_of_succ_le ht)]
    simp [hmem]

theorem Q_nonneg {s : ℕ} (hs : s ≤ T) (v : ℕ) : 0 ≤ Q W s v := by
  cases s with
  | zero => simp only [Q]; split <;> simp
  | succ s =>
    rw [Q]
    exact sum_nonneg fun l _ => mul_nonneg (W.nonneg (Nat.succ_pos s) hs l)
      (buffer_nonneg W (Nat.le_of_succ_le hs) l v)

theorem Q_row {s : ℕ} (hs : s ≤ T) :
    ∑ v ∈ range (T + 1), Q W s v = 1 := by
  cases s with
  | zero => simp [Q]
  | succ s =>
    simp only [Q]
    rw [sum_comm]
    simp only [← mul_sum, buffer_sum W (Nat.le_of_succ_le hs), mul_one]
    exact W.total (Nat.succ_pos s) hs

/-- The mass stored in all labels at v, after processing t events. -/
def mass (t v : ℕ) : ℝ := ∑ l, A W t l v

theorem mass_nonneg {t : ℕ} (ht : t ≤ T) (v : ℕ) : 0 ≤ mass W t v :=
  sum_nonneg fun l _ => buffer_nonneg W ht l v

theorem mass_step {t : ℕ} (ht : t + 1 ≤ T) (v : ℕ) :
    mass W (t + 1) v - mass W t v =
      (if v = t + 1 then 1 else 0) - Q W (t + 1) v := by
  let δ : ℝ := if v = t + 1 then 1 else 0
  have hδ : (∑ l, W.w (t + 1) l * δ) = δ := by
    rw [← sum_mul, W.total (Nat.succ_pos t) ht, one_mul]
  change _ = δ - _
  rw [← hδ, Q, mass, mass, ← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro l _
  rw [A]
  unfold δ
  ring

theorem mass_telescopes (v : ℕ) :
    mass W T v + (∑ t ∈ range T, Q W (t + 1) v) =
      mass W 0 v + ∑ t ∈ range T, (if v = t + 1 then (1 : ℝ) else 0) := by
  have h := sum_congr (s₁ := range T) rfl (fun t ht =>
    mass_step W (Nat.succ_le_of_lt (mem_range.mp ht)) v)
  rw [sum_range_sub (fun t => mass W t v), sum_sub_distrib] at h
  linarith

theorem column_real {v : ℕ} (hv : 0 < v) :
    ∑ t ∈ range T, Q W (t + 1) v ≤ 1 := by
  cases v with
  | zero => exact False.elim (Nat.lt_irrefl 0 hv)
  | succ v =>
    have h := mass_telescopes W (v + 1)
    have h₀ : mass W 0 (v + 1) = 0 := by simp [mass, A]
    rw [h₀, zero_add] at h
    simp only [Nat.succ.injEq, sum_ite_eq] at h
    have hnn := mass_nonneg W (Nat.le_refl T) (v + 1)
    split at h <;> linarith

theorem column_root :
    ∑ t ∈ range T, Q W (t + 1) 0 ≤ (Fintype.card L : ℝ) := by
  have h := mass_telescopes W 0
  have h₀ : mass W 0 0 = (Fintype.card L : ℝ) := by simp [mass, A]
  simp [h₀] at h
  linarith [mass_nonneg W (Nat.le_refl T) 0]

/-- Finite matrix powers, expanding at the last edge of the walk. -/
def power : ℕ → ℕ → ℕ → ℝ
  | 0, s, v => if v = s then 1 else 0
  | n + 1, s, v => ∑ u ∈ range (T + 1), power n s u * Q W u v

theorem power_nonneg (n s v : ℕ) : 0 ≤ power W n s v := by
  induction n generalizing v with
  | zero => simp only [power]; split <;> simp
  | succ n ih =>
    rw [power]
    exact sum_nonneg fun u hu => mul_nonneg (ih u)
      (Q_nonneg W (Nat.le_of_lt_succ (mem_range.mp hu)) v)

theorem power_row (n : ℕ) {s : ℕ} (hs : s ≤ T) :
    ∑ v ∈ range (T + 1), power W n s v = 1 := by
  induction n with
  | zero => simp [power, Nat.lt_succ_of_le hs]
  | succ n ih =>
    simp only [power]
    rw [sum_comm]
    refine Eq.trans (sum_congr rfl ?_) ih
    intro u hu
    rw [← mul_sum, Q_row W (Nat.le_of_lt_succ (mem_range.mp hu)), mul_one]

/-- A label can remember a real event only if it participated in that event. -/
theorem buffer_support {t v : ℕ} (ht : t ≤ T) (hv : 0 < v) (l : L)
    (hA : A W t l v ≠ 0) : v ≤ t ∧ 0 < W.w v l := by
  induction t with
  | zero => simp [A, hv.ne'] at hA
  | succ t ih =>
    rw [A] at hA
    by_cases h : v = t + 1
    · subst v
      have hzero : A W t l (t + 1) = 0 := by
        by_contra hn
        exact Nat.not_succ_le_self t (ih (Nat.le_of_succ_le ht) hn).1
      refine ⟨le_rfl, lt_of_le_of_ne (W.nonneg hv ht l) ?_⟩
      intro hw
      simp [hzero, ← hw] at hA
    · have hn : A W t l v ≠ 0 := by
        intro ha
        simp [ha, h] at hA
      obtain ⟨hle, hp⟩ := ih (Nat.le_of_succ_le ht) hn
      exact ⟨Nat.le_succ_of_le hle, hp⟩

theorem shared_label {s v : ℕ} (hs : s ≤ T) (hv : 0 < v) (h : 0 < Q W s v) :
    v < s ∧ ∃ l, 0 < W.w s l ∧ 0 < W.w v l := by
  cases s with
  | zero => simp [Q, hv.ne'] at h
  | succ t =>
    rw [Q] at h
    obtain ⟨l, _, hn⟩ := exists_ne_zero_of_sum_ne_zero h.ne'
    have h₁ : W.w (t + 1) l ≠ 0 := left_ne_zero_of_mul hn
    have h₂ : A W t l v ≠ 0 := right_ne_zero_of_mul hn
    obtain ⟨hlt, hp⟩ := buffer_support W (Nat.le_of_succ_le hs) hv l h₂
    exact ⟨Nat.lt_succ_of_le hlt, l,
      lt_of_le_of_ne (W.nonneg (Nat.succ_pos t) hs l) (Ne.symm h₁), hp⟩

theorem strictly_earlier {s v : ℕ} (hs : s ≤ T) (hs₀ : 0 < s) (h : 0 < Q W s v) :
    v < s := by
  cases v with
  | zero => exact hs₀
  | succ v => exact (shared_label W hs (Nat.succ_pos v) h).1

theorem A_future {t v : ℕ} (ht : t ≤ T) (h : t < v) (l : L) : A W t l v = 0 := by
  by_contra hn
  exact h.not_ge (buffer_support W ht (Nat.zero_lt_of_lt h) l hn).1

theorem Q_future {s v : ℕ} (hs : s ≤ T) (h : s < v) : Q W s v = 0 := by
  by_contra hn
  have hp := lt_of_le_of_ne (Q_nonneg W hs v) (Ne.symm hn)
  exact h.not_ge (shared_label W hs (Nat.zero_lt_of_lt h) hp).1.le

/-- Expand the same powers at the first edge. -/
theorem power_succ_left (n : ℕ) {s : ℕ} (hs : s ≤ T) (v : ℕ) :
    power W (n + 1) s v = ∑ u ∈ range (T + 1), Q W s u * power W n u v := by
  induction n generalizing v with
  | zero =>
    by_cases hv : v ≤ T
    · simp [power, ite_mul, mul_ite, Nat.lt_succ_of_le hs, Nat.lt_succ_of_le hv]
    · simp [power, ite_mul, mul_ite, Nat.lt_succ_of_le hs, Q_future W hs (hs.trans_lt (lt_of_not_ge hv))]
  | succ n ih =>
    rw [power]
    simp only [ih]
    simp only [power, sum_mul, mul_sum, mul_assoc]
    rw [sum_comm]

/-- The initial record stays at the root for every positive number of steps. -/
theorem power_root (n v : ℕ) : power W n 0 v = if v = 0 then 1 else 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [power_succ_left W n (Nat.zero_le T)]
    simp [Q, ite_mul, ih]

variable {I : Type*} (x : ℕ → I → ℝ) (y : L → I → ℝ) (Δ : ℝ)

/-- Each participating vertex is at most Δ from the event in every coordinate. -/
def Near : Prop :=
  ∀ {s : ℕ}, 0 < s → s ≤ T → ∀ l, 0 < W.w s l → ∀ i, |x s i - y l i| ≤ Δ

theorem edge_drift (hxy : Near W x y Δ) {s v : ℕ} (hs : s ≤ T) (hv : 0 < v)
    (h : 0 < Q W s v) (i : I) : |x s i - x v i| ≤ 2 * Δ := by
  obtain ⟨hvs, l, hsl, hvl⟩ := shared_label W hs hv h
  have ha := hxy (hv.trans hvs) hs l hsl i
  have hb := hxy hv (hvs.le.trans hs) l hvl i
  rw [abs_sub_comm] at hb
  exact (abs_sub_le _ (y l i) _).trans ((add_le_add ha hb).trans_eq (two_mul Δ).symm)

/-- Positive entries of Q^n with a real endpoint witness bounded parameter drift.
No bound on the difference of the global time indices is needed. -/
theorem power_drift (hxy : Near W x y Δ) (n : ℕ) {s v : ℕ}
    (_hs : s ≤ T) (hv : 0 < v) (h : 0 < power W n s v) (i : I) :
    |x s i - x v i| ≤ 2 * (n : ℝ) * Δ := by
  induction n generalizing v with
  | zero =>
    by_cases heq : v = s
    · simp [heq]
    · simp [power, heq] at h
  | succ n ih =>
    rw [power] at h
    obtain ⟨u, hu, hne⟩ := exists_ne_zero_of_sum_ne_zero h.ne'
    have hut := Nat.le_of_lt_succ (mem_range.mp hu)
    have hp := lt_of_le_of_ne (power_nonneg W n s u) (Ne.symm (left_ne_zero_of_mul hne))
    have hq := lt_of_le_of_ne (Q_nonneg W hut v) (Ne.symm (right_ne_zero_of_mul hne))
    have hu₀ := hv.trans (shared_label W hut hv hq).1
    refine (abs_sub_le _ (x u i) _).trans ?_
    refine (add_le_add (ih hu₀ hp) (edge_drift W x y Δ hxy hut hv hq i)).trans_eq ?_
    rw [Nat.cast_add_one]
    ring

theorem path_drift (hxy : Near W x y Δ) (hΔ : 0 ≤ Δ) {D n s v : ℕ}
    (hn : n ≤ D) (hs : s ≤ T) (hv : 0 < v) (h : 0 < power W n s v) (i : I) :
    |x s i - x v i| ≤ 2 * (D : ℝ) * Δ := by
  refine (power_drift W x y Δ hxy n hs hv h i).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) zero_le_two) hΔ

#print axioms Q_row
#print axioms Q_nonneg
#print axioms power_root
#print axioms power_row
#print axioms power_nonneg
#print axioms power_succ_left
#print axioms mass_telescopes
#print axioms column_real
#print axioms column_root
#print axioms strictly_earlier
#print axioms shared_label
#print axioms path_drift

end Stitch.History
