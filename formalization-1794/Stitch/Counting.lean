import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! The finite-state argument. The initial record is separated from the real
events, so the absorbing loop is never counted twice as a first visit. -/
namespace Stitch.Counting
noncomputable section
open Finset
variable {E : Type*} [Fintype E]

structure Chain (E : Type*) [Fintype E] where
  Q : E → E → ℝ
  root : E → ℝ
  nn : ∀ s v, 0 ≤ Q s v
  rn : ∀ s, 0 ≤ root s
  row : ∀ s, root s + (∑ v, Q s v) = 1
  col : ∀ v, (∑ s, Q s v) ≤ 1

variable (C : Chain E)

/-- Expected value at time n. The extra point is absorbing with value a. -/
def walk (f : E → ℝ) (a : ℝ) : ℕ → E → ℝ
  | 0, s => f s
  | n+1, s => C.root s * a + ∑ v, C.Q s v * walk f a n v

/-- Probability of seeing the initial record or a real value ≥ b
in the next n transitions, excluding the starting point. -/
def hit (M : E → ℝ) (b : ℝ) : ℕ → E → ℝ
  | 0, _ => 0
  | n+1, s => C.root s + ∑ v, C.Q s v * (if b ≤ M v then 1 else hit M b n v)

variable (M : E → ℝ) (b : ℝ)

theorem hit_nn (n : ℕ) (s : E) : 0 ≤ hit C M b n s := by
  induction n generalizing s with
  | zero => simp [hit]
  | succ n ih =>
    rw [hit]
    refine add_nonneg (C.rn s) (sum_nonneg fun v _ => mul_nonneg (C.nn s v) ?_)
    split
    · exact zero_le_one
    · exact ih v

theorem hit_le_one (n : ℕ) (s : E) : hit C M b n s ≤ 1 := by
  induction n generalizing s with
  | zero => simp [hit]
  | succ n ih =>
    rw [hit]
    apply le_trans _ (C.row s).le
    refine add_le_add le_rfl (sum_le_sum fun v _ => mul_le_of_le_one_right (C.nn s v) ?_)
    split
    · exact le_rfl
    · exact ih v

theorem hit_length (s : E) : Monotone (fun n => hit C M b n s) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing s with
  | zero =>
    exact (show hit C M b 0 s = 0 by rfl).le.trans (hit_nn C M b 1 s)
  | succ n ih =>
    change hit C M b (n+1) s ≤ hit C M b (n+1+1) s
    rw [hit, hit]
    refine add_le_add le_rfl (sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (C.nn s v))
    split
    · exact le_rfl
    · exact ih v

theorem hit_threshold {a : ℝ} (hab : a ≤ b) (n : ℕ) (s : E) :
    hit C M b n s ≤ hit C M a n s := by
  induction n generalizing s with
  | zero => simp [hit]
  | succ n ih =>
    rw [hit, hit]
    refine add_le_add le_rfl (sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (C.nn s v))
    by_cases hv : b ≤ M v
    · rw [if_pos hv, if_pos (hab.trans hv)]
    · rw [if_neg hv]
      split
      · exact hit_le_one C M b n v
      · exact ih v

/-- The true column bound is used here, not an assumption on powers. -/
theorem contract (f : E → ℝ) (hf : ∀ v, 0 ≤ f v) :
    (∑ s, ∑ v, C.Q s v * f v) ≤ ∑ v, f v := by
  rw [sum_comm]
  refine sum_le_sum fun v _ => ?_
  rw [← sum_mul]
  exact mul_le_of_le_one_left (hf v) (C.col v)

def level (M : E → ℝ) (b : ℝ) : ℝ := ∑ v, if b ≤ M v then (1 : ℝ) else 0

theorem total_hit {V : ℝ} (hV : ∑ s, C.root s ≤ V) (D : ℕ) :
    (∑ s, hit C M b D s) ≤ D * (V + level M b) := by
  induction D with
  | zero => simp [hit]
  | succ n ih =>
    let f := fun v => if b ≤ M v then (1 : ℝ) else hit C M b n v
    have hf (v : E) : 0 ≤ f v := by
      dsimp [f]
      split
      · exact zero_le_one
      · exact hit_nn C M b n v
    have hu : ∑ v, f v ≤ level M b + ∑ v, hit C M b n v := by
      unfold level
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro v _
      dsimp [f]
      split
      · exact le_add_of_nonneg_right (hit_nn C M b n v)
      · simp
    simp only [hit, sum_add_distrib, Nat.cast_succ]
    have hh := (contract C f hf).trans hu
    change ∑ s, C.root s + ∑ s, ∑ v, C.Q s v * f v ≤ _
    linarith


/-- If every start sees a rise or the initial record with probability at
least η, each level must be small relative to the next. -/
theorem level_step {D : ℕ} {V η : ℝ} (hV : ∑ s, C.root s ≤ V)
    (h : ∀ s, η ≤ hit C M (M s + η) D s) (k : ℕ) :
    η * level M (k * η) ≤ D * (V + level M ((k+1 : ℕ) * η)) := by
  refine le_trans ?_ (total_hit C M _ hV D)
  unfold level
  rw [mul_sum]
  apply sum_le_sum
  intro s _
  split
  next hs =>
    rw [mul_one]
    refine (h s).trans (hit_threshold C M _ ?_ D s)
    rw [Nat.cast_succ, add_mul, one_mul]
    exact add_le_add hs le_rfl
  next =>
    rw [mul_zero]
    exact hit_nn C M _ D s

/-- Reverse recurrence in the paper, indexed by number of levels left.
One may use real values without rounding. -/
def bound (D : ℕ) (V η : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => D * (V + bound D V η n) / η

theorem level_bound {D : ℕ} {V η : ℝ} (hV : ∑ s, C.root s ≤ V) (he : 0 < η)
    (hm : ∀ s, M s ≤ 1) (h : ∀ s, η ≤ hit C M (M s + η) D s)
    (n k : ℕ) (hk : 1 < ((k+n : ℕ) : ℝ) * η) :
    level M (k * η) ≤ bound D V η n := by
  induction n generalizing k with
  | zero =>
    simp only [Nat.add_zero] at hk
    have hn (s : E) : ¬ (k : ℝ) * η ≤ M s := not_le.mpr ((hm s).trans_lt hk)
    simp [level, hn, bound]
  | succ n ih =>
    have hn := ih (k+1) (by rw [show k+1+n = k+n.succ by omega]; exact hk)
    rw [bound, le_div_iff₀ he, mul_comm]
    refine (level_step C M hV h k).trans ?_
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hn) (Nat.cast_nonneg D)

/-- Existence of a single quiet start for *all* the windows at once. -/
theorem quiet {D n : ℕ} {V η : ℝ} (hV : ∑ s, C.root s ≤ V) (he : 0 < η)
    (h0 : ∀ s, 0 ≤ M s) (h1 : ∀ s, M s ≤ 1) (hn : 1 < (n : ℝ) * η)
    (hT : bound D V η n < (Fintype.card E : ℝ)) :
    ∃ s, hit C M (M s + η) D s < η := by
  by_contra h
  have hp (s : E) : η ≤ hit C M (M s + η) D s :=
    le_of_not_gt fun hs => h ⟨s, hs⟩
  have hc := level_bound C M hV he h1 hp n 0 (by simpa using hn)
  have hl : level M (0 * η) = (Fintype.card E : ℝ) := by simp [level, h0]
  simp only [Nat.cast_zero] at hc
  exact not_le_of_gt hT (hl ▸ hc)


/-- Paths here use only real-to-real edges. -/
inductive Path (C : Chain E) : E → ℕ → E → Prop
  | stop (s : E) : Path C s 0 s
  | step {s v u : E} {n : ℕ} (h : 0 < C.Q s v) (p : Path C v n u) :
      Path C s (n+1) u

theorem walk_le_one {f : E → ℝ} {a : ℝ} (hf : ∀ v, f v ≤ 1) (ha : a ≤ 1)
    (n : ℕ) (s : E) : walk C f a n s ≤ 1 := by
  induction n generalizing s with
  | zero => exact hf s
  | succ n ih =>
    rw [walk]
    refine le_trans ?_ (C.row s).le
    exact add_le_add (mul_le_of_le_one_right (C.rn s) ha)
      (sum_le_sum fun v _ => mul_le_of_le_one_right (C.nn s v) (ih v))

theorem one_step (s : E) (hb : 0 ≤ b) {a : ℝ} (ha : a ≤ 1)
    {f g : E → ℝ} (hs : ∀ v, 0 < C.Q s v → f v ≤ b + g v) :
    C.root s * a + ∑ v, C.Q s v * f v ≤ b + (C.root s + ∑ v, C.Q s v * g v) := by
  have h : (∑ v, C.Q s v * f v) ≤ ∑ v, C.Q s v * (b + g v) := by
    apply sum_le_sum
    intro v _
    rcases (C.nn s v).eq_or_lt with h0 | hp
    · simp [← h0]
    · exact mul_le_mul_of_nonneg_left (hs v hp) hp.le
  simp only [mul_add, sum_add_distrib, ← sum_mul] at h
  have hh := mul_le_of_le_one_left hb (show ∑ v, C.Q s v ≤ 1 by
    linarith [C.rn s, C.row s])
  linarith [mul_le_of_le_one_right (C.rn s) ha]


/-- Upper bound for the best-response value. Only one η is
charged on the exceptional paths. -/
theorem walk_value (hm : ∀ v, M v ≤ 1) (hb : 0 ≤ b)
    {a : ℝ} (ha : a ≤ 1) (n : ℕ) (s : E) :
    walk C M a (n+1) s ≤ b + hit C M b (n+1) s := by
  induction n generalizing s with
  | zero =>
    rw [walk, hit]
    apply one_step C _ s hb ha
    intro v _
    rw [walk]
    split
    · exact (hm v).trans (le_add_of_nonneg_left hb)
    next h => simp [hit, le_of_not_ge h]
  | succ n ih =>
    rw [walk, hit]
    apply one_step C _ s hb ha
    intro v _
    split
    · exact (walk_le_one C hm ha _ v).trans (le_add_of_nonneg_left hb)
    · exact ih v

/-- A cost bound is needed only at reachable real states. The initial
cost may be as large as 1. Apply this to -Z or the second feedback violation. -/
theorem walk_cost {f : E → ℝ} {a δ : ℝ} (ha : a ≤ 1) (hd : 0 ≤ δ)
    (n : ℕ) (s : E) (hf : ∀ v, Path C s n v → f v ≤ δ) :
    walk C f a n s ≤ δ + hit C M b n s := by
  induction n generalizing s with
  | zero => simpa [walk, hit] using hf s (.stop s)
  | succ n ih =>
    rw [walk, hit]
    apply one_step C δ s hd ha
    intro v hv
    have hv' := ih v (fun u hu => hf u (.step hv hu))
    split
    · exact hv'.trans (add_le_add le_rfl (hit_le_one C M b n v))
    · exact hv'

#print axioms quiet
#print axioms walk_value
#print axioms walk_cost
end
end Stitch.Counting

