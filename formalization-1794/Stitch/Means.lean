import Stitch.Windows
import Stitch.Static

/-!
# From finite Markov windows to the static feasible set

The four fixed rows are required at every state. The two remaining rows
are hypotheses on the means of the signed violations, with slack ρ.
-/
namespace Stitch.Means
noncomputable section
open Finset Windows Static
variable {S : Type*} [Fintype S] (Q : S → S → ℝ)

def mean8 (n : ℕ) (s : S) (f : S → V8) : V8 :=
  ⟨window Q n (fun v => (f v).xj) s, window Q n (fun v => (f v).yj) s,
   window Q n (fun v => (f v).xj') s, window Q n (fun v => (f v).yj') s,
   window Q n (fun v => (f v).xd) s, window Q n (fun v => (f v).yd) s,
   window Q n (fun v => (f v).xd') s, window Q n (fun v => (f v).yd') s⟩

def violation (b : ℝ) (x y x' : ℝ) := x + b*y - x' - (R*b-r)

structure Fixed (z : ℝ) (a : V8) : Prop where
  zj : a.yj + z*a.xj - a.yd ≤ R*z-r
  zj' : a.yj' + z*a.xj' - a.yd' ≤ R*z-r
  cj : a.xj' + a.yj' ≤ 2-q
  cd : a.xd' + a.yd' ≤ 2-q


private theorem run_add_mul (a : ℝ) (f g : S → ℝ) (t : ℕ) (s : S) :
    run Q (fun v => f v + a * g v) t s = run Q f t s + a * run Q g t s := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    simp only [run, ih, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun v _ => by rw [mul_add, mul_left_comm]

theorem window_add_mul (n : ℕ) (s : S) (a : ℝ) (f g : S → ℝ) :
    window Q n (fun v => f v + a * g v) s =
      window Q n f s + a * window Q n g s := by
  simp only [window, avg, run_add_mul, sum_add_distrib, ← mul_sum, add_div, mul_div_assoc]

theorem window_sub (n : ℕ) (s : S) (f g : S → ℝ) :
    window Q n (fun v => f v - g v) s = window Q n f s - window Q n g s := by
  simpa only [neg_one_mul, sub_eq_add_neg] using window_add_mul Q n s (-1) f g

theorem window_add (n : ℕ) (s : S) (f g : S → ℝ) :
    window Q n (fun v => f v + g v) s = window Q n f s + window Q n g s := by
  simpa only [one_mul] using window_add_mul Q n s 1 f g

theorem window_const (hsum : ∀ s, (∑ v, Q s v) = 1)
    {n : ℕ} (hn : 0 < n) (s : S) (a : ℝ) :
    window Q n (fun _ => a) s = a := by
  have hc (t : ℕ) (u : S) : run Q (fun _ => a) t u = a := by
    induction t generalizing u with
    | zero => rfl
    | succ t ih => simp only [run, ih, ← sum_mul, hsum, one_mul]
  simp only [window, avg, hc, sum_const, card_range, nsmul_eq_mul]
  rw [mul_comm, mul_div_cancel_right₀ _ (Nat.cast_pos.mpr hn).ne']

theorem window_mono (hnn : ∀ s v, 0 ≤ Q s v) (n : ℕ) (s : S)
    {f g : S → ℝ} (h : ∀ v, f v ≤ g v) : window Q n f s ≤ window Q n g s := by
  have hm (t : ℕ) (u : S) : run Q f t u ≤ run Q g t u := by
    induction t generalizing u with
    | zero => exact h u
    | succ t ih =>
      rw [run, run]
      exact sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (ih v) (hnn u v)
  exact div_le_div_of_nonneg_right (sum_le_sum fun t _ => hm (t+1) s) (Nat.cast_nonneg _)

theorem window_violation (hsum : ∀ s, (∑ v, Q s v) = 1)
    {n : ℕ} (hn : 0 < n) (s : S) (b : ℝ) (x y x' : S → ℝ) :
    window Q n (fun v => violation b (x v) (y v) (x' v)) s =
      violation b (window Q n x s) (window Q n y s) (window Q n x' s) := by
  unfold violation
  rw [window_sub, window_const Q hsum hn, window_sub, window_add_mul]

theorem average (hnn : ∀ s v, 0 ≤ Q s v) (hsum : ∀ s, (∑ v, Q s v) = 1)
    {n : ℕ} (hn : 0 < n) (s : S) (f : S → V8) {b z ρ : ℝ}
    (hu : ∀ v, InCube (f v)) (hf : ∀ v, Fixed z (f v))
    (hj : window Q n (fun v => violation b (f v).xj (f v).yj (f v).xj') s ≤ ρ)
    (hd : window Q n (fun v => violation b (f v).xd (f v).yd (f v).xd') s ≤ ρ) :
    InCube (mean8 Q n s f) ∧ Feasible (pointRows b z) ρ (mean8 Q n s f) := by
  have cube (g : S → ℝ) (h : ∀ v, I (g v)) : I (window Q n g s) := by
    constructor
    · simpa only [window_const Q hsum hn] using
        window_mono Q hnn n s (f := fun _ => 0) (g := g) (fun v => (h v).1)
    · simpa only [window_const Q hsum hn] using
        window_mono Q hnn n s (f := g) (g := fun _ => 1) (fun v => (h v).2)
  have upper (g : S → ℝ) (a : ℝ) (h : ∀ v, g v ≤ a) : window Q n g s ≤ a := by
    simpa only [window_const Q hsum hn] using
      window_mono Q hnn n s (f := g) (g := fun _ => a) h
  have zrow (x y d : S → ℝ) (h : ∀ v, y v + z * x v - d v ≤ R*z-r) :
      window Q n y s + z * window Q n x s - window Q n d s ≤ R*z-r := by
    simpa only [window_sub, window_add_mul] using upper (fun v => y v + z * x v - d v) _ h
  have cap (x y : S → ℝ) (h : ∀ v, x v + y v ≤ 2-q) :
      window Q n x s + window Q n y s ≤ 2-q := by
    simpa only [window_add] using upper (fun v => x v + y v) _ h
  rw [window_violation Q hsum hn, violation] at hj hd
  constructor
  · exact ⟨cube _ (fun v => (hu v).xj), cube _ (fun v => (hu v).yj),
      cube _ (fun v => (hu v).xj'), cube _ (fun v => (hu v).yj'),
      cube _ (fun v => (hu v).xd), cube _ (fun v => (hu v).yd),
      cube _ (fun v => (hu v).xd'), cube _ (fun v => (hu v).yd')⟩
  · constructor <;> simp only [mean8, pointRows]
    · linarith only [hj]
    · linarith only [hd]
    · exact zrow _ _ _ (fun v => (hf v).zj)
    · exact zrow _ _ _ (fun v => (hf v).zj')
    · exact cap _ _ (fun v => (hf v).cj)
    · exact cap _ _ (fun v => (hf v).cd)

#print axioms window_violation
#print axioms average

end
end Stitch.Means
