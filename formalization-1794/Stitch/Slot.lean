import Stitch.Matching
import Stitch.Windows

/-!
# From the outer window inequalities to a single slot in (5)

The history term in `cost` is the frozen prediction, with the sign of
−Z in dynamic.md, §5. The current positive column term is assigned to
the j slot (ι = 1), regardless of the mass carried by this slot.
The last term in `slot` records the corresponding mass correction.
-/

namespace Stitch.Slot
noncomputable section
open Finset Windows Matching
variable {S : Type*} [Fintype S] (Q : S → S → ℝ)

/-- The non-anchor part of the prediction for one payoff signal in (6). -/
def tail (B K : ℕ) (m : ℝ) (θ : ℕ → ℝ) (y y' : S → ℝ) (s : S) : ℝ :=
  m / K * ∑ i ∈ range K, window Q (len B i) (blend (θ i) y y') s

/-- Negative of the frozen test value Z at state v. Here x₀ and y₀ are
the row and column payoffs of the anchor at this comparison slot. -/
def cost (B K : ℕ) (r A γ m x₀ y₀ : ℝ) (θ : ℕ → ℝ)
    (M x y x' y' : S → ℝ) (v : S) : ℝ :=
  γ*x₀ + tail Q B K m θ x x' v + A*(γ*y₀ + tail Q B K m θ y y' v)
    - x v - A*M v + r*(1+A)

/-- Sum of the endpoint formulas for (3), evaluated on the actual signals. -/
def cells (B K : ℕ) (s : S) (A m ι : ℝ) (ω θ : ℕ → ℝ) (x y x' y' : S → ℝ) : ℝ :=
  ∑ i ∈ range K, cell K A m ι ω θ (signal Q B s x) (signal Q B s y)
    (signal Q B s x' - signal Q B s x) (signal Q B s y' - signal Q B s y) i

private theorem run_add (f g : S → ℝ) (n : ℕ) (s : S) :
    run Q (fun v => f v + g v) n s = run Q f n s + run Q g n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [run, ih, mul_add, sum_add_distrib]

private theorem run_sub (f g : S → ℝ) (n : ℕ) (s : S) :
    run Q (fun v => f v - g v) n s = run Q f n s - run Q g n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [run, ih, mul_sub, sum_sub_distrib]

private theorem run_mul (a : ℝ) (f : S → ℝ) (n : ℕ) (s : S) :
    run Q (fun v => a * f v) n s = a * run Q f n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [run, ih, mul_sum]
    exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

private theorem run_const (hsum : ∀ s, (∑ v, Q s v) = 1) (a : ℝ) (n : ℕ) (s : S) :
    run Q (fun _ => a) n s = a := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [run, ih, ← sum_mul, hsum, one_mul]

private theorem run_sum (K : ℕ) (f : ℕ → S → ℝ) (n : ℕ) (s : S) :
    run Q (fun v => ∑ i ∈ range K, f i v) n s = ∑ i ∈ range K, run Q (f i) n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [run, ih, mul_sum]
    rw [sum_comm]

private theorem window_cost (hsum : ∀ s, (∑ v, Q s v) = 1) {n : ℕ} (hn : 0 < n)
    (B K : ℕ) (s : S) (r A γ m x₀ y₀ : ℝ) (θ : ℕ → ℝ) (M x y x' y' : S → ℝ) :
    window Q n (cost Q B K r A γ m x₀ y₀ θ M x y x' y') s =
      γ*x₀ + window Q n (tail Q B K m θ x x') s +
      A*(γ*y₀ + window Q n (tail Q B K m θ y y') s)
      - window Q n x s - A*window Q n M s + r*(1+A) := by
  have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  unfold cost
  simp only [window, avg, run_add, run_sub, run_mul, run_const Q hsum,
    sum_add_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum,
    add_div, sub_div]
  field_simp

private theorem window_sum (n K : ℕ) (s : S) (a : ℝ) (f : ℕ → S → ℝ) :
    window Q n (fun v => a * ∑ i ∈ range K, f i v) s =
      a * ∑ i ∈ range K, window Q n (f i) s := by
  simp only [window, avg, run_mul, run_sum, ← mul_sum]
  rw [mul_div_assoc, sum_comm]
  simp only [div_eq_mul_inv, ← sum_mul]

private theorem window_tail (n B K : ℕ) (s : S) (m : ℝ) (θ : ℕ → ℝ) (f g : S → ℝ) :
    window Q n (tail Q B K m θ f g) s =
      m / K * ∑ i ∈ range K, window Q n (window Q (len B i) (blend (θ i) f g)) s := by
  exact window_sum Q n K s (m / K) (fun i => window Q (len B i) (blend (θ i) f g))

private def collapsed (B K k : ℕ) (s : S) (m : ℝ) (θ : ℕ → ℝ) (f g : S → ℝ) : ℝ :=
  m / K * ∑ i ∈ range K, window Q (len B (max k i)) (blend (θ i) f g) s

private theorem collapse_le (hnn : ∀ s v, 0 ≤ Q s v) (hsum : ∀ s, (∑ v, Q s v) = 1)
    {B K k : ℕ} (hB : 0 < B) (hK : 0 < K) (hk : k ∈ range K)
    (s : S) {m : ℝ} (hm : 0 ≤ m) (θ : ℕ → ℝ) (f g : S → ℝ)
    (hf : ∀ i v, 0 ≤ blend (θ i) f g v ∧ blend (θ i) f g v ≤ 1) :
    collapsed Q B K k s m θ f g ≤ window Q (len B k) (tail Q B K m θ f g) s +
      m * (1 / (B : ℝ) + 1 / (K : ℝ)) := by
  have h := (abs_le.mp (collapse_bound Q hnn hsum hB hK hk s
    (fun i => blend (θ i) f g) hf)).1
  rw [collapseError, sum_sub_distrib] at h
  rw [collapsed, window_tail]
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [mul_le_mul_of_nonneg_left h hm]

/-- The positive current column term is independent of the outer weights. -/
private theorem sum_collapsed (B K : ℕ) (s : S) (A m ι : ℝ) (ω θ : ℕ → ℝ)
    (x y x' y' : S → ℝ) :
    (∑ k ∈ range K, ω k * (window Q (len B k) x s - collapsed Q B K k s m θ x x' -
      A * collapsed Q B K k s m θ y y')) =
      cells Q B K s A m ι ω θ x y x' y' - A * (ι * tail Q B K m θ y y' s) := by
  rw [cells, ← window_matching]
  have row (k : ℕ) :
      ω k * (window Q (len B k) x s - collapsed Q B K k s m θ x x' -
        A * collapsed Q B K k s m θ y y') =
      ω k * window Q (len B k) x s -
        m / K * ∑ i ∈ range K, ω k *
          (window Q (len B (max k i)) (blend (θ i) x x') s +
            A * window Q (len B (max k i)) (blend (θ i) y y') s) := by
    simp only [collapsed, mul_add, sum_add_distrib, ← mul_sum]
    ring
  simp only [row, sum_sub_distrib, ← mul_sum, tail]
  ring

/-- A single comparison slot in §6. The weights may have any nonnegative
mass, including zero. For the j slot use ι = 1 and yc = y₀. For the d slot
use ι = 0 and the anchor difference bound from (2). Both slots use the
same cur (the current non-anchor column payoff for j), so the two terms
A * (mass - ι) * cur cancel when the masses sum to one. The window bounds
in the application use ρ = ε + η and δ = 2η + 2Δ. -/
theorem slot (hnn : ∀ s v, 0 ≤ Q s v) (hsum : ∀ s, (∑ v, Q s v) = 1)
    {B K : ℕ} (hB : 0 < B) (hK : 0 < K) (s : S)
    {r A γ m x₀ y₀ yc cur cap ι ρ δ : ℝ} (hA : 0 ≤ A) (hm : 0 ≤ m) (hg : 0 ≤ γ)
    (ω θ : ℕ → ℝ) (M x y x' y' : S → ℝ)
    (hω : ∀ k ∈ range K, 0 ≤ ω k)
    (hx : ∀ i v, 0 ≤ blend (θ i) x x' v ∧ blend (θ i) x x' v ≤ 1)
    (hy : ∀ i v, 0 ≤ blend (θ i) y y' v ∧ blend (θ i) y y' v ≤ 1)
    (hx₀ : r ≤ x₀) (hy₀ : yc - y₀ ≤ (1-ι)*cap)
    (hc : ι * cur = ι * tail Q B K m θ y y' s)
    (hM : ∀ k ∈ range K, window Q (len B k) M s ≤ γ*yc + cur + δ)
    (hcost : ∀ k ∈ range K, window Q (len B k) (cost Q B K r A γ m x₀ y₀ θ M x y x' y') s ≤ ρ) :
    (∑ k ∈ range K, ω k) * (r*(1+γ+A) - A*γ*(1-ι)*cap - ρ - A*δ -
        (1+A)*m*(1/(B:ℝ)+1/(K:ℝ))) ≤
      cells Q B K s A m ι ω θ x y x' y' + A*((∑ k ∈ range K, ω k)-ι)*cur := by
  have h (k : ℕ) (hk : k ∈ range K) :
      r*(1+γ+A) - A*γ*(1-ι)*cap - ρ - A*δ - (1+A)*m*(1/(B:ℝ)+1/(K:ℝ)) ≤
        window Q (len B k) x s - collapsed Q B K k s m θ x x' -
        A * collapsed Q B K k s m θ y y' + A * cur := by
    have hw := hcost k hk
    have hn : 0 < len B k := pow_pos hB _
    rw [window_cost Q hsum hn] at hw
    have hxk := collapse_le Q hnn hsum hB hK hk s hm θ x x' hx
    have hyk := collapse_le Q hnn hsum hB hK hk s hm θ y y' hy
    linarith only [hw, hxk, mul_le_mul_of_nonneg_left hyk hA,
      mul_le_mul_of_nonneg_left (hM k hk) hA, mul_le_mul_of_nonneg_left hx₀ hg,
      mul_le_mul_of_nonneg_left hy₀ (mul_nonneg hA hg)]
  have hsum' := sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (h k hk) (hω k hk)
  rw [← sum_mul] at hsum'
  apply hsum'.trans_eq
  simp only [mul_add, sum_add_distrib]
  rw [sum_collapsed Q B K s A m ι ω θ x y x' y', ← hc, ← sum_mul]
  ring

#print axioms slot

end
end Stitch.Slot
