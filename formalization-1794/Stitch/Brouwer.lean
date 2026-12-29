import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Order.Lattice

/-!
# Fixed points on a closed real square

On a square grid, take two real labels with prescribed values on opposite
sides. Assign to each oriented grid edge the change of the first label
times the second label at its starting point. If one label is constant
on each cell, then the sum along each horizontal row stays the same
from bottom to top, which contradicts the boundary values.

Apply this argument to signs of the two components of the displacement.
In the absence of a fixed point, compactness gives a positive minimum of
the maximum absolute displacement. On a sufficiently fine grid, uniform
continuity would therefore make one sign constant on every cell.
-/

noncomputable section
namespace Stitch.Brouwer

open Finset Set

/-- The values at all four corners agree. -/
def ConstantCell (P : ℕ → ℕ → ℝ) (i j : ℕ) : Prop :=
  P (i+1) j = P i j ∧ P i (j+1) = P i j ∧ P (i+1) (j+1) = P i j

/-- Some cell has variation in both labels. -/
theorem grid_crossing {n : ℕ} (P Q : ℕ → ℕ → ℝ)
    (left : ∀ j ≤ n, P 0 j = 1) (right : ∀ j ≤ n, P n j = 0)
    (bottom : ∀ i ≤ n, Q i 0 = 1) (top : ∀ i ≤ n, Q i n = 0) :
    ∃ i < n, ∃ j < n, ¬ ConstantCell P i j ∧ ¬ ConstantCell Q i j := by
  by_contra! h
  let H (i j : ℕ) := Q i j * (P (i+1) j - P i j)
  let V (i j : ℕ) := Q i j * (P i (j+1) - P i j)
  have cell (i j : ℕ) (hi : i < n) (hj : j < n) :
      H i (j+1) - H i j = V (i+1) j - V i j := by
    by_cases hp : ConstantCell P i j
    · simp [H, V, hp.1, hp.2.1, hp.2.2]
    · have hq : ConstantCell Q i j := h i hi j hj hp
      simp only [H, V, hq.1, hq.2.1]
      ring
  have row (j : ℕ) (hj : j < n) :
      ∑ i ∈ range n, H i (j+1) = ∑ i ∈ range n, H i j := by
    apply sub_eq_zero.mp
    rw [← sum_sub_distrib]
    calc
      _ = ∑ i ∈ range n, (V (i+1) j - V i j) :=
        sum_congr rfl fun i hi => cell i j (mem_range.mp hi) hj
      _ = V n j - V 0 j := sum_range_sub (fun i => V i j) n
      _ = 0 := by simp [V, left _ hj.le, left _ hj, right _ hj.le, right _ hj]
  have all_rows (j : ℕ) (hj : j ≤ n) : ∑ i ∈ range n, H i j = -1 := by
    induction j with
    | zero =>
      calc
        _ = ∑ i ∈ range n, (P (i+1) 0 - P i 0) := by
          refine sum_congr rfl fun i hi => ?_
          simp only [H, bottom i (mem_range.mp hi).le, one_mul]
        _ = P n 0 - P 0 0 := sum_range_sub (fun i => P i 0) n
        _ = -1 := by simp [left _ (Nat.zero_le n), right _ (Nat.zero_le n)]
    | succ j ih => exact (row j hj).trans (ih (Nat.le_of_succ_le hj))
  have ht : ∑ i ∈ range n, H i n = 0 := by
    refine sum_eq_zero fun i hi => ?_
    simp only [H, top i (mem_range.mp hi).le, zero_mul]
  exact neg_ne_zero.mpr one_ne_zero ((all_rows n le_rfl).symm.trans ht)

private theorem exists_mesh {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ) :
    ∃ n : ℕ, ∃ t : ℕ → ℝ, t 0 = a ∧ t n = b ∧
      (∀ i ≤ n, t i ∈ Icc a b) ∧ ∀ i, dist (t i) (t (i+1)) < δ := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / δ)
  have hn' : (0 : ℝ) < n := (div_pos (sub_pos.mpr hab) hδ).trans hn
  let step := (b - a) / n
  have hpos : 0 < step := div_pos (sub_pos.mpr hab) hn'
  have hsmall : step < δ := (div_lt_iff₀ hn').mpr (by
    rw [mul_comm]; exact (div_lt_iff₀ hδ).mp hn)
  have hend : (n : ℝ) * step = b - a := mul_div_cancel₀ _ hn'.ne'
  refine ⟨n, fun i => a + i * step, by simp, by simp [hend], ?_, ?_⟩
  · intro i hi
    refine ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hpos.le), ?_⟩
    have h := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi : (i : ℝ) ≤ n) hpos.le
    dsimp
    linarith only [hend, h]
  · intro i
    dsimp only
    rw [dist_comm, Real.dist_eq, Nat.cast_add, Nat.cast_one,
      show a + (i + 1 : ℝ) * step - (a + i * step) = step by ring, abs_of_pos hpos]
    exact hsmall

/-- Ties are positive on the lower face and negative elsewhere. -/
private def sign (a x d : ℝ) : ℝ := if 0 < d ∨ (d = 0 ∧ x = a) then 1 else 0

private theorem sign_lower {a d : ℝ} (hd : 0 ≤ d) : sign a a d = 1 := by
  rcases hd.eq_or_lt with h|h
  · simp [sign, ← h]
  · simp [sign, h]

private theorem sign_upper {a b d : ℝ} (hab : a < b) (hd : d ≤ 0) : sign a b d = 0 := by
  simp [sign, hd.not_gt, hab.ne']

private theorem sign_eq_of_close {a x y d e ε : ℝ} (hε : 0 < ε)
    (hd : ε ≤ |d|) (h : dist d e < ε) : sign a y e = sign a x d := by
  rw [Real.dist_eq, abs_lt] at h
  rcases le_abs.mp hd with h₁|h₁
  · have h₂ : 0 < e := by linarith
    simp [sign, h₂, hε.trans_le h₁]
  · have h₂ : e < 0 := by linarith
    have h₃ : d < 0 := by linarith
    simp [sign, h₂.not_gt, h₃.not_gt, h₂.ne, h₃.ne]

/-- Poincaré–Miranda in two dimensions, with weak sign conditions on faces. -/
theorem miranda {a b : ℝ} (hab : a < b) {u v : ℝ × ℝ → ℝ}
    (hu : ContinuousOn u (Icc a b ×ˢ Icc a b))
    (hv : ContinuousOn v (Icc a b ×ˢ Icc a b))
    (left : ∀ y ∈ Icc a b, 0 ≤ u (a,y)) (right : ∀ y ∈ Icc a b, u (b,y) ≤ 0)
    (bottom : ∀ x ∈ Icc a b, 0 ≤ v (x,a)) (top : ∀ x ∈ Icc a b, v (x,b) ≤ 0) :
    ∃ x ∈ Icc a b ×ˢ Icc a b, u x = 0 ∧ v x = 0 := by
  let S := Icc a b ×ˢ Icc a b
  have compact : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have nonempty : S.Nonempty := ⟨(a,a), ⟨le_rfl, hab.le⟩, ⟨le_rfl, hab.le⟩⟩
  obtain ⟨x, hx, hmin⟩ := compact.exists_isMinOn nonempty (hu.abs.sup hv.abs)
  let ε := max |u x| |v x|
  rcases le_or_gt ε 0 with hzero | hε
  · obtain ⟨h₁, h₂⟩ := max_le_iff.mp hzero
    exact ⟨x, hx, abs_nonpos_iff.mp h₁, abs_nonpos_iff.mp h₂⟩
  obtain ⟨δ, hδ, hcont⟩ := Metric.uniformContinuousOn_iff.mp
    (compact.uniformContinuousOn_of_continuous (hu.prodMk hv)) ε hε
  obtain ⟨n, t, t₀, tₙ, ht, step⟩ := exists_mesh hab hδ
  let P (i j : ℕ) := sign a (t i) (u (t i, t j))
  let Q (i j : ℕ) := sign a (t j) (v (t i, t j))
  have hl (j) (hj : j ≤ n) : P 0 j = 1 := by
    simp only [P, t₀]
    exact sign_lower (left _ (ht _ hj))
  have hr (j) (hj : j ≤ n) : P n j = 0 := by
    simp only [P, tₙ]
    exact sign_upper hab (right _ (ht _ hj))
  have hb (i) (hi : i ≤ n) : Q i 0 = 1 := by
    simp only [Q, t₀]
    exact sign_lower (bottom _ (ht _ hi))
  have ht' (i) (hi : i ≤ n) : Q i n = 0 := by
    simp only [Q, tₙ]
    exact sign_upper hab (top _ (ht _ hi))
  obtain ⟨i, hi, j, hj, hp, hq⟩ := grid_crossing P Q hl hr hb ht'
  have base : (t i, t j) ∈ S := ⟨ht _ hi.le, ht _ hj.le⟩
  have close (i' j' : ℕ) (hi' : i' = i ∨ i' = i+1) (hj' : j' = j ∨ j' = j+1) :
      dist (u (t i, t j)) (u (t i', t j')) < ε ∧
      dist (v (t i, t j)) (v (t i', t j')) < ε := by
    have mem : (t i', t j') ∈ S := ⟨ht _ (by omega), ht _ (by omega)⟩
    have near : dist (t i, t j) (t i', t j') < δ := by
      rw [Prod.dist_eq, max_lt_iff]
      constructor
      · rcases hi' with rfl|rfl
        · simpa using hδ
        · exact step _
      · rcases hj' with rfl|rfl
        · simpa using hδ
        · exact step _
    exact max_lt_iff.mp (hcont _ base _ mem near)
  have bound : ε ≤ max |u (t i, t j)| |v (t i, t j)| := hmin base
  exfalso
  rcases le_max_iff.mp bound with h|h
  · apply hp
    exact ⟨sign_eq_of_close hε h (close _ _ (.inr rfl) (.inl rfl)).1,
      sign_eq_of_close hε h (close _ _ (.inl rfl) (.inr rfl)).1,
      sign_eq_of_close hε h (close _ _ (.inr rfl) (.inr rfl)).1⟩
  · apply hq
    exact ⟨sign_eq_of_close hε h (close _ _ (.inr rfl) (.inl rfl)).2,
      sign_eq_of_close hε h (close _ _ (.inl rfl) (.inr rfl)).2,
      sign_eq_of_close hε h (close _ _ (.inr rfl) (.inr rfl)).2⟩

/-- Brouwer's fixed-point theorem on a closed real square, including a singleton. -/
theorem square {a b : ℝ} (hab : a ≤ b) {f : ℝ × ℝ → ℝ × ℝ}
    (hf : ContinuousOn f (Icc a b ×ˢ Icc a b))
    (hm : MapsTo f (Icc a b ×ˢ Icc a b) (Icc a b ×ˢ Icc a b)) :
    ∃ x ∈ Icc a b ×ˢ Icc a b, f x = x := by
  rcases hab.eq_or_lt with rfl|hab
  · have ha : (a,a) ∈ Icc a a ×ˢ Icc a a := ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩
    have h := hm ha
    exact ⟨_, ha, Prod.ext (le_antisymm h.1.2 h.1.1) (le_antisymm h.2.2 h.2.1)⟩
  have hu : ContinuousOn (fun z => (f z).1 - z.1) (Icc a b ×ˢ Icc a b) :=
    hf.fst.sub continuous_fst.continuousOn
  have hv : ContinuousOn (fun z => (f z).2 - z.2) (Icc a b ×ˢ Icc a b) :=
    hf.snd.sub continuous_snd.continuousOn
  obtain ⟨x, hx, h₁, h₂⟩ := miranda hab hu hv
    (fun y hy => sub_nonneg.mpr (hm (x := (a,y)) ⟨⟨le_rfl, hab.le⟩, hy⟩).1.1)
    (fun y hy => sub_nonpos.mpr (hm (x := (b,y)) ⟨⟨hab.le, le_rfl⟩, hy⟩).1.2)
    (fun x hx => sub_nonneg.mpr (hm (x := (x,a)) ⟨hx, ⟨le_rfl, hab.le⟩⟩).2.1)
    (fun x hx => sub_nonpos.mpr (hm (x := (x,b)) ⟨hx, ⟨hab.le, le_rfl⟩⟩).2.2)
  exact ⟨x, hx, Prod.ext (sub_eq_zero.mp h₁) (sub_eq_zero.mp h₂)⟩

#print axioms grid_crossing
#print axioms miranda
#print axioms square

end Stitch.Brouwer
end
