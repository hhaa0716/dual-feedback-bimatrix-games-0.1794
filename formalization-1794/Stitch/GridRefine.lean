import Stitch.GridBase
import Mathlib.Tactic.FinCases

/-!
# Uniform triangular refinement

The remainders of the lower-left square coordinates locate the parent
cell. The sum of these remainders, plus one for an upper child, determines
the side of the parent diagonal. The proof works for every positive
integer subdivision factor, including cells touching the diagonal.
-/
noncomputable section
namespace Stitch.Grid
open Interpolation

variable {n N : ℕ}

private def counts (N x y : ℕ) : Fin 3 → ℕ := ![N - (x+y), x, y]

private def bary (hN : 0 < N) {x y : ℕ} (h : x+y ≤ N) : Prob (Fin 3) where
  w i := (counts N x y i : ℝ) / N
  nonneg i := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  mass := by
    rw [Fin.sum_univ_three, ← add_div, ← add_div]
    change (((N - (x+y) : ℕ) : ℝ) + x + y) / N = 1
    rw [Nat.cast_sub h, Nat.cast_add, div_eq_iff (Nat.cast_pos.mpr hN).ne']
    ring

private theorem adjacent {x y : Fin 3 → ℕ} (hN : 0 < N)
    (h : ∀ k, x k + y k ≤ N) (a b s : ℕ)
    (hb : ∀ k, a ≤ x k ∧ x k ≤ a+1 ∧ b ≤ y k ∧ y k ≤ b+1 ∧
      s ≤ x k + y k ∧ x k + y k ≤ s+1) :
    GridCell (1 / (N : ℝ)) (fun k => bary hN (h k)) := by
  let low : Fin 3 → ℕ := ![N - (s+1), a, b]
  refine ⟨low, fun k i => ?_⟩
  have hi : counts N (x k) (y k) i = low i ∨
      counts N (x k) (y k) i = low i + 1 := by
    have h₁ := hb k
    fin_cases i <;> simp [counts, low] <;> omega
  change (counts N (x k) (y k) i : ℝ) / N = (low i : ℝ) * (1 / N) ∨
    (counts N (x k) (y k) i : ℝ) / N = ((low i : ℝ)+1) * (1 / N)
  rcases hi with he | he
  · left; rw [he]; ring
  · right; rw [he, Nat.cast_add, Nat.cast_one]; ring

private theorem lower_raw (a b : Fin n) (l : Prob (Fin 3)) :
    raw ⟨a,b,false⟩ l = ((a.val : ℝ) + l.w 1, (b.val : ℝ) + l.w 2) := by
  have h := l.mass
  rw [Fin.sum_univ_three] at h
  simp [raw, mean, Fin.sum_univ_three, Cell.idx, px, py]
  constructor
  · linarith only [congrArg (fun t => t * (a.val : ℝ)) h]
  · linarith only [congrArg (fun t => t * (b.val : ℝ)) h]

private theorem upper_raw (a b : Fin n) (l : Prob (Fin 3)) :
    raw ⟨a,b,true⟩ l = ((a.val : ℝ) + 1 - l.w 1, (b.val : ℝ) + 1 - l.w 2) := by
  have h := l.mass
  rw [Fin.sum_univ_three] at h
  simp [raw, mean, Fin.sum_univ_three, Cell.idx, px, py]
  constructor
  · linarith only [h, congrArg (fun t => t * (a.val : ℝ)) h]
  · linarith only [h, congrArg (fun t => t * (b.val : ℝ)) h]

private theorem offsets (d : Cell n) (k : Fin 3) :
    let x := (d.idx k).1.val - d.x.val
    let y := (d.idx k).2.val - d.y.val
    let s := if d.up then 1 else 0
    d.x.val + x = (d.idx k).1.val ∧ d.y.val + y = (d.idx k).2.val ∧
    x ≤ 1 ∧ y ≤ 1 ∧ s ≤ x+y ∧ x+y ≤ s+1 := by
  cases hu : d.up <;> fin_cases k <;> simp [Cell.idx, hu]

private theorem lower_scale (hN : 0 < N) {a x u : ℕ} (h : a*N+x = u) :
    (a : ℝ) + (x : ℝ)/N = (u : ℝ)/N := by
  rw [← h, Nat.cast_add, Nat.cast_mul, add_div,
    mul_div_cancel_right₀ _ (Nat.cast_pos.mpr hN).ne']

private theorem upper_scale (hN : 0 < N) {a x u : ℕ} (h : a*N+x = u) (hx : x ≤ N) :
    (a : ℝ) + 1 - ((N-x : ℕ) : ℝ)/N = (u : ℝ)/N := by
  rw [← lower_scale hN h, Nat.cast_sub hx, sub_div, div_self (Nat.cast_pos.mpr hN).ne']
  ring

/-- Every unit child triangle has a parent and three admissible vertex
weights. Scaling the child's lattice coordinates by 1/N is exactly
affine evaluation in this parent, even on the outer boundary. -/
theorem refinement {n N : ℕ} (hN : 0 < N) (d : Cell (n*N)) :
    ∃ c : Cell n, ∃ cv : Fin 3 → Prob (Fin 3),
      GridCell (1 / (N:ℝ)) cv ∧
      ∀ k, raw c (cv k) = (px (d.idx k) / (N:ℝ), py (d.idx k) / (N:ℝ)) := by
  let a : Fin n := ⟨d.x.val / N, (Nat.div_lt_iff_lt_mul hN).mpr d.x.isLt⟩
  let b : Fin n := ⟨d.y.val / N, (Nat.div_lt_iff_lt_mul hN).mpr d.y.isLt⟩
  let u := d.x.val % N
  let v := d.y.val % N
  let x (k : Fin 3) := u + ((d.idx k).1.val - d.x.val)
  let y (k : Fin 3) := v + ((d.idx k).2.val - d.y.val)
  let s := u + v + (if d.up then 1 else 0)
  have hx (k : Fin 3) : a.val*N + x k = (d.idx k).1.val := by
    dsimp only [a, x, u]
    rw [Nat.mul_comm, ← Nat.add_assoc, Nat.div_add_mod]
    exact (offsets d k).1
  have hy (k : Fin 3) : b.val*N + y k = (d.idx k).2.val := by
    dsimp only [b, y, v]
    rw [Nat.mul_comm, ← Nat.add_assoc, Nat.div_add_mod]
    exact (offsets d k).2.1
  have band (k : Fin 3) :
      u ≤ x k ∧ x k ≤ u+1 ∧ v ≤ y k ∧ y k ≤ v+1 ∧
      s ≤ x k + y k ∧ x k + y k ≤ s+1 := by
    have ho := (offsets d k).2.2
    dsimp only [s,x,y]
    omega
  rcases lt_or_ge s N with hs | hs
  · have h (k : Fin 3) : x k + y k ≤ N := (band k).2.2.2.2.2.trans hs
    refine ⟨⟨a,b,false⟩, fun k => bary hN (h k), adjacent hN h u v s band, fun k => ?_⟩
    rw [lower_raw]
    exact Prod.ext (lower_scale hN (hx k)) (lower_scale hN (hy k))
  · have hu : u < N := Nat.mod_lt _ hN
    have hv : v < N := Nat.mod_lt _ hN
    have hu' (k : Fin 3) : x k ≤ N := (band k).2.1.trans hu
    have hv' (k : Fin 3) : y k ≤ N := (band k).2.2.2.1.trans hv
    have h (k : Fin 3) : (N - x k) + (N - y k) ≤ N := by
      have hk := band k
      omega
    refine ⟨⟨a,b,true⟩, fun k => bary hN (h k), ?_, fun k => ?_⟩
    · refine adjacent (x := fun k => N - x k) (y := fun k => N - y k)
        hN h (N-(u+1)) (N-(v+1)) (2*N-(s+1)) ?_
      intro k
      have hk := band k
      omega
    · rw [upper_raw]
      exact Prod.ext (upper_scale hN (hx k) (hu' k)) (upper_scale hN (hy k) (hv' k))

#print axioms refinement
end Stitch.Grid
end

