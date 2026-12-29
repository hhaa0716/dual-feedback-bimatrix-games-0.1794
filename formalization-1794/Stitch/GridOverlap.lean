import Stitch.GridBase

/-!
# Compatibility on the common edges of the grid

A triangular-grid hat function uses distances from a grid vertex along
three axes, the two coordinates and their sum. Its value on a triangle is
exactly the barycentric weight pushed onto that vertex. This gives the same
weights on every overlap, including shared edges and single vertices.
-/

noncomputable section
namespace Stitch.Grid
open Interpolation Application

private def hat (x y : ℝ) : ℝ :=
  max 0 (1 - max (max |x| |y|) |x + y|)

private theorem hat_neg (x y : ℝ) : hat (-x) (-y) = hat x y := by
  simp only [hat, ← neg_add, abs_neg]

private theorem hat_grid (u v : ℤ) {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hr : 0 ≤ r) (hs : p + q + r = 1) :
    hat (q - u) (r - v) =
      p * (if u = 0 ∧ v = 0 then 1 else 0) +
      q * (if u = 1 ∧ v = 0 then 1 else 0) +
      r * (if u = 0 ∧ v = 1 then 1 else 0) := by
  by_cases h₀ : u = 0 ∧ v = 0
  · obtain ⟨rfl, rfl⟩ := h₀
    simp only [Int.cast_zero, sub_zero, hat, abs_of_nonneg hq, abs_of_nonneg hr,
      abs_of_nonneg (add_nonneg hq hr),
      max_eq_right (show max q r ≤ q + r from max_le (by linarith) (by linarith)),
      show 1 - (q + r) = p by linarith, max_eq_right hp]
    simp
  by_cases h₁ : u = 1 ∧ v = 0
  · obtain ⟨rfl, rfl⟩ := h₁
    simp only [Int.cast_zero, Int.cast_one, sub_zero, hat, abs_of_nonneg hr,
      abs_of_nonpos (show q - 1 ≤ 0 by linarith),
      abs_of_nonpos (show q - 1 + r ≤ 0 by linarith),
      max_eq_left (show r ≤ -(q - 1) by linarith),
      max_eq_left (show -(q - 1 + r) ≤ -(q - 1) by linarith),
      show 1 - -(q - 1) = q by ring, max_eq_right hq]
    simp
  by_cases h₂ : u = 0 ∧ v = 1
  · obtain ⟨rfl, rfl⟩ := h₂
    simp only [Int.cast_zero, Int.cast_one, sub_zero, hat, abs_of_nonneg hq,
      abs_of_nonpos (show r - 1 ≤ 0 by linarith),
      abs_of_nonpos (show q + (r - 1) ≤ 0 by linarith),
      max_eq_right (show q ≤ -(r - 1) by linarith),
      max_eq_left (show -(q + (r - 1)) ≤ -(r - 1) by linarith),
      show 1 - -(r - 1) = r by ring, max_eq_right hr]
    simp
  have hfar : 1 ≤ max (max |q - u| |r - v|) |q - u + (r - v)| := by
    by_contra! h
    rw [max_lt_iff, max_lt_iff, abs_lt, abs_lt, abs_lt] at h
    have hu : -1 < (u : ℝ) ∧ (u : ℝ) < 2 := by constructor <;> linarith
    have hv : -1 < (v : ℝ) ∧ (v : ℝ) < 2 := by constructor <;> linarith
    have huv : (u : ℝ) + v < 2 := by linarith
    norm_cast at hu hv huv
    omega
  simp [hat, h₀, h₁, h₂, max_eq_left (sub_nonpos.mpr hfar)]

variable {n : ℕ}

/-- The weight of an arbitrary grid vertex can be read off from the point. -/
private theorem push_hat (c : Cell n) (l : Prob (Fin 3)) (z : Vertex n) :
    (push l c.idx).w z = hat ((raw c l).1 - px z) ((raw c l).2 - py z) := by
  have hs : l.w 0 + l.w 1 + l.w 2 = 1 := by
    simpa only [Fin.sum_univ_three] using l.mass
  obtain ⟨x,y,b⟩ := c
  cases b
  · let u : ℤ := z.1.val - (x.val : ℤ)
    let v : ℤ := z.2.val - (y.val : ℤ)
    have hx : (raw ⟨x,y,false⟩ l).1 - px z = l.w 1 - u := by
      simp [raw, px, mean, Cell.idx, Fin.sum_univ_three, u]
      linarith only [congrArg (fun t => t * (x.val : ℝ)) hs]
    have hy : (raw ⟨x,y,false⟩ l).2 - py z = l.w 2 - v := by
      simp [raw, py, mean, Cell.idx, Fin.sum_univ_three, v]
      linarith only [congrArg (fun t => t * (y.val : ℝ)) hs]
    have h₀ : u = 0 ↔ z.1 = x.castSucc := by simp [Fin.ext_iff, u]; omega
    have h₁ : u = 1 ↔ z.1 = x.succ := by simp [Fin.ext_iff, u]; omega
    have k₀ : v = 0 ↔ z.2 = y.castSucc := by simp [Fin.ext_iff, v]; omega
    have k₁ : v = 1 ↔ z.2 = y.succ := by simp [Fin.ext_iff, v]; omega
    rw [hx, hy, hat_grid u v (l.nonneg 0) (l.nonneg 1) (l.nonneg 2) hs]
    simp [push, mix, prob, Game.point, mean, Cell.idx, Fin.sum_univ_three,
      Prod.ext_iff, h₀, h₁, k₀, k₁]
    congr 5
  · let u : ℤ := (x.val : ℤ) + 1 - z.1.val
    let v : ℤ := (y.val : ℤ) + 1 - z.2.val
    have hx : (raw ⟨x,y,true⟩ l).1 - px z = -(l.w 1 - u) := by
      simp [raw, px, mean, Cell.idx, Fin.sum_univ_three, u]
      linarith only [hs, congrArg (fun t => t * (x.val : ℝ)) hs]
    have hy : (raw ⟨x,y,true⟩ l).2 - py z = -(l.w 2 - v) := by
      simp [raw, py, mean, Cell.idx, Fin.sum_univ_three, v]
      linarith only [hs, congrArg (fun t => t * (y.val : ℝ)) hs]
    have h₀ : u = 0 ↔ z.1 = x.succ := by simp [Fin.ext_iff, u]; omega
    have h₁ : u = 1 ↔ z.1 = x.castSucc := by simp [Fin.ext_iff, u]; omega
    have k₀ : v = 0 ↔ z.2 = y.succ := by simp [Fin.ext_iff, v]; omega
    have k₁ : v = 1 ↔ z.2 = y.castSucc := by simp [Fin.ext_iff, v]; omega
    rw [hx, hy, hat_neg, hat_grid u v (l.nonneg 0) (l.nonneg 1) (l.nonneg 2) hs]
    simp [push, mix, prob, Game.point, mean, Cell.idx, Fin.sum_univ_three,
      Prod.ext_iff, h₀, h₁, k₀, k₁]
    congr 5

/-- Affine coordinates on any two grid triangles agree after pushing to
the common vertex set, including points on a shared boundary. -/
theorem overlap (c d : Cell n) (l m : Prob (Fin 3)) (h : raw c l = raw d m) :
    push l c.idx = push m d.idx := by
  have ext {p q : Prob (Vertex n)} (hw : p.w = q.w) : p = q := by
    cases p; cases q; congr
  apply ext
  funext z
  rw [push_hat, push_hat, h]

#print axioms overlap

end Stitch.Grid
end

