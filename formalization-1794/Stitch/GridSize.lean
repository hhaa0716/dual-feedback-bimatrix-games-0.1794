import Stitch.Application

/-! # Explicit grid resolution and the mesh budget -/
noncomputable section
namespace Stitch.Grid

def width (n : ℕ) : ℝ := (Game.L - Game.q) / n

def count : ℕ :=
  ⌈(Game.L - Game.q) * ((Endgame.depth Endgame.base Endgame.windows : ℝ) + 1) * 10^18⌉₊

private theorem span_pos : 0 < Game.L - Game.q := by
  norm_num [Game.L, Game.q, Game.R, Game.r]

theorem width_pos {n : ℕ} (hn : 0 < n) : 0 < width n :=
  div_pos span_pos (Nat.cast_pos.mpr hn)

theorem width_mul {n : ℕ} (hn : 0 < n) :
    width n * (n : ℝ) = Game.L - Game.q :=
  div_mul_cancel₀ _ (Nat.cast_pos.mpr hn).ne'

/-- Keep the depth symbolic when taking the ceiling and proving the
mesh bound, so the concrete power of the window base is never evaluated. -/
private theorem budget {D : ℝ} (hD : 0 ≤ D) :
    let n := ⌈(Game.L - Game.q) * (D + 1) * 10^18⌉₊
    0 < n ∧ (0 ≤ width n ∧ width n * (D + 1) ≤ 1/10^18) := by
  let s := (Game.L - Game.q) * (D + 1) * 10^18
  have hs : 0 < s := mul_pos (mul_pos span_pos (add_pos_of_nonneg_of_pos hD zero_lt_one))
    (by norm_num)
  have he : Game.L - Game.q = 8206/1794 - 1794/8206 := by
    norm_num [Game.L, Game.q, Game.R, Game.r]
  have hc : (8206/1794 - 1794/8206) * (D + 1) * 10^18 ≤ (⌈s⌉₊ : ℝ) := by
    rw [← he]
    exact Nat.le_ceil s
  have hm := Freeze.mesh_bound hD hc
  rw [← he] at hm
  exact ⟨Nat.ceil_pos.mpr hs, hm⟩

theorem count_pos : 0 < count :=
  (budget (Nat.cast_nonneg (Endgame.depth Endgame.base Endgame.windows))).1

theorem mesh : Application.Mesh (width count) :=
  (budget (Nat.cast_nonneg (Endgame.depth Endgame.base Endgame.windows))).2

#print axioms width_pos
#print axioms width_mul
#print axioms count_pos
#print axioms mesh

end Stitch.Grid
end
