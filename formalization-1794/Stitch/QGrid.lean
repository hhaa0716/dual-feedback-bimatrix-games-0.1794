import Stitch.QBase
import Stitch.GridAtlas

/-! Rational barycentric coordinates and labels of both grid refinements.
All choices of a containing triangle give rational weights, including
projections of fine vertices lying on coarse edges. -/
noncomputable section
namespace Stitch.Rational
open Interpolation Grid Application Charts

variable {L V W C : Type} [Fintype L] [Fintype V] [Fintype W]
  {vertex : L → Prediction.Label} {Δ : ℝ}

structure QAtlas (G : Atlas L V W C vertex Δ) : Prop where
  label (i : L) (k : Fin 2) : Q (vertex i k)
  base (v : V) : QProb (G.toBase v)
  first (w : W) : QProb (G.toFirst w)
  cv (c : C) (i : Fin 3) : QProb ((G.piece c).cv i)
  cw (c : C) (i : Fin 3) : QProb ((G.piece c).cw i)

variable {n N : ℕ}

theorem raw_rat (c : Cell n) (l : Prob (Fin 3)) {x y : ℝ}
    (he : raw c l = (x,y)) (hx : Q x) (hy : Q y) : QProb l := by
  have hs : l.w 0 + l.w 1 + l.w 2 = 1 := by
    simpa only [Fin.sum_univ_three] using l.mass
  suffices h : Q (l.w 1) ∧ Q (l.w 2) by
    intro i
    fin_cases i
    · change Q (l.w 0)
      rw [show l.w 0 = 1 - (l.w 1 + l.w 2) by linarith only [hs]]
      exact q_one.sub (h.1.add h.2)
    · exact h.1
    · exact h.2
  obtain ⟨i,j,b⟩ := c
  have h₁ := congrArg (fun t => t * (i.val : ℝ)) hs
  have h₂ := congrArg (fun t => t * (j.val : ℝ)) hs
  cases b <;> simp [raw, Cell.idx, px, py, mean, Fin.sum_univ_three] at he
  · rw [show l.w 1 = x - i.val by linarith only [he.1, h₁],
        show l.w 2 = y - j.val by linarith only [he.2, h₂]]
    exact ⟨hx.sub (q_nat _), hy.sub (q_nat _)⟩
  · rw [show l.w 1 = (i.val : ℝ) + 1 - x by linarith only [hs, he.1, h₁],
        show l.w 2 = (j.val : ℝ) + 1 - y by linarith only [hs, he.2, h₂]]
    exact ⟨((q_nat _).add q_one).sub hx, ((q_nat _).add q_one).sub hy⟩

theorem coord_rat (hN : 0 < N) (c : Cell (n*N)) (k : Fin 3) :
    QProb (coord hN c k) :=
  raw_rat _ _ (coord_eq hN c k) ((q_nat _).div (q_nat _)) ((q_nat _).div (q_nat _))

private theorem scaled_mem (hN : 0 < N) (i : Fin (n*N+1)) :
    (i.val : ℝ) / N ∈ Set.Icc (0 : ℝ) n := by
  have h : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  exact ⟨div_nonneg (Nat.cast_nonneg _) h.le,
    (div_le_iff₀ h).mpr (by exact_mod_cast Nat.le_of_lt_succ i.isLt)⟩

theorem project_rat (hn : 0 < n) (hN : 0 < N) (z : Vertex (n*N)) :
    QProb (project hn hN z) := by
  obtain ⟨c,l,h⟩ := cover hn (px z / N) (py z / N) (scaled_mem hN z.1) (scaled_mem hN z.2)
  rw [project_eq hn hN z c l h]
  have hl := raw_rat c l h ((q_nat _).div (q_nat _)) ((q_nat _).div (q_nat _))
  exact q_mix l (fun k => prob (Game.point (c.idx k))) hl (fun k => q_point (c.idx k))

theorem label_rat (v : Vertex n) (i : Fin 2) : Q (Grid.label n v i) := by
  have ha : Q Game.q := q_r.div q_R
  have hb : Q Game.L := q_R.div q_r
  have hw : Q (width n) := (hb.sub ha).div (q_nat n)
  fin_cases i
  · exact ha.add (hw.mul (q_nat v.1.val))
  · exact ha.add (hw.mul (q_nat v.2.val))

theorem atlas_rat_of_pos (hn : 0 < n) : QAtlas (Grid.atlas hn) where
  label := label_rat
  base := project_rat hn factor_pos
  first := project_rat (Nat.mul_pos hn factor_pos) factor_pos
  cv c i := coord_rat factor_pos (parent factor_pos c) i
  cw c i := coord_rat factor_pos c i

theorem atlas_rat : QAtlas (Grid.atlas Grid.count_pos) := atlas_rat_of_pos Grid.count_pos

#print axioms raw_rat
#print axioms project_rat
#print axioms atlas_rat
end Stitch.Rational
end
