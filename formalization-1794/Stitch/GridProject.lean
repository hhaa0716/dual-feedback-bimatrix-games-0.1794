import Stitch.GridCover
import Stitch.GridOverlap

/-!
# Projecting finer vertices to the coarse grid

The coordinate bounds allow any fine-grid vertex to be expressed as a
mixture on a coarse triangle. Agreement on overlaps makes the resulting
distribution independent of all choices of containing triangle.
-/

noncomputable section
namespace Stitch.Grid
open Interpolation Application

variable {n N : ℕ}

private theorem divided_mem (hN : 0 < N) (i : Fin (n*N+1)) :
    (i.val : ℝ) / N ∈ Set.Icc (0 : ℝ) n := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  exact ⟨div_nonneg (Nat.cast_nonneg _) hN'.le,
    (div_le_iff₀ hN').mpr (by exact_mod_cast Nat.le_of_lt_succ i.isLt)⟩

private theorem exists_project (hn : 0 < n) (hN : 0 < N) (z : Vertex (n*N)) :
    ∃ p : Prob (Vertex n), ∀ (c : Cell n) (l : Prob (Fin 3)),
      raw c l = (px z / (N : ℝ), py z / (N : ℝ)) → p = push l c.idx := by
  obtain ⟨d, m, hd⟩ := cover hn (px z / (N : ℝ)) (py z / (N : ℝ))
    (divided_mem hN z.1) (divided_mem hN z.2)
  exact ⟨push m d.idx, fun c l h => overlap d c m l (hd.trans h.symm)⟩

/-- One distribution on the coarse grid per fine-grid vertex. -/
def project (hn : 0 < n) (hN : 0 < N) (z : Vertex (n*N)) : Prob (Vertex n) :=
  (exists_project hn hN z).choose

/-- The projection formula holds in every containing triangle. -/
theorem project_eq (hn : 0 < n) (hN : 0 < N) (z : Vertex (n*N))
    (c : Cell n) (l : Prob (Fin 3))
    (h : raw c l = (px z / (N : ℝ), py z / (N : ℝ))) :
    project hn hN z = push l c.idx :=
  (exists_project hn hN z).choose_spec c l h

#print axioms project_eq
end Stitch.Grid
end

