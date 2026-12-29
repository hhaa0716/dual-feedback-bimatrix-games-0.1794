import Stitch.GridPhysical
import Stitch.GridRefine
import Stitch.GridProject

/-!
# Explicit construction of the atlas and the bimatrix theorem

At each of the three resolutions, the raw lattice square is mapped
to the same physical square. Each refined vertex has a single global
barycentric vector, independent of its chosen parent.
-/
noncomputable section
namespace Stitch.Grid
open Interpolation Application Charts Prediction

variable {n N : ℕ}

def parent (hN : 0 < N) (d : Cell (n*N)) := (refinement hN d).choose
def coord (hN : 0 < N) (d : Cell (n*N)) := (refinement hN d).choose_spec.choose

theorem coord_grid (hN : 0 < N) (d : Cell (n*N)) :
    GridCell (1 / (N : ℝ)) (coord hN d) :=
  (refinement hN d).choose_spec.choose_spec.1

theorem coord_eq (hN : 0 < N) (d : Cell (n*N)) (k : Fin 3) :
    raw (parent hN d) (coord hN d k) = (px (d.idx k)/N, py (d.idx k)/N) :=
  (refinement hN d).choose_spec.choose_spec.2 k

def nested (hN : 0 < N) (e : Cell (n*N*N)) :
    Piece (Vertex n) (Vertex (n*N)) (Vertex (n*N*N)) where
  label := (parent hN (parent hN e)).idx
  first := (parent hN e).idx
  second := e.idx
  cv := coord hN (parent hN e)
  cw := coord hN e

private theorem mean_linear (l : Prob (Fin 3)) (a b : ℝ) (f : Fin 3 → ℝ) :
    mean l (fun k => a + b * f k) = a + b * mean l f := by
  change Game.avg (asDist l) (fun k => a + b * f k) = _
  rw [Game.avg_add, Game.avg_const, Game.avg_scale]
  rfl

theorem coord_x (hN : 0 < N) (d : Cell (n*N)) (k : Fin 3) :
    mean (coord hN d k) (fun i => label n ((parent hN d).idx i) 0) =
      label (n*N) (d.idx k) 0 := by
  have he : mean (coord hN d k) (fun i => px ((parent hN d).idx i)) =
      px (d.idx k)/N := congrArg Prod.fst (coord_eq hN d k)
  change mean (coord hN d k) (fun i => Game.q + width n * px ((parent hN d).idx i)) =
    Game.q + width (n*N) * px (d.idx k)
  rw [mean_linear, he, width, width, Nat.cast_mul]
  ring

theorem coord_y (hN : 0 < N) (d : Cell (n*N)) (k : Fin 3) :
    mean (coord hN d k) (fun i => label n ((parent hN d).idx i) 1) =
      label (n*N) (d.idx k) 1 := by
  have he : mean (coord hN d k) (fun i => py ((parent hN d).idx i)) =
      py (d.idx k)/N := congrArg Prod.snd (coord_eq hN d k)
  change mean (coord hN d k) (fun i => Game.q + width n * py ((parent hN d).idx i)) =
    Game.q + width (n*N) * py (d.idx k)
  rw [mean_linear, he, width, width, Nat.cast_mul]
  ring

/-- Interpolating down two levels gives precisely the physical
coordinates of the finest lattice. -/
theorem nested_eq (hN : 0 < N) (e : Cell (n*N*N)) (l : Prob (Fin 3)) :
    aff ((nested hN e).corners (label n)) l.w = physical (n*N*N) (raw e l) := by
  have he (k : Fin 3) : (nested hN e).corners (label n) k =
      (label (n*N*N) (e.idx k) 0, label (n*N*N) (e.idx k) 1) := by
    simp only [Piece.corners, nested, coord_x, coord_y]
  rw [funext he]
  exact Prod.ext (mean_linear l Game.q (width (n*N*N)) (fun k => px (e.idx k)))
    (mean_linear l Game.q (width (n*N*N)) (fun k => py (e.idx k)))

def factor : ℕ := 10^18
theorem factor_pos : 0 < factor := by norm_num [factor]

theorem at_factor (d : Cell (n*factor)) :
    GridCell (1 / 10^18) (coord factor_pos d) := by
  have he : (factor : ℝ) = 10^18 := by norm_num [factor]
  rw [← he]
  exact coord_grid factor_pos d

/-- All requirements of the finite mesh used to glue the two
interpolated slopes, for the two successive refinements by 10^18. -/
def atlas (hn : 0 < n) :
    Atlas (Vertex n) (Vertex (n*factor)) (Vertex (n*factor*factor))
      (Cell (n*factor*factor)) (label n) (width n) where
  toBase := project hn factor_pos
  toFirst := project (Nat.mul_pos hn factor_pos) factor_pos
  piece := nested factor_pos
  first e k := project_eq hn factor_pos _ _ _ (coord_eq factor_pos (parent factor_pos e) k)
  second e k := project_eq (Nat.mul_pos hn factor_pos) factor_pos _ _ _ (coord_eq factor_pos e k)
  diameter e := diameter hn (parent factor_pos (parent factor_pos e))
  grid₁ e := at_factor (parent factor_pos e)
  grid₂ e := at_factor e
  cover x hx := by
    obtain ⟨e,l,he⟩ := physical_cover (Nat.mul_pos (Nat.mul_pos hn factor_pos) factor_pos) x hx
    exact ⟨e,l,(nested_eq factor_pos e l).trans he⟩
  overlap c d l m h := by
    rw [nested_eq, nested_eq] at h
    exact overlap c d l m
      (injective_physical (Nat.mul_pos (Nat.mul_pos hn factor_pos) factor_pos) h)

theorem fixed_point : Application.FixedPoint (label count) (width count) :=
  (atlas count_pos).fixedPoint

/-- The mesh and both applications of finite minimax are internal.
The only remaining certificate hypothesis is the static inequality. -/
theorem game_1794 (cert : Endgame.StaticHyp Endgame.windows)
    {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    {A B : I → J → ℝ} (hA : Game.Box A) (hB : Game.Box B) :
    ∃ p y, Game.Nash A B p y :=
  Application.game_1794 cert mesh fixed_point hA hB

#print axioms nested_eq
#print axioms atlas
#print axioms fixed_point
#print axioms game_1794

end Stitch.Grid
end

