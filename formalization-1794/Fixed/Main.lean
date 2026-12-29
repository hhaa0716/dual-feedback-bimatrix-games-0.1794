import Fixed.Depth
import Bit.Main

/-! The certified approximate matrix gate is used only on game matrices
and the two layers of shared vertex tests. Cell feasibility uses finite
basis enumeration. The bound is common to both orientations. -/
noncomputable section
namespace Stitch.Fixed
open Charts
open Bit (Procedure Solver Contract Uniform envelope machine dims atom_A atom_B input_width
  pair_cost envelope_eval)

variable {L V W C : Type} [Fintype L] [Fintype V] [Fintype W] [Fintype C]
  [Nonempty C] {vertex : L → Prediction.Label} {Δ : ℝ}

def proc (G : Atlas L V W C vertex Δ) (T : ℕ) (S : Solver) : Procedure where
  run A B := run G T S A B

def Reduction (G : Atlas L V W C vertex Δ) (T : ℕ) (S : Solver) (K : Contract S) : Prop :=
  Uniform S K (proc G T S)

theorem polynomial (G : Atlas L V W C vertex Δ) (T : ℕ) (hg : Rational.QAtlas G)
    (cert : Endgame.StaticHyp Endgame.windows) (mesh : Application.Mesh Δ)
    (ht : Selection.horizon (Endgame.depth Endgame.base Endgame.windows) (Fintype.card L) ≤ T)
    (S : Solver) [Reliable S] (K : Contract S) : Reduction G T S K := by
  obtain ⟨R,d,pd⟩ := probe_depth G T hg
  let N := R + fixedCount V W T
  refine ⟨N, envelope K.time (d+80) N, ?_⟩
  intro I J _ _ _ _ l _
  let M := machine (I := I) (J := J) (L := l) S N
  have hd := dims (I := I) (J := J) (L := l)
  have hn : R + fixedCount V W T + 2 * (Fintype.card I + Fintype.card J) ≤ M.n := by
    change N + 2 * _ ≤ N + 5000 + 2*l
    omega
  obtain ⟨hx,hy⟩ := calc_run (M := M) pd hn (atom_A S N) (atom_B S N)
  have h := pair_cost (M := M) K (input_width S N) (by omega) hx hy
  dsimp only
  rw [envelope_eval]
  refine ⟨h,fun x ha hb => ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := h.stream x
  exact ⟨h₃,h₁,h₂,Complete.mixed (run_correct G T S _ _ cert mesh ht ha hb)⟩

open Grid

theorem polynomial_1794 (cert : Endgame.StaticHyp Endgame.windows)
    (S : Solver) [Reliable S] (K : Contract S) : Reduction (atlas count_pos) limit S K :=
  polynomial _ _ Rational.atlas_rat cert mesh le_rfl S K

#print axioms polynomial
#print axioms polynomial_1794
end Stitch.Fixed
end
