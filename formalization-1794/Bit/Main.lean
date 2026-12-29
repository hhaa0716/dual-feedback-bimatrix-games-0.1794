import Bit.Depth
import Bit.Input
import Bit.Stream
import Stitch.Complete

/-! A polynomial reduction to one exact, threshold matrix-game solver.
For every input shape and length cap, the same charged formulas work on
the entire family, with no promise on the entries needed for their cost. -/
noncomputable section
namespace Stitch.Bit
open Charts

def envelope (p : Polynomial ℕ) (d n : ℕ) : Polynomial ℕ :=
  (pairP p d).comp (Polynomial.C (n + 5000) + 2 * Polynomial.X)

theorem envelope_eval (p : Polynomial ℕ) (d n l : ℕ) :
    (envelope p d n).eval l = (pairP p d).eval (n+5000+2*l) := by
  simp [envelope, Polynomial.eval_comp]

variable {L V W C : Type} [Fintype L] [Fintype V] [Fintype W] [Fintype C]
  [Nonempty C] {vertex : L → Prediction.Label} {Δ : ℝ}

def OutputSpec {I J : Type} [Fintype I] [Fintype J] (A B : I → J → ℝ)
    (p : Game.Dist I) (y : Game.Dist J) (b : ℕ) : Prop :=
  (stream p y).length ≤ 2*b ∧
  (∀ i, (getLeft (I := I) (J := J) (stream p y) i : ℝ) = p.w i) ∧
  (∀ j, (getRight (I := I) (J := J) (stream p y) j : ℝ) = y.w j) ∧
  (∀ u, Game.pay A u y - Game.pay A p y ≤ (897 : ℝ) / 5000) ∧
  (∀ v, Game.pay B p v - Game.pay B p y ≤ (897 : ℝ) / 5000)

/-- The same rule on games of all finite, nonempty shapes. -/
structure Procedure where
  run : ∀ {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J],
    (I → J → ℝ) → (I → J → ℝ) → Game.Dist I × Game.Dist J

/-- The polynomial and the padding constant are common to all dimensions,
lengths, entries and finite action sets. -/
def Uniform (S : Solver) (K : Contract S) (alg : Procedure) : Prop :=
  ∃ (N : ℕ) (p : Polynomial ℕ),
  ∀ {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (l : ℕ) [Nonempty (Family I J l)],
    let out := fun x : Family I J l => alg.run (matrixA x) (matrixB x)
    ChargedPair (machine S N) K (fun x => (out x).1) (fun x => (out x).2) (p.eval l) ∧
    ∀ x : Family I J l, Game.Box (matrixA x) → Game.Box (matrixB x) →
      OutputSpec (matrixA x) (matrixB x) (out x).1 (out x).2 (p.eval l)

def exactProc (G : Atlas L V W C vertex Δ) (T : ℕ) (S : Solver) [Exact S] : Procedure where
  run A B := run G T S A B

def Reduction (G : Atlas L V W C vertex Δ) (T : ℕ) (S : Solver) [Exact S] (K : Contract S) : Prop :=
  Uniform S K (exactProc G T S)

theorem polynomial (G : Atlas L V W C vertex Δ) (T : ℕ) (hg : Rational.QAtlas G)
    (cert : Endgame.StaticHyp Endgame.windows) (mesh : Application.Mesh Δ)
    (ht : Selection.horizon (Endgame.depth Endgame.base Endgame.windows) (Fintype.card L) ≤ T)
    (S : Solver) [Exact S] (K : Contract S) : Reduction G T S K := by
  obtain ⟨R,d,pd⟩ := probe_depth G T hg
  let N := R + fixedCount V W T
  refine ⟨N, envelope K.time (d+80) N, ?_⟩
  intro I J _ _ _ _ l _
  let M := machine (I := I) (J := J) (L := l) S N
  let : Exact M.S := inferInstanceAs (Exact S)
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

instance cells_nonempty : Nonempty FineCell :=
  let h := Nat.mul_pos (Nat.mul_pos count_pos factor_pos) factor_pos
  ⟨⟨⟨0,h⟩,⟨0,h⟩,false⟩⟩

theorem polynomial_1794 (cert : Endgame.StaticHyp Endgame.windows)
    (S : Solver) [Exact S] (K : Contract S) : Reduction (atlas count_pos) limit S K :=
  polynomial _ _ Rational.atlas_rat cert mesh le_rfl S K

#print axioms polynomial
#print axioms polynomial_1794
end Stitch.Bit
end
