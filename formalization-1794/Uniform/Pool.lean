import Uniform.Group
import Uniform.Pairs
import Uniform.Query
import Uniform.Flow
import Bit.Main

/-!
Uniform generation of a successful pair. Both coordinates are computed
from the same test results. Only the two pure-action searches need
variable bounds. All grid and time indices belong to one fixed type.
-/

noncomputable section
namespace Stitch.Uniform
open Interpolation Application Charts

variable {X : Type} {E : Ctx X} {m n : X → ℕ} [∀ x, NeZero (m x)] [∀ x, NeZero (n x)]
    {A B : ∀ x, Fin (m x) → Fin (n x) → ℝ}

section
variable {L V W C : Type} [Fintype L] [Fintype V] [Fintype W] [Fintype C] [Nonempty C]
    {vertex : L → Prediction.Label} {Δ : ℝ} (G : Atlas L V W C vertex Δ) (T : ℕ)

private theorem attemptRep (hm : Num E m) (hn : Num E n) (ha : Mat E m n A) (hb : Mat E m n B)
    (i : ∀ x, Fixed.Trial (Fin (m x)) V W T)
    (hp : Arr E m (fun x => (Fixed.probe G T (solver (m x) (n x)) (A x) (B x) (i x)).w)) :
    Paired E m n (fun x => Fixed.attempt G T (solver (m x) (n x)) (A x) (B x) (i x)) := by
  let p := fun x => Fixed.probe G T (solver (m x) (n x)) (A x) (B x) (i x)
  exact repair (p := fun x => asDist (p x))
    (q := fun x => (Bit.query (solver (m x) (n x)) (A x) (B x) (p x)).col)
    hm hn ha hb hp (query (p := p) hm hn ha hb hp).2

private theorem groupsRep (hg : Rational.QAtlas G)
    (hm : Num E m) (hn : Num E n) (ha : Mat E m n A) (hb : Mat E m n B)
    (j : Groups V W T) :
    Paired E m n (fun x => groups (A x) (B x)
      (both G T (solver (m x) (n x)) (solver (n x) (m x)) (A x) (B x)) j) := by
  have hf : Mat E n m (fun x => Game.flipM (B x)) := by
    intro Y D g s j i hj hi
    exact hb s i j hi hj
  have he : Mat E n m (fun x => Game.flipM (A x)) := by
    intro Y D g s j i hj hi
    exact ha s i j hi hj
  rcases j with ⟨⟩ | ⟨⟩ | ⟨⟩ | i | i
  · have hr := security (F := fun x => Game.flipM (B x)) hn hm hf
    have hs := security (F := A) hm hn ha
    exact ⟨hr.2,hs.2⟩
  · refine firstPair (p := fun x i =>
      Fixed.attempt G T (solver (m x) (n x)) (A x) (B x) (.inl i)) hm hn ha hb hm ?_
    intro Y D g s i hi
    let : ∀ y, NeZero (m (g y)) := fun _ => inferInstance
    let : ∀ y, NeZero (n (g y)) := fun _ => inferInstance
    exact attemptRep G T (hm.along s) (hn.along s) (ha.along s) (hb.along s)
      (fun y => .inl (i y)) (point i hi)
  · refine firstPair (p := fun x j =>
      (Fixed.attempt G T (solver (n x) (m x)) (Game.flipM (B x)) (Game.flipM (A x))
        (.inl j)).swap) hm hn ha hb hn ?_
    intro Y D g s j hj
    let : ∀ y, NeZero (m (g y)) := fun _ => inferInstance
    let : ∀ y, NeZero (n (g y)) := fun _ => inferInstance
    exact (attemptRep G T (hn.along s) (hm.along s) (hf.along s) (he.along s)
      (fun y => .inl (j y)) (point j hj)).swap
  · exact attemptRep G T hm hn ha hb (fun _ => .inr i) (probe G T hg hm hn ha hb i)
  · exact (attemptRep G T hn hm hf he (fun _ => .inr i) (probe G T hg hn hm hf he i)).swap

private theorem outputWith (hg : Rational.QAtlas G)
    (cert : Endgame.StaticHyp Endgame.windows) (mesh : Mesh Δ)
    (ht : Selection.horizon (Endgame.depth Endgame.base Endgame.windows) (Fintype.card L) ≤ T)
    (hm : Num E m) (hn : Num E n) (ha : Mat E m n A) (hb : Mat E m n B) :
    ∃ (p : ∀ x, Game.Dist (Fin (m x))) (q : ∀ x, Game.Dist (Fin (n x))),
      Arr E m (fun x => (p x).w) ∧ Arr E n (fun x => (q x).w) ∧
      ∀ x, Game.Box (A x) → Game.Box (B x) → Game.Nash (A x) (B x) (p x) (q x) := by
  let c := fun x => both G T (solver (m x) (n x)) (solver (n x) (m x)) (A x) (B x)
  let z := fun x => winner (A x) (B x) (c x)
  have hp : Paired E m n z :=
    pickPair (p := fun x => groups (A x) (B x) (c x)) hm hn ha hb
      (groupsRep G T hg hm hn ha hb)
  refine ⟨fun x => (z x).1, fun x => (z x).2, hp.1, hp.2, ?_⟩
  intro x hA hB
  exact winner_ok _ _ (c x) (both_ok G T (solver (m x) (n x)) (solver (n x) (m x))
    (A x) (B x) cert mesh ht hA hB)
end

/-- One pair of templates for all dimensions and all entries. Only
correctness requires the payoff bounds. -/
theorem output (cert : Endgame.StaticHyp Endgame.windows)
    (hm : Num E m) (hn : Num E n) (ha : Mat E m n A) (hb : Mat E m n B) :
    ∃ (p : ∀ x, Game.Dist (Fin (m x))) (q : ∀ x, Game.Dist (Fin (n x))),
      Arr E m (fun x => (p x).w) ∧ Arr E n (fun x => (q x).w) ∧
      ∀ x, Game.Box (A x) → Game.Box (B x) → Game.Nash (A x) (B x) (p x) (q x) :=
  outputWith (Grid.atlas Grid.count_pos) Grid.limit Rational.atlas_rat cert Grid.mesh le_rfl
    hm hn ha hb

#print axioms output
end Stitch.Uniform
end
