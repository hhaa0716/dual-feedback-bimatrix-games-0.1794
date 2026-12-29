import Bit.Repair
import Bit.Pick

/-! Selecting a single strategy pair by checking both unilateral regrets. -/
noncomputable section
namespace Stitch.Bit

variable {I J U X : Type} [Fintype I] [Fintype J] [Fintype U]
  [Nonempty I] [Nonempty J] [Nonempty U]

omit [Nonempty U] [Fintype U] in
private def testPair (A B : I → J → ℝ) (g : U → Game.Dist I × Game.Dist J)
    (i : U) : ℝ :=
  if Game.reg A (g i).1 (g i).2 ≤ Game.r then
    Game.reg (Game.flipM B) (g i).2 (g i).1 - Game.r
  else 1

omit [Nonempty U] [Fintype U] in
private theorem testPair_iff (A B : I → J → ℝ) (g : U → Game.Dist I × Game.Dist J)
    (i : U) : testPair A B g i ≤ 0 ↔ Game.Nash A B (g i).1 (g i).2 := by
  unfold testPair Game.Nash
  split
  next h => simp [h]
  next h => simp [h]

/-- The first acceptable candidate under the fixed enumeration. -/
def choosePair (A B : I → J → ℝ) (g : U → Game.Dist I × Game.Dist J) :
    Game.Dist I × Game.Dist J :=
  g (pick (testPair A B g))

theorem choose_ok (A B : I → J → ℝ) (g : U → Game.Dist I × Game.Dist J)
    (h : ∃ i, Game.Nash A B (g i).1 (g i).2) :
    Game.Nash A B (choosePair A B g).1 (choosePair A B g).2 := by
  obtain ⟨i,hi⟩ := h
  exact (testPair_iff A B g _).mp (pick_ok _ ⟨i,(testPair_iff A B g i).mpr hi⟩)

theorem calc_choose {M : Model X} {d : ℕ} {A B : X → I → J → ℝ}
    {g : X → U → Game.Dist I × Game.Dist J}
    (hi : Fintype.card I ≤ M.n) (hj : Fintype.card J ≤ M.n)
    (hu : Fintype.card U ≤ M.n) (a : Mat M d A) (b : Mat M d B)
    (hg : ∀ i, Vec M d (fun x => (g x i).1) ∧ Vec M d (fun x => (g x i).2)) :
    Vec M (d+30) (fun x => (choosePair (A x) (B x) (g x)).1) ∧
    Vec M (d+30) (fun x => (choosePair (A x) (B x) (g x)).2) := by
  have b' : Mat M d (fun x => Game.flipM (B x)) := fun j i => b i j
  let f := fun x => testPair (A x) (B x) (g x)
  have hf (i : U) : Calc M (d+20) (fun x => f x i) := by
    have r₁ := calc_reg hi hj a (hg i).1 (hg i).2
    have r₂ := calc_reg hj hi b' (hg i).2 (hg i).1
    exact (r₁.step.ite calc_r (r₂.sub calc_r) one).up (by omega)
  constructor
  · intro k
    exact calc_pick (f := f) (g := fun x i => (g x i).1.w k) hu hf
      (fun i => ((hg i).1 k).up (by omega))
  · intro k
    exact calc_pick (f := f) (g := fun x i => (g x i).2.w k) hu hf
      (fun i => ((hg i).2 k).up (by omega))

#print axioms choose_ok
#print axioms calc_choose

end Stitch.Bit
end
