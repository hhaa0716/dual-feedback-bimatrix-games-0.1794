import Fixed.Algorithm

/-! Both orientations can use different reliable solvers. In particular,
a solver only needs uniform recipes at its own input shape. -/

noncomputable section
namespace Stitch.Uniform
open Fixed Interpolation Application Charts

variable {I J L V W C : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype V]
    [Fintype W] [Fintype C] [Nonempty I] [Nonempty J] [Nonempty C]
    {vertex : L → Prediction.Label} {Δ : ℝ}

def testPair (A B : I → J → ℝ) (p : Game.Dist I × Game.Dist J) : ℝ :=
  if Game.reg A p.1 p.2 ≤ Game.r then
    Game.reg (Game.flipM B) p.2 p.1 - Game.r
  else 1

theorem testPair_iff (A B : I → J → ℝ) (p : Game.Dist I × Game.Dist J) :
    testPair A B p ≤ 0 ↔ Game.Nash A B p.1 p.2 := by
  unfold testPair Game.Nash
  split
  next h => simp [h]
  next h => simp [h]

variable (G : Atlas L V W C vertex Δ) (T : ℕ) (S R : Bit.Solver) (A B : I → J → ℝ)

def both : Index I J V W T → Game.Dist I × Game.Dist J
  | .inl _ => ((R.solve (Game.flipM B)).col, (S.solve A).col)
  | .inr (.inl i) => attempt G T S A B i
  | .inr (.inr i) => (attempt G T R (Game.flipM B) (Game.flipM A) i).swap

theorem both_ok [Reliable S] [Reliable R]
    (cert : Endgame.StaticHyp Endgame.windows) (mesh : Mesh Δ)
    (ht : Selection.horizon (Endgame.depth Endgame.base Endgame.windows) (Fintype.card L) ≤ T)
    (hA : Game.Box A) (hB : Game.Box B) :
    ∃ i, Game.Nash A B (both G T S R A B i).1 (both G T S R A B i).2 := by
  let A' := Game.flipM B
  let B' := Game.flipM A
  have flip (i : Trial J V W T) (h : passes G T R A' B' i) :
      Game.Nash A B (both G T S R A B (.inr (.inr i))).1
        (both G T S R A B (.inr (.inr i))).2 := by
    have h' := attempt_ok G T R A' B' (Game.box_flip hB) (Game.box_flip hA) i h
    exact ⟨h'.2,h'.1⟩
  by_cases hl : ∃ i, passes G T S A B i
  · obtain ⟨i,hi⟩ := hl
    exact ⟨.inr (.inl i),attempt_ok G T S A B hA hB i hi⟩
  by_cases hr : ∃ i, passes G T R A' B' i
  · obtain ⟨i,hi⟩ := hr
    exact ⟨.inr (.inr i),flip i hi⟩
  have hi := failure G T S A B hA hB hl
  have hj := failure G T R A' B' (Game.box_flip hB) (Game.box_flip hA) hr
  rcases Reliable.spec (S := S) A (box hA) with ⟨_,ha⟩ | ⟨_,ha⟩
  · rcases Reliable.spec (S := R) A' (box (Game.box_flip hB)) with ⟨_,hb⟩ | ⟨_,hb⟩
    · let p := (R.solve A').col
      let y := (S.solve A).col
      exact ⟨.inl (), (sub_le_self _ (Game.pay_box hA p y).1).trans (ha (Game.br A y)),
        (sub_le_self _ (Game.pay_box (Game.box_flip hB) y p).1).trans (hb (Game.br A' p))⟩
    exact (hit G T R A' B' cert mesh ht (Game.box_flip hB) (Game.box_flip hA)
      hb hj hi hr).elim
  exact (hit G T S A B cert mesh ht hA hB ha hi hj hl).elim

end Stitch.Uniform
end
