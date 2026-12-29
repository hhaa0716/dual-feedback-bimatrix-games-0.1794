import Fixed.Flow
import Bit.Choice

/-! A fixed schedule. It includes the two security queries, every pure
query and every first- and second-level grid vertex in both orientations.
The final comparison can return any successful candidate. -/
noncomputable section
namespace Stitch.Fixed
open Bit (Solver query repair choosePair repair_ok choose_ok)
open Interpolation Application Charts

variable {I J L V W C X : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype V]
    [Fintype W] [Fintype C] [Nonempty I] [Nonempty J] [Nonempty C]
    {vertex : L → Prediction.Label} {Δ : ℝ}

abbrev Index (I J V W : Type) (T : ℕ) :=
  Unit ⊕ Trial I V W T ⊕ Trial J V W T

variable (G : Atlas L V W C vertex Δ) (T : ℕ) (S : Solver) (A B : I → J → ℝ)

def attempt (i : Trial I V W T) :=
  let p := probe G T S A B i
  repair A B (asDist p) (query S A B p).col

def pool : Index I J V W T → Game.Dist I × Game.Dist J
  | .inl _ => ((S.solve (Game.flipM B)).col, (S.solve A).col)
  | .inr (.inl i) => attempt G T S A B i
  | .inr (.inr i) => (attempt G T S (Game.flipM B) (Game.flipM A) i).swap

def run := choosePair A B (pool G T S A B)

variable [Reliable S]

theorem attempt_ok (hA : Game.Box A) (hB : Game.Box B)
    (i : Trial I V W T) (h : passes G T S A B i) :
    Game.Nash A B (attempt G T S A B i).1 (attempt G T S A B i).2 :=
  repair_ok hA hB ((Game.fixed_iff _ _ _ _).mp (success S hA hB _ h))

theorem run_correct (cert : Endgame.StaticHyp Endgame.windows) (mesh : Mesh Δ)
    (ht : Selection.horizon (Endgame.depth Endgame.base Endgame.windows) (Fintype.card L) ≤ T)
    (hA : Game.Box A) (hB : Game.Box B) :
    Game.Nash A B (run G T S A B).1 (run G T S A B).2 := by
  apply choose_ok
  let A' := Game.flipM B
  let B' := Game.flipM A
  have flip (i : Trial J V W T) (h : passes G T S A' B' i) :
      Game.Nash A B (pool G T S A B (.inr (.inr i))).1
        (pool G T S A B (.inr (.inr i))).2 := by
    have h' := attempt_ok G T S A' B' (Game.box_flip hB) (Game.box_flip hA) i h
    exact ⟨h'.2,h'.1⟩
  by_cases hl : ∃ i, passes G T S A B i
  · obtain ⟨i,hi⟩ := hl
    exact ⟨.inr (.inl i),attempt_ok G T S A B hA hB i hi⟩
  by_cases hr : ∃ i, passes G T S A' B' i
  · obtain ⟨i,hi⟩ := hr
    exact ⟨.inr (.inr i),flip i hi⟩
  have hi := failure G T S A B hA hB hl
  have hj := failure G T S A' B' (Game.box_flip hB) (Game.box_flip hA) hr
  rcases Reliable.spec (S := S) A (box hA) with ⟨_,ha⟩ | ⟨_,ha⟩
  · rcases Reliable.spec (S := S) A' (box (Game.box_flip hB)) with ⟨_,hb⟩ | ⟨_,hb⟩
    · let p := (S.solve A').col
      let y := (S.solve A).col
      exact ⟨.inl (), (sub_le_self _ (Game.pay_box hA p y).1).trans (ha (Game.br A y)),
        (sub_le_self _ (Game.pay_box (Game.box_flip hB) y p).1).trans (hb (Game.br A' p))⟩
    exact (hit G T S A' B' cert mesh ht (Game.box_flip hB) (Game.box_flip hA)
      hb hj hi hr).elim
  exact (hit G T S A B cert mesh ht hA hB ha hi hj hl).elim

#print axioms run_correct
end Stitch.Fixed
end


