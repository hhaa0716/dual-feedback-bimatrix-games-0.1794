import Uniform.Candidates
import Uniform.First

/-!
Compress each variable-size block of pure-action tests to a single
candidate. The outer choice is then over a fixed finite type, even
when the two dimensions vary independently.
-/
noncomputable section
namespace Stitch.Uniform

abbrev Groups (V W : Type) (T : ℕ) :=
  Unit ⊕ Unit ⊕ Unit ⊕ (Fin T × (V ⊕ W)) ⊕ (Fin T × (V ⊕ W))

variable {V W : Type} [Fintype V] [Fintype W] {T m n : ℕ} [NeZero m] [NeZero n]
    (A B : Fin m → Fin n → ℝ)
    (p : Fixed.Index (Fin m) (Fin n) V W T → Game.Dist (Fin m) × Game.Dist (Fin n))

private def pureWinner {k : ℕ} [NeZero k] (f : Fin k → Game.Dist (Fin m) × Game.Dist (Fin n)) :=
  f (first (fun i => testPair A B (f i)))

private theorem pureWinner_ok {k : ℕ} [NeZero k]
    (f : Fin k → Game.Dist (Fin m) × Game.Dist (Fin n))
    (i : Fin k) (h : Game.Nash A B (f i).1 (f i).2) :
    Game.Nash A B (pureWinner A B f).1 (pureWinner A B f).2 :=
  (testPair_iff A B _).mp (first_ok (fun j => testPair A B (f j))
    ⟨i,(testPair_iff A B _).mpr h⟩)

def groups : Groups V W T → Game.Dist (Fin m) × Game.Dist (Fin n)
  | .inl _ => p (.inl ())
  | .inr (.inl _) => pureWinner A B (fun i => p (.inr (.inl (.inl i))))
  | .inr (.inr (.inl _)) => pureWinner A B (fun j => p (.inr (.inr (.inl j))))
  | .inr (.inr (.inr (.inl i))) => p (.inr (.inl (.inr i)))
  | .inr (.inr (.inr (.inr i))) => p (.inr (.inr (.inr i)))

omit [Fintype V] [Fintype W] in
theorem groups_ok (h : ∃ i, Game.Nash A B (p i).1 (p i).2) :
    ∃ j, Game.Nash A B (groups A B p j).1 (groups A B p j).2 := by
  rcases h with ⟨(_ | ((i | i) | (j | j))),h⟩
  · exact ⟨.inl (),h⟩
  · exact ⟨.inr (.inl ()),pureWinner_ok A B (fun i => p (.inr (.inl (.inl i)))) i h⟩
  · exact ⟨.inr (.inr (.inr (.inl i))),h⟩
  · exact ⟨.inr (.inr (.inl ())),pureWinner_ok A B (fun j => p (.inr (.inr (.inl j)))) j h⟩
  · exact ⟨.inr (.inr (.inr (.inr j))),h⟩

def winner :=
  groups A B p (Bit.pick (fun i => testPair A B (groups A B p i)))

theorem winner_ok (h : ∃ i, Game.Nash A B (p i).1 (p i).2) :
    Game.Nash A B (winner A B p).1 (winner A B p).2 := by
  obtain ⟨j,hj⟩ := groups_ok A B p h
  exact (testPair_iff A B _).mp (Bit.pick_ok (fun i => testPair A B (groups A B p i))
    ⟨j,(testPair_iff A B _).mpr hj⟩)

end Stitch.Uniform
end
