import Tape.Array
import Feedback.ApproximateLP

/-! Access to entries of an integer matrix under polynomial changes of context. -/
namespace Stitch.Tape.Gate

variable {X Y : Type} {E : X → W} {F : Y → W} {m n : X → ℕ}

def ZM (E : X → W) (m n : X → ℕ) (a : ∀ x, Fin (m x) → Fin (n x) → ℤ) : Prop :=
  ∀ {Y : Type} {F : Y → W} {r : Y → X}, P F (fun y => E (r y)) →
    ∀ (i : ∀ y, Fin (m (r y))) (j : ∀ y, Fin (n (r y))),
    U F (fun y => (i y).val) → U F (fun y => (j y).val) →
    Z F (fun y => a (r y) (i y) (j y))

theorem ZM.sub {g : ∀ x, Fin (m x) → Fin (n x) → ℤ} (h : ZM E m n g) {r : Y → X}
    (hs : P F (fun y => E (r y))) :
    ZM F (fun y => m (r y)) (fun y => n (r y)) (fun y => g (r y)) := by
  intro D G k hk
  exact h (r := fun z => r (k z)) (hk.comp (hs.along k))

end Stitch.Tape.Gate
