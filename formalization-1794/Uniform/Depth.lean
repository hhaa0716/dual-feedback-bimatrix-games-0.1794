import Fixed.Code

namespace Stitch.Uniform
open Fixed

def Shallow : ℕ → Code → Prop
  | _, .atom _ => True
  | _, .lit _ => True
  | d+1, .add a b => Shallow d a ∧ Shallow d b
  | d+1, .sub a b => Shallow d a ∧ Shallow d b
  | d+1, .mul a b => Shallow d a ∧ Shallow d b
  | d+1, .div a b => Shallow d a ∧ Shallow d b
  | d+1, .branch a b c e => Shallow d a ∧ Shallow d b ∧ Shallow d c ∧ Shallow d e
  | d+1, .total _ f => ∀ i, Shallow d (f i)
  | d+1, @Code.best _ _ _ f => ∀ i, Shallow d (f i)
  | d+1, @Code.lp _ _ _ _ _ f => ∀ i j, Shallow d (f i j)
  | 0, _ => False

theorem Shallow.up {d e : ℕ} {c : Code} (h : Shallow d c) (he : d ≤ e) : Shallow e c := by
  induction c generalizing d e with
  | atom | lit => simp [Shallow]
  | _ =>
    cases d <;> cases e <;> simp only [Shallow, Nat.add_le_add_iff_right] at * <;>
      first | contradiction | omega | grind

end Stitch.Uniform
