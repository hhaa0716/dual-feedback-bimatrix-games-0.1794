import Bit.Writer
import Fixed.CodeVector
import Mathlib.Data.Nat.Bits

/-! Interleaved numerator and denominator magnitudes, with high zero
padding implemented by reading the head of an empty suffix. -/
namespace Stitch.Tape

private theorem magnitudeHead (n : ℕ) :
    decide (n%2 = 1) = n.bits.head?.getD false := by
  have h : decide (n%2 = 1) = n.bodd := by
    rw [Nat.mod_two_of_bodd]
    cases n.bodd <;> rfl
  rw [h, Nat.bodd_eq_bits_head]
  cases n.bits <;> rfl

private theorem magnitudeDrop (n j : ℕ) :
    (n/2).bits.drop j = n.bits.drop (j+1) := by
  rw [← Nat.div2_val, Nat.div2_bits_eq_tail, ← List.drop_one, List.drop_drop, Nat.add_comm]

private theorem digitsPack (d : ℕ → ℕ → ℕ → List Bool)
    (hz : ∀ a b, d 0 a b = [])
    (hs : ∀ k a b, d (k+1) a b = decide (a%2 = 1) :: decide (b%2 = 1) :: d k (a/2) (b/2))
    (k a b : ℕ) :
    d k a b = Fixed.Code.pack (fun i : Fin k =>
      [(a.bits.drop i.val).head?.getD false,(b.bits.drop i.val).head?.getD false]) := by
  induction k generalizing a b with
  | zero => exact hz _ _
  | succ k ih =>
    rw [hs, ih, Fixed.Code.pack]
    simp only [magnitudeHead, magnitudeDrop, Fin.val_succ, Fin.val_zero, List.drop_zero]
    rfl

theorem output_fields (q : ℚ) :
    Bit.ratWire q = decide (q.num < 0) :: false ::
      Fixed.Code.pack (fun i : Fin (Bit.rationalWidth q + 1) =>
        [(q.num.natAbs.bits.drop i.val).head?.getD false,(q.den.bits.drop i.val).head?.getD false]) := by
  unfold Bit.ratWire
  exact congrArg (decide (q.num < 0) :: false :: ·)
    (digitsPack _ (fun _ _ => rfl) (fun _ _ _ => rfl) _ _ _)

#print axioms output_fields
end Stitch.Tape
