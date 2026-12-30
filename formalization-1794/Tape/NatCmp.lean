import Tape.NatAdd

/-! Exact binary comparisons by testing for a zero truncated difference. -/
namespace Stitch.Tape

variable {X : Type} {E : X → W} {m n : X → ℕ}

theorem B.le (a : B E m) (b : B E n) : D E (fun x => m x ≤ n x) := by
  apply D.congr (P.empty (a.sub b))
  intro x
  rw [← List.length_eq_zero_iff, Nat.size_eq_bits_len, Nat.size_eq_zero, Nat.sub_eq_zero_iff_le]

theorem B.lt (a : B E m) (b : B E n) : D E (fun x => m x < n x) :=
  D.congr (D.not (b.le a)) (fun _ => not_le)

theorem B.eq (a : B E m) (b : B E n) : D E (fun x => m x = n x) :=
  D.congr (D.and (a.le b) (b.le a)) (fun _ => le_antisymm_iff.symm)

end Stitch.Tape
