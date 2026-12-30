import Tape.Int
import Mathlib.Data.Rat.Floor

/-! Euclidean division by a positive denominator on a sign and magnitude
representation. For a negative numerator -(a+1), rounding down gives
-((a / d) + 1). This covers both exact and nonexact quotients. -/
namespace Stitch.Tape

private theorem ediv_signed (z : ℤ) (d : ℕ) (hd : 0 < d) :
    (if z < 0 then -((((z.natAbs - 1) / d + 1 : ℕ) : ℤ))
     else ((z.natAbs / d : ℕ) : ℤ)) = z / (d : ℤ) := by
  cases z with
  | ofNat n =>
    rw [if_neg (show ¬Int.ofNat n < 0 from not_lt_of_ge (Int.natCast_nonneg n))]
    rfl
  | negSucc n =>
    rw [if_pos (by omega)]
    cases d with
    | zero => exact (Nat.lt_irrefl _ hd).elim
    | succ k => rfl

variable {X : Type} {E : X → W}

private theorem signed_div {i : X → ℤ} {n : X → ℕ}
    (hi : Z E i) (hn : B E n) (hp : ∀ x, 0 < n x) :
    Z E (fun x => i x / (n x : ℤ)) := by
  have small := B.sub hi.1 (B.const 1)
  have neg := Z.neg (B.toZ (B.add (B.div small hn) (B.const 1)))
  have pos := B.toZ (B.div hi.1 hn)
  exact (Z.ite hi.2 neg pos).congr fun x => ediv_signed _ _ (hp x)

theorem Q.floor {q : X → ℚ} (h : Q E q) : Z E (fun x => ⌊q x⌋) :=
  (signed_div h.1 h.2 fun x => (q x).den_pos).congr fun _ => Rat.floor_def'.symm

theorem Q.ceil {q : X → ℚ} (h : Q E q) : Z E (fun x => ⌈q x⌉) :=
  (Z.neg (signed_div (Z.neg h.1) h.2 fun x => (q x).den_pos)).congr fun x =>
    (Rat.ceil_def' (q x)).symm

#print axioms Q.floor
#print axioms Q.ceil
end Stitch.Tape
