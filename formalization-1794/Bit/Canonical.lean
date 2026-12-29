import Bit.School
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Nat.Size

/-! Exact computation of the least width from a reduced fraction. -/
namespace Stitch.Bit

/-- Reducing a representation does not increase either magnitude. -/
theorem reduced {L : ℕ} {q : ℚ} (h : Fits L (q : ℝ)) :
    |q.num| ≤ (2 : ℤ)^L ∧ q.den ≤ 2^L := by
  obtain ⟨a,b,hb,ha,hb',hq⟩ := h
  have he : q = Rat.divInt a b := by
    apply Rat.cast_injective (α := ℝ)
    rw [Rat.cast_divInt, Int.cast_natCast]
    exact hq
  obtain ⟨c,ca,cb⟩ := Rat.num_den_mk (by omega : (b : ℤ) ≠ 0) he
  have hc : c ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at cb
    omega
  have hm (x : ℤ) : x.natAbs ≤ (c*x).natAbs := by
    rw [Int.natAbs_mul]
    exact Nat.le_mul_of_pos_left _ (by omega)
  constructor
  · have hu := hm q.num
    rw [← ca] at hu
    rw [← Int.natCast_natAbs]
    exact_mod_cast hu.trans ha
  · have hu := hm (q.den : ℤ)
    rw [← cb, Int.natAbs_natCast, Int.natAbs_natCast] at hu
    exact hu.trans hb'


def bits (a : ℕ) := (a - 1).size

theorem bits_le {a n : ℕ} : bits a ≤ n ↔ a ≤ 2^n := by
  rw [bits, Nat.size_le]
  have := Nat.one_le_two_pow (n := n)
  omega

def rationalWidth (q : ℚ) := max (bits q.num.natAbs) (bits q.den)

theorem canonical_fit (q : ℚ) : Fits (rationalWidth q) (q : ℝ) :=
  ⟨q.num,q.den,q.den_pos,bits_le.mp (le_max_left _ _),bits_le.mp (le_max_right _ _),
   Rat.cast_def q⟩

theorem rational_width (q : ℚ) : width (q : ℝ) = rationalWidth q := by
  apply le_antisymm (canonical_fit q).width_le
  obtain ⟨ha,hb⟩ := reduced (canonical_fit q).at_width
  rw [← Int.natCast_natAbs] at ha
  exact max_le (bits_le.mpr (by exact_mod_cast ha)) (bits_le.mpr hb)

end Stitch.Bit
