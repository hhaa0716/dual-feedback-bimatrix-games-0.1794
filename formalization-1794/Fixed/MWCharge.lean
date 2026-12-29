import Fixed.MWInput
import Feedback.ApproximatePrimitives

/-!
The rational formula tariff at the boundary of the integer solver.
Fixed index permutations are wiring. Charge every matrix entry and both
output arrays, even when only one coordinate of the reply is requested.
-/
noncomputable section
namespace Stitch.Fixed
open Bit hiding bits
open Feedback.ApproximatePrimitives

variable {U V : Type} [Fintype U] [Fintype V]

theorem port_one (b : ℕ) : Fits b 1 :=
  ⟨1, 1, by decide, by simpa using (Nat.one_le_two_pow (n := b)),
    Nat.one_le_two_pow, by simp⟩

theorem port_min {x : ℝ} {b : ℕ} (h : Fits b x) : Fits b (min 1 x) := by
  rcases le_total 1 x with e | e
  · rw [min_eq_left e]
    exact port_one b
  · rwa [min_eq_right e]

theorem port_clamp {x : ℝ} {b : ℕ} (h : Fits b x) :
    Fits b (max (-1) (min 1 x)) := by
  rcases le_total (-1) (min 1 x) with e | e
  · rw [max_eq_right e]
    exact port_min h
  · rw [max_eq_left e]
    exact (port_one b).neg

theorem mwA_fits {b : ℕ} (F : U → V → ℝ) (h : ∀ i j, Fits b (F i j)) :
    ∀ i j, Fits b (mwA F i j : ℝ) := by
  intro i j
  simp only [mwA, Rat.cast_max, Rat.cast_min, Rat.cast_neg, Rat.cast_one,
    (h _ _).read_wire]
  exact port_clamp (h _ _)

/-- One full wire read, one rational normalization, two comparisons and
two selections as in `Runs.ite`, followed by a word write. -/
def loadTicks (x : ℝ) : ℕ :=
  let y := min 1 x
  (wire x).length + pairTicks x 0 + 2*pairTicks 1 x + 2*pairTicks (-1) y +
    writeTicks (max (-1) y)

def loadLimit (b : ℕ) : ℕ :=
  2*b+4 + 5*(100*(2*b+4)^3) + (2*b+4)

private theorem load_le {b : ℕ} {x : ℝ} (h : Fits b x) :
    loadTicks x ≤ loadLimit b := by
  have h0 := pairTicks_le h (fits_zero b)
  have h1 := pairTicks_le (port_one b) h
  have h2 := pairTicks_le (port_one b).neg (port_min h)
  have h3 := h.width_le
  have h4 := (port_clamp h).width_le
  simp only [loadTicks, wire_length, loadLimit, writeTicks]
  omega

theorem port_sum {f : U → ℕ} {k b : ℕ} (hu : Fintype.card U ≤ k) (h : ∀ i, f i ≤ b) :
    ∑ i, f i ≤ k*b := by
  calc
    _ ≤ ∑ _i : U, b := Finset.sum_le_sum fun i _ => h i
    _ = Fintype.card U * b := by simp
    _ ≤ k*b := Nat.mul_le_mul_right _ hu

def inputTicks (F : U → V → ℝ) : ℕ :=
  ∑ i, ∑ j, loadTicks (F i j)

theorem inputTicks_le {k : ℕ} (F : U → V → ℝ)
    (hu : Fintype.card U ≤ k) (hv : Fintype.card V ≤ k) (h : ∀ i j, Fits k (F i j)) :
    inputTicks F ≤ k*(k*loadLimit k) :=
  port_sum hu fun i => port_sum hv fun j => load_le (h i j)

/-- Read both signed integers of the unreduced fraction, normalize at
the cubic tariff on their total length, and write the reduced word.
The normalization charge uses the raw operands even when they cancel. -/
def rawTicks (a b : ℤ) (x : ℝ) : ℕ :=
  let w := bits a + bits b
  w + 100*(w+4)^3 + writeTicks x

def rawLimit (k : ℕ) : ℕ :=
  2*k+4 + 100*(2*k+8)^3 + (2*k+4)

theorem rawTicks_le {k : ℕ} {a b : ℤ} {x : ℝ} (ha : a.natAbs ≤ 2^k)
    (hb : b.natAbs ≤ 2^k) (hx : Fits k x) :
    rawTicks a b x ≤ rawLimit k := by
  have hw : bits a + bits b ≤ 2*k+4 := by
    have h1 := bitsBound a k ha
    have h2 := bitsBound b k hb
    omega
  have hp := Nat.pow_le_pow_left (show bits a + bits b + 4 ≤ 2*k+8 by omega) 3
  have := hx.width_le
  simp only [rawTicks, rawLimit, writeTicks]
  omega

theorem flagTicks_le {x : ℝ} {k : ℕ} (h : Fits k x) :
    pairTicks x Game.r ≤ 100*(2*(k+13)+4)^3 := by
  have hr : Fits 13 Game.r :=
    ⟨897, 5000, by decide, by decide, by decide, by norm_num [Game.r]⟩
  exact pairTicks_le (h.up (by omega)) (hr.up (by omega))

#print axioms inputTicks_le
#print axioms rawTicks_le
end Stitch.Fixed
end
