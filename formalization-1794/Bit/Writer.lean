import Bit.PairCost
import Bit.Canonical
import Mathlib.Algebra.BigOperators.Fin

/-!
Output encoding. Each scalar word stores a sign, one reserved bit, and
the two magnitudes interleaved least significant bits first. The array
of words costs exactly the write charge in Bit.PairCost. An optional
framing bit on each data bit gives a single self-delimiting stream of
at most twice the array length. The decoder has no real inputs.
-/

namespace Stitch.Bit

private def digits : ℕ → ℕ → ℕ → List Bool
  | 0, _, _ => []
  | k+1, a, b => decide (a%2 = 1) :: decide (b%2 = 1) :: digits k (a/2) (b/2)

private def undigits : List Bool → ℕ × ℕ
  | a :: b :: t =>
    let p := undigits t
    (a.toNat + 2*p.1, b.toNat + 2*p.2)
  | _ => (0,0)

private theorem digits_length (k a b : ℕ) : (digits k a b).length = 2*k := by
  induction k generalizing a b with
  | zero => simp [digits]
  | succ k ih =>
    rw [digits, List.length_cons, List.length_cons, ih]
    omega

private theorem lowBit (n : ℕ) : (decide (n%2 = 1)).toNat = n%2 := by
  by_cases h : n%2 = 1
  · simp [h]
  simp [show n%2 = 0 by omega]

private theorem undigits_digits {k a b : ℕ} (ha : a < 2^k) (hb : b < 2^k) :
    undigits (digits k a b) = (a,b) := by
  induction k generalizing a b with
  | zero =>
    simp only [pow_zero] at ha hb
    rw [show a = 0 by omega, show b = 0 by omega]
    rfl
  | succ k ih =>
    rw [pow_succ] at ha hb
    simp only [digits, undigits, ih (a := a/2) (b := b/2) (by omega) (by omega), lowBit]
    exact Prod.ext (Nat.mod_add_div _ _) (Nat.mod_add_div _ _)

def readWire : List Bool → ℚ
  | sign :: _ :: bits =>
      let p := undigits bits
      (if sign then -(p.1 : ℚ) else (p.1 : ℚ)) / (p.2 : ℚ)
  | _ => 0

/-- Computable encoder used by the executable rational evaluator. -/
def ratWire (q : ℚ) : List Bool :=
  decide (q.num < 0) :: false :: digits (rationalWidth q + 1) q.num.natAbs q.den

theorem ratWire_read (q : ℚ) : readWire (ratWire q) = q := by
  have ha : q.num.natAbs < 2^(rationalWidth q+1) := by
    rw [pow_succ]
    have := bits_le.mp (show bits q.num.natAbs ≤ rationalWidth q from le_max_left _ _)
    have := Nat.one_le_two_pow (n := rationalWidth q)
    omega
  have hb : q.den < 2^(rationalWidth q+1) := by
    rw [pow_succ]
    have := bits_le.mp (show bits q.den ≤ rationalWidth q from le_max_right _ _)
    have := Nat.one_le_two_pow (n := rationalWidth q)
    omega
  have he (a : ℤ) : (if a < 0 then -(a.natAbs : ℚ) else (a.natAbs : ℚ)) = (a : ℚ) := by
    split
    · have e : (a.natAbs : ℤ) = -a := by omega
      rw [← Int.cast_natCast,e,Int.cast_neg,neg_neg]
    · have e : (a.natAbs : ℤ) = a := by omega
      rw [← Int.cast_natCast,e]
  simp only [ratWire,readWire,undigits_digits ha hb,decide_eq_true_eq,he]
  exact Rat.num_div_den q

noncomputable section

private def asRat (x : ℝ) : ℚ := by
  classical
  exact if h : ∃ q : ℚ, (q : ℝ) = x then h.choose else 0

def wire (x : ℝ) : List Bool :=
  let q := asRat x
  decide (q.num < 0) :: false :: digits (width x + 1) q.num.natAbs q.den

theorem wire_rat (q : ℚ) : wire (q : ℝ) = ratWire q := by
  have eq : asRat (q : ℝ) = q := by
    unfold asRat
    rw [dif_pos (show ∃ r : ℚ, (r : ℝ) = (q : ℝ) from ⟨q,rfl⟩)]
    exact Rat.cast_injective (α := ℝ) (Exists.choose_spec (show ∃ r : ℚ, (r : ℝ) = (q : ℝ) from ⟨q,rfl⟩))
  simp only [wire,eq,rational_width,ratWire]

theorem wire_length (x : ℝ) : (wire x).length = writeTicks x := by
  simp only [wire, List.length_cons, digits_length, writeTicks]
  omega

theorem Fits.read_wire {n : ℕ} {x : ℝ} (h : Fits n x) : (readWire (wire x) : ℝ) = x := by
  obtain ⟨q,rfl⟩ := h.q
  rw [wire_rat,ratWire_read]

variable {X I J : Type} [Fintype I] [Fintype J]
    {M : Model X} {C : Contract M.S} {x : X → Game.Dist I} {y : X → Game.Dist J} {b : ℕ}

theorem ChargedPair.binary (h : ChargedPair M C x y b) (z : X) :
    ((∀ i, (readWire (wire ((x z).w i)) : ℝ) = (x z).w i) ∧
     (∀ j, (readWire (wire ((y z).w j)) : ℝ) = (y z).w j)) ∧
    (∑ i, (wire ((x z).w i)).length) + (∑ j, (wire ((y z).w j)).length) ≤ b := by
  obtain ⟨s,t,_,_,hz⟩ := h
  obtain ⟨hx,hy,hb⟩ := hz z
  refine ⟨⟨fun i => (hx i).read_wire, fun j => (hy j).read_wire⟩, ?_⟩
  simp only [wire_length]
  exact (Nat.add_le_add (Finset.sum_le_sum fun _ _ => Nat.le_add_left _ _)
    (Finset.sum_le_sum fun _ _ => Nat.le_add_left _ _)).trans hb

#print axioms ChargedPair.binary

end
end Stitch.Bit
