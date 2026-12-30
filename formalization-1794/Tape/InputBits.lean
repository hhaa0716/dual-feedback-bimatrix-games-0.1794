import Tape.NatCore
import Tape.Read

/-! Decode little-endian fields of arbitrary width. The normalization step
in B.ofBits discards redundant high zeroes, including an all-zero field. -/
namespace Stitch.Tape
open Fixed

private theorem ofBits_at (s : W) (i : ℕ) :
    (ofBits s).testBit i = s[i]?.getD false := by
  induction s generalizing i with
  | nil => simp [ofBits]
  | cons b l ih =>
    change (Nat.bit b (ofBits l)).testBit i = _
    cases i with
    | zero => rw [Nat.testBit_bit_zero]; rfl
    | succ i => rw [Nat.testBit_bit_succ]; exact ih i

theorem ofBits_lsb {w : ℕ} (z : BitVec w) :
    ofBits (List.ofFn z.getLsb) = z.toNat := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [ofBits_at, BitVec.testBit_toNat]
  by_cases h : i < w
  · have h' : i < (List.ofFn z.getLsb).length := by simpa
    rw [List.getElem?_eq_getElem h', List.getElem_ofFn]
    rfl
  · have h' : (List.ofFn z.getLsb).length ≤ i := by simpa using Nat.le_of_not_lt h
    rw [List.getElem?_eq_none h', BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt h)]
    rfl

private def magnitude (n : ℕ) : W :=
  Code.unary n.size ++ List.ofFn (BitVec.ofNat n.size n).getLsb

variable {X : Type} {E : X → W}

private theorem magnitude_read {n : X → ℕ} {s : X → W}
    (h : P E (fun x => magnitude (n x) ++ s x)) : B E n ∧ P E s := by
  let d := fun x => List.ofFn (BitVec.ofNat (n x).size (n x)).getLsb
  have r : P E (fun x => Code.unary (n x).size ++ (d x ++ s x)) :=
    h.congr (fun x => List.append_assoc _ _ _)
  obtain ⟨w,u⟩ := r.unary
  obtain ⟨a,b⟩ := P.split u (U.congr w (fun x => (List.length_ofFn).symm))
  refine ⟨B.congr (B.ofBits a) ?_,b⟩
  intro x
  unfold d
  rw [ofBits_lsb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.size_le.mp le_rfl)]

/-- Parse the sign, both magnitudes and the exact suffix of a literal. -/
theorem Q.literal {q : X → ℚ} {g : X → W}
    (h : P E (fun x => Code.fraction (q x) ++ g x)) : Q E q ∧ P E g := by
  have hs : D E (fun x => (q x).num < 0) :=
    D.congr h.head.eq_true (fun _ => decide_eq_true_iff)
  have ht : P E (fun x => magnitude (q x).num.natAbs ++ (magnitude (q x).den ++ g x)) :=
    h.tail.congr (fun _ => List.append_assoc _ _ _)
  obtain ⟨a,t⟩ := magnitude_read ht
  obtain ⟨b,s⟩ := magnitude_read t
  exact ⟨⟨⟨a,hs⟩,b⟩,s⟩

#print axioms Q.literal
end Stitch.Tape
