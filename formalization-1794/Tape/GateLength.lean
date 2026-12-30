import Tape.Codec
import Tape.Pack
import Feedback.ApproximateLP

namespace Stitch.Tape.Gate
open Feedback.ApproximateLP

private theorem vecLength {m b : ℕ} (s : State m) (h : ∀ j : Fin m, s[j].natAbs ≤ b) :
    (vec (fun j : Fin m => zcode s[j])).length ≤ m * (4 * b + 5) := by
  rw [vec, Fixed.Code.length_pack]
  calc
    _ ≤ ∑ _j : Fin m, (4 * b + 5) := by
      apply Finset.sum_le_sum
      intro j _
      have hs : s[j].natAbs.size ≤ b := Nat.size_le.mpr ((h j).trans_lt Nat.lt_two_pow_self)
      simp only [frame, List.length_append, Fixed.Code.length_unary, zcode, pair_length,
        List.length_cons, List.length_nil, Nat.size_eq_bits_len]
      omega
    _ = _ := by simp

/-- A common polynomial bound for all intermediate score vectors up to the given horizon. -/
theorem stateBound {X : Type} {E : X → W} {m n : X → ℕ}
    [∀ x, NeZero (m x)] [∀ x, NeZero (n x)] {g : ∀ x, Fin (m x) → Fin (n x) → ℤ}
    (hm : U E m) {K : ℕ} (hb : ∀ x i j, 0 ≤ g x i j ∧ g x i j ≤ K)
    {t : X → ℕ} (ht : U E t) :
    ∃ q : Polynomial ℕ, ∀ x i, i ≤ t x →
      (vec (fun j : Fin (m x) => zcode (Feedback.ApproximateLP.state (g x) i)[j])).length ≤
        q.eval (E x).length := by
  have h : Small E (fun x => m x * (4 * (t x * K) + 5)) :=
    hm.bound.mul (((Small.const 4).mul (ht.bound.mul (Small.const K))).add (Small.const 5))
  obtain ⟨q, hq⟩ := h
  refine ⟨q, fun x i hi => le_trans (vecLength _ ?_) (hq x)⟩
  intro j
  have hs := score_magnitude (g x) (hb x) i j
  rw [← Int.natCast_natAbs] at hs
  exact le_trans (by exact_mod_cast hs) (Nat.mul_le_mul_right K hi)

#print axioms stateBound
end Stitch.Tape.Gate
