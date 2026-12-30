import Tape.NatAdd

/-! Multiply from the high bit of the second operand down. Each iteration
doubles the partial product and adds the first operand for a set bit. -/
namespace Stitch.Tape

private def partialProduct (m n i : ℕ) := m * (n >>> (n.size - i))

private theorem partialProduct_bound (m n i : ℕ) :
    (partialProduct m n i).size ≤ m.size + n.size := by
  rw [Nat.size_le, Nat.pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self m)
    ((Nat.shiftRight_le n _).trans_lt (Nat.lt_size_self n))

private theorem partialProduct_step (m n i : ℕ) (hi : i < n.size) :
    partialProduct m n i + partialProduct m n i +
      (if (n >>> (n.size - (i+1))).bodd then m else 0) =
    partialProduct m n (i+1) := by
  unfold partialProduct
  rw [show n.size - i = n.size - (i+1) + 1 by omega, Nat.shiftRight_succ]
  generalize n >>> (n.size - (i+1)) = a
  have h := congrArg (m * ·) (Nat.bodd_add_div2 a)
  rw [Nat.mul_add, Nat.mul_left_comm m 2, Nat.div2_val] at h
  cases ha : a.bodd <;> simp [ha] at h ⊢ <;> omega

variable {X : Type} {E : X → W} {m n : X → ℕ}

theorem B.mul (a : B E m) (b : B E n) : B E (fun x => m x * n x) := by
  let s : X → ℕ → ℕ := fun x => partialProduct (m x) (n x)
  suffices B E (fun x => s x (n x).size) by
    simpa [s, partialProduct] using this
  refine B.iter (s := s) b.size ?_ (a.size.bound.add b.size.bound)
    (fun x i _ => partialProduct_bound _ _ _) ?_
  · refine B.congr (B.const 0) (fun x => ?_)
    simp [s, partialProduct, Nat.shiftRight_eq_zero _ _ (Nat.lt_size_self _)]
  · intro F env idx prev
    have ma := (B.along a (fun y : Step (fun x => (n x).size) => y.1)).comp env
    have nb := (B.along b (fun y : Step (fun x => (n x).size) => y.1)).comp env
    have bit := (nb.shiftRight (nb.size.sub (idx.add (U.const 1)))).bodd.eq_true
    refine B.congr (B.add (prev.add prev) (B.ite bit ma (B.const 0))) ?_
    exact fun y => partialProduct_step _ _ _ y.2.isLt

end Stitch.Tape
