import Fixed.Bundle

/-! Compare the common-width input to ordinary per-entry binary
length. The latter counts the binary dimensions, signs and the
individual numerator and denominator lengths, without any padding. -/
namespace Stitch.Fixed
open Bit Finset

variable {I J : Type} [Fintype I] [Fintype J]

def payload (q : ℚ) : ℕ := 1 + q.num.natAbs.size + q.den.size

noncomputable def denseBits (g : GamePair I J) : ℕ :=
  (Fintype.card I).size + (Fintype.card J).size + ∑ k, payload (entry g k)

noncomputable def padding : Polynomial ℕ :=
  let X : Polynomial ℕ := Polynomial.X
  3*X + 3 + X * (1 + 2*X)

theorem padding_eval (l : ℕ) : padding.eval l = 3*l + 3 + l * (1 + 2*l) := by
  simp [padding]

theorem padding_bound [Nonempty I] [Nonempty J] (g : GamePair I J)
    {l : ℕ} (h : denseBits g ≤ l) :
    (encode g).length ≤ padding.eval l := by
  have hs : ∑ k, payload (entry g k) ≤ l := (Nat.le_add_left _ _).trans h
  have hc : Fintype.card (Bool × I × J) ≤ l := by
    calc
      _ = ∑ _k : Bool × I × J, (1:ℕ) := by simp
      _ ≤ _ := (sum_le_sum (fun k _ => show 1 ≤ payload (entry g k) by
        unfold payload
        omega)).trans hs
  have hw : fieldWidth g ≤ l := by
    unfold fieldWidth
    apply Finset.sup_le
    intro k hk
    have he := (single_le_sum (f := fun k => payload (entry g k))
      (fun _ _ => Nat.zero_le _) hk).trans hs
    unfold payload at he
    omega
  have hi : Fintype.card I ≤ l :=
    (Fintype.card_le_of_injective
      (fun i : I => (true,i,Classical.arbitrary J)) (fun _ _ h' => congrArg (fun p : Bool × I × J => p.2.1) h')).trans hc
  have hj : Fintype.card J ≤ l :=
    (Fintype.card_le_of_injective
      (fun j : J => (true,Classical.arbitrary I,j)) (fun _ _ h' => congrArg (fun p : Bool × I × J => p.2.2) h')).trans hc
  rw [encode_length,inputSize,padding_eval]
  exact Nat.add_le_add (by omega) (Nat.mul_le_mul hc (by omega))

/-- Even the unpadded binary payload controls the cost of the original
executable interface, including its common-width input scans. -/
def DenseBound : Prop :=
  ∃ P : Polynomial ℕ, ∀ l : ℕ, ∃ b : List Bool, b.length ≤ P.eval l ∧
    ∀ (m n : ℕ) [NeZero m] [NeZero n] (g : GamePair (Fin m) (Fin n)),
      denseBits g ≤ l →
        Bundle.charge b (encode g) ≤ P.eval l ∧
        (Normalized g → Solves g (Bundle.execute b (encode g)))

theorem dense_of_length (h : LengthBound) : DenseBound := by
  obtain ⟨P,hP⟩ := h
  refine ⟨P.comp padding,fun l => ?_⟩
  obtain ⟨b,hb,hg⟩ := hP (padding.eval l)
  simp only [Polynomial.eval_comp]
  exact ⟨b,hb,fun m n _ _ g h => hg m n g (padding_bound g h)⟩

#print axioms padding_bound
#print axioms dense_of_length
end Stitch.Fixed
