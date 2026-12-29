import Fixed.CodeTicks

/-! Width and integer operation bound of any encoded matrix instruction.
The two fixed permutations in the analysis are inverted, so this applies
to the actual order used by a generated matrix. -/
namespace Stitch.Uniform
open Bit Fixed

private theorem gate_matrix {U V : Type} [Fintype U] [Fintype V] [Nonempty U] [Nonempty V]
    {l u : ℕ} (p : Option (Fin (Fintype.card U) ⊕ Fin (Fintype.card V)))
    (A : U → V → ℚ) (hm : Fintype.card U ≤ l) (hn : Fintype.card V ≤ l)
    (h : ∀ i j, Fits u (A i j : ℝ)) :
    let b := (rawContract mwContract).time.eval (l+u+1)
    Fits b (Code.gate p (Code.matrix A) : ℝ) ∧ Code.gateTicks (Code.matrix A) ≤ b := by
  obtain ⟨cost,flag,row,col⟩ := (rawContract mwContract).bound _ hm hn h
  refine ⟨?_,(Code.gateTicks_eq A).trans_le cost⟩
  obtain ⟨hf,hr,hc⟩ := raw_on_rat A
  rcases p with _ | (i|j)
  · rw [hf] at flag
    simp only [Code.gate,apply_ite Rat.cast,Rat.cast_one,Rat.cast_zero]
    exact flag
  · obtain ⟨i,rfl⟩ := (Fintype.equivFin U).surjective i
    have hi := row i
    rw [hr i] at hi
    exact hi
  · obtain ⟨j,rfl⟩ := (Fintype.equivFin V).surjective j
    have hj := col j
    rw [hc j] at hj
    exact hj

private theorem gate_dims {m n l u : ℕ} [NeZero m] [NeZero n]
    (U V : Type) [Fintype U] [Fintype V] [Nonempty U] [Nonempty V]
    (em : m = Fintype.card U) (en : n = Fintype.card V)
    (p : Option (Fin m ⊕ Fin n)) (F : Fin m → Fin n → ℚ)
    (hm : m ≤ l) (hn : n ≤ l) (h : ∀ i j, Fits u (F i j : ℝ)) :
    let b := (rawContract mwContract).time.eval (l+u+1)
    Fits b (Code.gate p F : ℝ) ∧ Code.gateTicks F ≤ b := by
  subst m n
  let A := fun i j => F (Fintype.equivFin U i) (Fintype.equivFin V j)
  have he : Code.matrix A = F := by
    funext i j
    simp only [Code.matrix,A,Equiv.apply_symm_apply]
  rw [← he]
  exact gate_matrix p A hm hn fun i j => h _ _

theorem gate_rate {m n l u : ℕ} [NeZero m] [NeZero n]
    (p : Option (Fin m ⊕ Fin n)) (F : Fin m → Fin n → ℚ)
    (hm : m ≤ l) (hn : n ≤ l) (h : ∀ i j, Fits u (F i j : ℝ)) :
    let b := (rawContract mwContract).time.eval (l+u+1)
    Fits b (Code.gate p F : ℝ) ∧ Code.gateTicks F ≤ b :=
  gate_dims (Fin m) (Fin n) (Fintype.card_fin m).symm (Fintype.card_fin n).symm
    p F hm hn h

#print axioms gate_rate
end Stitch.Uniform
