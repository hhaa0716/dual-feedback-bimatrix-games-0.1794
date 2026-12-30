import Uniform.Input

/-! The address order of the raw input is a permutation of the parser's
standard key order. This lemma permits reasoning about the parser on any
row-major stream, including out-of-range queries. -/
namespace Stitch.Tape
open Bit

variable {m n : ℕ}

private abbrev Key (m n : ℕ) := Bool × Fin m × Fin n

private theorem reordered_exists (g : GamePair (Fin m) (Fin n))
    (e : Key m n ≃ Fin (Fintype.card (Key m n))) :
    ∃ a : GamePair (Fin m) (Fin n),
    header m ++ header n ++ header (fieldWidth g) ++
      ((List.finRange (Fintype.card (Key m n))).map e.symm).flatMap
        (fun k => writeField (field g k)) = encode a := by
  let t : Equiv.Perm (Key m n) := (Fintype.equivFin _).trans e.symm
  let a : GamePair (Fin m) (Fin n) :=
    (fun i j => entry g (t (false,i,j)), fun i j => entry g (t (true,i,j)))
  have he (k : Key m n) : entry a k = entry g (t k) := by
    rcases k with ⟨b,p⟩
    cases b <;> rfl
  have hw : fieldWidth a = fieldWidth g := by
    let w := fun (q : ℚ) => max q.num.natAbs.size q.den.size
    apply le_antisymm
    · apply Finset.sup_le
      intro k _
      rw [he]
      exact Finset.le_sup (f := fun l => w (entry g l)) (Finset.mem_univ _)
    · apply Finset.sup_le
      intro k _
      have h := Finset.le_sup (f := fun l => w (entry a l)) (Finset.mem_univ (t.symm k))
      rw [he, Equiv.apply_symm_apply] at h
      exact h
  have hf (k : Fin (Fintype.card (Key m n))) :
      writeField (field a ((Fintype.equivFin _).symm k)) = writeField (field g (e.symm k)) := by
    simp only [field, he, t, Equiv.trans_apply, Equiv.apply_symm_apply]
    rw [hw]
  refine ⟨a, ?_⟩
  simp only [encode, Fintype.card_fin, hw, List.flatMap_map, hf]

theorem canonical_encoded (g : GamePair (Fin m) (Fin n)) :
    ∃ a : GamePair (Fin m) (Fin n), Uniform.canonical g = encode a :=
  reordered_exists g _

#print axioms canonical_encoded
end Stitch.Tape
