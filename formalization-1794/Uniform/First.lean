import Bit.Base

/-! The score uses the loop index itself. Successful positions have scores
k, ..., 1 and unsuccessful ones have scores 0, ..., 1-k. -/
noncomputable section
namespace Stitch.Uniform

variable {k : ℕ}

def firstScore (f : Fin k → ℝ) (i : Fin k) : ℝ :=
  if f i ≤ 0 then (k : ℝ) - i.val else 0 - i.val

private theorem score_valid (f : Fin k → ℝ) (i : Fin k) :
    0 < firstScore f i ↔ f i ≤ 0 := by
  have lt : (i.val : ℝ) < k := by exact_mod_cast i.isLt
  have nn : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
  unfold firstScore
  split <;> constructor <;> intro <;> linarith

private theorem score_inj (f : Fin k → ℝ) : Function.Injective (firstScore f) := by
  intro i j he
  have iff : f i ≤ 0 ↔ f j ≤ 0 := by rw [← score_valid, ← score_valid f j, he]
  unfold firstScore at he
  simp only [iff] at he
  have h : (i.val : ℝ) = j.val := by split at he <;> linarith
  apply Fin.ext
  exact_mod_cast h

variable [NeZero k]

private theorem top_exists (f : Fin k → ℝ) : ∃ i, ∀ j, firstScore f j ≤ firstScore f i := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (firstScore f) Finset.univ_nonempty
  exact ⟨i, fun j => hi j (Finset.mem_univ _)⟩

def first (f : Fin k → ℝ) : Fin k := (top_exists f).choose

theorem first_max (f : Fin k → ℝ) (i : Fin k) : firstScore f i ≤ firstScore f (first f) :=
  (top_exists f).choose_spec i

theorem first_ok (f : Fin k → ℝ) (h : ∃ i, f i ≤ 0) : f (first f) ≤ 0 := by
  obtain ⟨i,hi⟩ := h
  exact (score_valid _ _).mp (((score_valid _ _).mpr hi).trans_le (first_max f i))

theorem first_selected (f a : Fin k → ℝ) :
    (∑ i, if firstScore f (first f) ≤ firstScore f i then a i else 0) = a (first f) := by
  rw [Finset.sum_eq_single (first f)]
  · simp
  · intro i _ hi
    exact if_neg (fun h => hi (score_inj f (le_antisymm (first_max f i) h)))
  · simp

end Stitch.Uniform
end
