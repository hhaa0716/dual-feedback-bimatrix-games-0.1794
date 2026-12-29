import Bit.Canonical

/-! Executable rational charges for each comparison or addition in a
finite scan, with the operand order and starting index fixed by the code.
The prefix expressions describe the accumulator before each step. -/
namespace Stitch.Fixed
open Finset
open Bit (pairTicks rationalWidth rational_width sumTicks maxTicks before candidates has_leader)

def ratPairTicks (x y : ℚ) : ℕ := 100 * (rationalWidth x + rationalWidth y + 4)^3

theorem ratPairTicks_eq (x y : ℚ) :
    ratPairTicks x y = pairTicks (x : ℝ) (y : ℝ) := by
  rw [ratPairTicks, pairTicks, rational_width, rational_width]

variable {n : ℕ} {I : Type} [Fintype I]

def ratSumTicks (q : Fin n → ℚ) : ℕ :=
  ∑ i, ratPairTicks (∑ j ∈ univ.filter (· < i), q j) (q i)

private def seen (k i : Fin n) : Finset (Fin n) :=
  insert k (univ.filter (· < i))

private theorem seen_start (k i : Fin n) : (seen k i).Nonempty :=
  ⟨k, by simp [seen]⟩

def ratMaxTicks (k : Fin n) (q : Fin n → ℚ) : ℕ :=
  ∑ i, ratPairTicks ((seen k i).sup' (seen_start k i) q) (q i)

theorem ratSumTicks_eq {f : I → ℝ} {q : Fin (Fintype.card I) → ℚ}
    (h : ∀ i, (q (Fintype.equivFin I i) : ℝ) = f i) :
    ratSumTicks q = sumTicks f := by
  classical
  symm
  unfold sumTicks ratSumTicks
  apply Fintype.sum_equiv (Fintype.equivFin I)
  intro i
  rw [ratPairTicks_eq, h, Rat.cast_sum]
  apply congrArg (fun t => pairTicks t (f i))
  unfold before
  rw [Finset.sum_filter, Finset.sum_filter]
  apply Fintype.sum_equiv (Fintype.equivFin I)
  intro j
  rw [h j]

variable [Nonempty I]

private theorem mem_seen (i j : I) :
    Fintype.equivFin I j ∈ seen (Fintype.equivFin I (Classical.arbitrary I))
      (Fintype.equivFin I i) ↔ j ∈ candidates i := by
  classical
  simp [seen, candidates, before]

theorem ratMaxTicks_eq {f : I → ℝ} {q : Fin (Fintype.card I) → ℚ}
    (h : ∀ i, (q (Fintype.equivFin I i) : ℝ) = f i) :
    ratMaxTicks (Fintype.equivFin I (Classical.arbitrary I)) q = maxTicks f := by
  classical
  symm
  unfold maxTicks ratMaxTicks
  apply Fintype.sum_equiv (Fintype.equivFin I)
  intro i
  rw [ratPairTicks_eq, h]
  apply congrArg (fun t => pairTicks t (f i))
  let e := Fintype.equivFin I
  let k := e (Classical.arbitrary I)
  obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_sup' (seen_start k (e i)) q
  rw [he]
  obtain ⟨v, rfl⟩ := e.surjective j
  let a := (has_leader f i).choose
  obtain ⟨ha, hm⟩ := (has_leader f i).choose_spec
  change f a = (q (Fintype.equivFin I v) : ℝ)
  rw [h]
  refine le_antisymm ?_ (hm _ ((mem_seen i v).mp hj))
  have le := Finset.le_sup' q ((mem_seen i a).mpr ha)
  rw [he] at le
  rw [← h a, ← h v]
  exact_mod_cast le

#print axioms ratPairTicks_eq
#print axioms ratSumTicks_eq
#print axioms ratMaxTicks_eq
end Stitch.Fixed
