import Tape.Rat
import Tape.Array

/-! Scan for the least index attaining the minimum. Only the incumbent
index is stored, and only a strict improvement replaces it. -/
namespace Stitch.Tape

section
variable {m : ℕ} [NeZero m] (a : Fin m → ℚ)

private def candidate : ℕ → Fin m
  | 0 => 0
  | k+1 =>
    let old := candidate k
    if hk : k < m then
      if a ⟨k,hk⟩ < a old then ⟨k,hk⟩ else old
    else old

private theorem candidate_step (j : Fin m) :
    candidate a (j.val+1) =
      if a j < a (candidate a j.val) then j else candidate a j.val := by
  simp only [candidate, dif_pos j.isLt]

private theorem candidate_correct (i : Fin m)
    (hl : ∀ j, a i ≤ a j) (ht : ∀ j, a j ≤ a i → i ≤ j)
    (k : ℕ) (hk : k ≤ m) :
    (candidate a k).val ≤ k ∧ (i.val < k → candidate a k = i) := by
  induction k with
  | zero => simp [candidate]
  | succ k ih =>
    obtain ⟨hprev,he⟩ := ih (by omega)
    rw [candidate_step a ⟨k,hk⟩]
    simp only
    constructor
    · split
      · exact Nat.le_succ k
      · exact hprev.trans (Nat.le_succ k)
    · intro hi
      by_cases h : i.val < k
      · rw [he h, if_neg (not_lt_of_ge (hl _))]
      · have hj : (⟨k,hk⟩ : Fin m) = i := Fin.ext (show k = i.val by omega)
        rw [hj]
        split
        · rfl
        · exact le_antisymm (show (candidate a k).val ≤ i.val by omega)
            (ht _ (le_of_not_gt ‹_›))

end

/-- The two hypotheses specify the result independently of the scan.
The index is computed in unary, so it can be reused as an array address. -/
theorem QA.minIdx {X : Type} {E : X → W} {n : X → ℕ} [∀ x, NeZero (n x)]
    {a : ∀ x, Fin (n x) → ℚ} {i : ∀ x, Fin (n x)} (hn : U E n) (h : QA E n a)
    (hl : ∀ x j, a x (i x) ≤ a x j)
    (ht : ∀ x j, a x j ≤ a x (i x) → i x ≤ j) : U E (fun x => (i x).val) := by
  let s := fun x k => ones (candidate (a x) k).val
  have scan : U E (fun x => (candidate (a x) (n x)).val) := by
    refine P.iter (s := s) hn (P.const []) ?_ ?_
    · obtain ⟨p,hp⟩ := hn.bound
      refine ⟨p,fun x k _ => ?_⟩
      simpa only [s,ones,List.length_replicate] using
        (candidate (a x) k).isLt.le.trans (hp x)
    · let j := fun y : Step n => candidate (a y.1) y.2.val
      have hj : U (state (n := n) E s) (fun y => (j y).val) := P.prev E n s
      have hi := U.idx E n s
      have hy := P.env E n s
      have fresh := h.get (r := Sigma.fst) hy (fun y => y.2) hi
      have old := h.get (r := Sigma.fst) hy j hj
      refine P.congr (U.ite (fresh.lt old) hi hj) fun y => ?_
      simp only [s,j,candidate_step (a y.1) y.2]
      split <;> rfl
  refine U.congr scan fun x => ?_
  rw [(candidate_correct (a x) (i x) (hl x) (ht x) (n x) le_rfl).2 (i x).isLt]

#print axioms QA.minIdx
end Stitch.Tape
