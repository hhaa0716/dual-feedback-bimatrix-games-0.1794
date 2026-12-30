import Tape.Rat
import Tape.Codec
import Tape.MinIdx
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A scan for the first maximum. Ties select the least index.
The final lookup returns the corresponding rational value. -/
namespace Stitch.Tape
open Finset

private theorem first_max {m : ℕ} [NeZero m] (f : Fin m → ℚ) :
    ∃ i, f i = univ.sup' univ_nonempty f ∧
      (∀ j, f j ≤ f i) ∧ (∀ j, f i ≤ f j → i ≤ j) := by
  let s := univ.filter fun i => f i = univ.sup' univ_nonempty f
  have hs : s.Nonempty := by
    obtain ⟨i,hi,he⟩ := exists_mem_eq_sup' univ_nonempty f
    exact ⟨i,mem_filter.mpr ⟨hi,he.symm⟩⟩
  have hm := (mem_filter.mp (min'_mem s hs)).2
  have le (j) : f j ≤ univ.sup' univ_nonempty f := le_sup' f (mem_univ j)
  refine ⟨s.min' hs,hm,fun j => (le j).trans_eq hm.symm,fun j h => ?_⟩
  exact min'_le s j (mem_filter.mpr ⟨mem_univ j,(le j).antisymm (hm.symm.trans_le h)⟩)

theorem QA.best {X : Type} {E : X → W} {n : X → ℕ} [∀ x, NeZero (n x)]
    {a : ∀ x, Fin (n x) → ℚ} (hn : U E n) (h : QA E n a) :
    Q E (fun x => Finset.univ.sup' Finset.univ_nonempty (a x)) := by
  choose i he hl ht using fun x => first_max (a x)
  have neg : QA E n (fun x j => -a x j) := Q.neg h
  have hi := QA.minIdx (i := i) hn neg
    (fun x j => neg_le_neg (hl x j)) (fun x j h' => ht x j (neg_le_neg_iff.mp h'))
  exact (QA.get h (r := id) (P.id E) i hi).congr he

#print axioms QA.best
end Stitch.Tape
