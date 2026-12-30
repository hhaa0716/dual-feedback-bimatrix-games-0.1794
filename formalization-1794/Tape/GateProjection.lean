import Tape.Array
import Tape.Read

namespace Stitch.Tape
open Fixed

def pickProjection {m n : ℕ} (f : ℚ) (p : Fin m → ℚ) (q : Fin n → ℚ) :
    Option (Fin m ⊕ Fin n) → ℚ
  | none => f
  | some (.inl i) => p i
  | some (.inr j) => q j

private def projIndex {m n : ℕ} : Option (Fin m ⊕ Fin n) → ℕ
  | none => 0
  | some (.inl i) => i.val
  | some (.inr j) => j.val

/-- The two tag bits specify the branch. The next unary field gives a
valid index on either array branch, even when the other array is empty. -/
theorem Q.pickProjection {X : Type} {E : X → W} {m n : X → ℕ} {f : X → ℚ}
    {p : ∀ x, Fin (m x) → ℚ} {q : ∀ x, Fin (n x) → ℚ}
    {proj : ∀ x, Option (Fin (m x) ⊕ Fin (n x))}
    (hf : Q E f) (hp : QA E m p) (hq : QA E n q)
    (hr : P E (fun x => Code.projection (proj x))) :
    Q E (fun x => Stitch.Tape.pickProjection (f x) (p x) (q x) (proj x)) := by
  have index : U E (fun x => projIndex (proj x)) := by
    have payload : P E (fun x => Code.unary (projIndex (proj x)) ++
        List.replicate (m x + n x - projIndex (proj x)) false) := by
      refine hr.tail.tail.congr ?_
      intro x
      rcases proj x with _ | (i | j) <;> rfl
    exact payload.unary.1
  have left : D E (fun x => ∃ i, proj x = some (.inl i)) := by
    refine (hr.head.eq_true.and hr.tail.head.eq_true.not).congr ?_
    intro x
    rcases proj x with _ | (i | j) <;> simp [Code.projection]
  have right : D E (fun x => ∃ j, proj x = some (.inr j)) := by
    refine hr.tail.head.eq_true.congr ?_
    intro x
    rcases proj x with _ | (i | j) <;> simp [Code.projection]
  refine Q.cases left ?_ (Q.cases (right.along Subtype.val) ?_ ?_)
  · refine Q.congr (QA.get hp (r := Subtype.val) (P.id _) (fun y => y.2.choose) ?_) ?_
    · exact (index.along Subtype.val).congr (fun y => congrArg projIndex y.2.choose_spec)
    · exact fun y => congrArg (Stitch.Tape.pickProjection (f y.1) (p y.1) (q y.1))
        y.2.choose_spec.symm
  · refine Q.congr (QA.get hq (r := Subtype.val ∘ Subtype.val) (P.id _) (fun y => y.2.choose) ?_) ?_
    · exact (index.along (Subtype.val ∘ Subtype.val)).congr (fun y => congrArg projIndex y.2.choose_spec)
    · exact fun y => congrArg (Stitch.Tape.pickProjection (f y.1.1) (p y.1.1) (q y.1.1))
        y.2.choose_spec.symm
  · refine (hf.along (Subtype.val ∘ Subtype.val)).congr ?_
    intro y
    rcases h : proj y.1.1 with _ | (i | j)
    · rfl
    · exact (y.1.2 ⟨i,h⟩).elim
    · exact (y.2 ⟨j,h⟩).elim

#print axioms Q.pickProjection
end Stitch.Tape
