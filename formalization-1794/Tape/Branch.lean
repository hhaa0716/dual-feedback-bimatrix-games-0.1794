import Tape.Small

/-!
Branching on a computed bit. Each branch needs a program only on its
own subtype of inputs. This permits intermediate operations that are
defined only after the corresponding test has succeeded.
-/
namespace Stitch.Tape

variable {X : Type} {E f g : X → W} {c d : X → Prop} {b : X → Bool}

theorem D.toBP (h : D E c) : BP E (fun x => truth (c x)) := h

theorem BP.eq_true (h : BP E b) : D E (fun x => b x = true) := by
  apply P.congr h
  intro x
  cases hb : b x <;> simp [truth,hb]

private theorem P.readBit (h : P E f) (v : Option Bool → Bool) :
    BP E (fun x => v (f x).head?) := by
  refine h.comp (P.test (v := v) ?_ ?_)
  · exact (P.const [true]).congr (fun y => congrArg (fun a => [a]) y.2.symm)
  · exact (P.const [false]).congr (fun y => congrArg (fun a => [a]) y.2.symm)

theorem P.empty (h : P E f) : D E (fun x => f x = []) := by
  apply D.congr (h.readBit Option.isNone).eq_true
  intro x
  cases f x <;> simp

theorem P.head (h : P E f) : BP E (fun x => (f x).head?.getD false) :=
  h.readBit (fun a => a.getD false)

/-- Pairing the singleton and the input puts the test bit directly
behind a single framing bit. Dropping two more bits after the test
recovers the original input in either branch. -/
theorem P.cases (h : D E c)
    (yes : P (fun y : {x // c x} => E y.1) (fun y => f y.1))
    (no : P (fun y : {x // ¬ c x} => E y.1) (fun y => f y.1)) : P E f := by
  have gate : P E (fun x => truth (c x) :: false :: E x) :=
    (P.fork h (P.id E)).tail
  refine gate.comp (P.test (v := fun a => a.getD false) ?_ ?_)
  · exact (P.id _).tail.tail.comp
      (yes.along (fun y : {x // truth (c x) = true} => ⟨y.1,truth_true.mp y.2⟩))
  · exact (P.id _).tail.tail.comp
      (no.along (fun y : {x // truth (c x) = false} => ⟨y.1,truth_false.mp y.2⟩))

theorem BP.cons (h : BP E b) (k : P E f) : P E (fun x => b x :: f x) := by
  refine P.cases h.eq_true ?_ ?_
  · exact ((k.along Subtype.val).push true).congr (fun y => by rw [y.2])
  · exact ((k.along Subtype.val).push false).congr (fun y => by
      rw [Bool.eq_false_iff.mpr y.2])

theorem D.ite [∀ x, Decidable (c x)] (h : D E c) (a : P E f) (b : P E g) :
    P E (fun x => if c x then f x else g x) :=
  P.cases h
    ((a.along Subtype.val).congr (fun y => (if_pos y.2).symm))
    ((b.along Subtype.val).congr (fun y => (if_neg y.2).symm))

theorem P.ite [∀ x, Decidable (c x)] (h : D E c) (a : P E f) (b : P E g) :
    P E (fun x => if c x then f x else g x) := h.ite a b

theorem BP.cases {u : X → Bool} (h : D E c)
    (yes : BP (fun y : {x // c x} => E y.1) (fun y => u y.1))
    (no : BP (fun y : {x // ¬ c x} => E y.1) (fun y => u y.1)) : BP E u :=
  P.cases h yes no

theorem BP.ite {u v : X → Bool} [∀ x, Decidable (c x)] (h : D E c)
    (a : BP E u) (b : BP E v) : BP E (fun x => if c x then u x else v x) :=
  BP.cases h
    ((BP.along a Subtype.val).congr (fun y => (if_pos y.2).symm))
    ((BP.along b Subtype.val).congr (fun y => (if_neg y.2).symm))

theorem D.cases {u : X → Prop} (h : D E c)
    (yes : D (fun y : {x // c x} => E y.1) (fun y => u y.1))
    (no : D (fun y : {x // ¬ c x} => E y.1) (fun y => u y.1)) : D E u :=
  P.cases h yes no

theorem D.choose {u v : X → Prop} [∀ x, Decidable (c x)] (h : D E c)
    (a : D E u) (b : D E v) : D E (fun x => if c x then u x else v x) :=
  D.cases h
    ((D.along a Subtype.val).congr (fun y => iff_of_eq (if_pos y.2).symm))
    ((D.along b Subtype.val).congr (fun y => iff_of_eq (if_neg y.2).symm))

theorem U.cases {u : X → ℕ} (h : D E c)
    (yes : U (fun y : {x // c x} => E y.1) (fun y => u y.1))
    (no : U (fun y : {x // ¬ c x} => E y.1) (fun y => u y.1)) : U E u :=
  P.cases h yes no

theorem U.ite {u v : X → ℕ} [∀ x, Decidable (c x)] (h : D E c)
    (a : U E u) (b : U E v) : U E (fun x => if c x then u x else v x) :=
  U.cases h
    ((U.along a Subtype.val).congr (fun y => (if_pos y.2).symm))
    ((U.along b Subtype.val).congr (fun y => (if_neg y.2).symm))

theorem B.cases {u : X → ℕ} (h : D E c)
    (yes : B (fun y : {x // c x} => E y.1) (fun y => u y.1))
    (no : B (fun y : {x // ¬ c x} => E y.1) (fun y => u y.1)) : B E u :=
  P.cases h yes no

theorem B.ite {u v : X → ℕ} [∀ x, Decidable (c x)] (h : D E c)
    (a : B E u) (b : B E v) : B E (fun x => if c x then u x else v x) :=
  B.cases h
    ((B.along a Subtype.val).congr (fun y => (if_pos y.2).symm))
    ((B.along b Subtype.val).congr (fun y => (if_neg y.2).symm))

theorem Z.cases {u : X → ℤ} (h : D E c)
    (yes : Z (fun y : {x // c x} => E y.1) (fun y => u y.1))
    (no : Z (fun y : {x // ¬ c x} => E y.1) (fun y => u y.1)) : Z E u :=
  ⟨B.cases h yes.1 no.1, D.cases h yes.2 no.2⟩

theorem Z.ite {u v : X → ℤ} [∀ x, Decidable (c x)] (h : D E c)
    (a : Z E u) (b : Z E v) : Z E (fun x => if c x then u x else v x) :=
  Z.cases h
    ((Z.along a Subtype.val).congr (fun y => (if_pos y.2).symm))
    ((Z.along b Subtype.val).congr (fun y => (if_neg y.2).symm))

theorem Q.cases {u : X → ℚ} (h : D E c)
    (yes : Q (fun y : {x // c x} => E y.1) (fun y => u y.1))
    (no : Q (fun y : {x // ¬ c x} => E y.1) (fun y => u y.1)) : Q E u :=
  ⟨Z.cases h yes.1 no.1, B.cases h yes.2 no.2⟩

theorem Q.ite {u v : X → ℚ} [∀ x, Decidable (c x)] (h : D E c)
    (a : Q E u) (b : Q E v) : Q E (fun x => if c x then u x else v x) :=
  Q.cases h
    ((Q.along a Subtype.val).congr (fun y => (if_pos y.2).symm))
    ((Q.along b Subtype.val).congr (fun y => (if_neg y.2).symm))

theorem D.not (h : D E c) : D E (fun x => ¬ c x) :=
  D.cases h
    ((D.const False).congr (fun y => by simp [y.2]))
    ((D.const True).congr (fun y => by simp [y.2]))

theorem D.and (h : D E c) (k : D E d) : D E (fun x => c x ∧ d x) :=
  D.cases h
    ((k.along Subtype.val).congr (fun y => by simp [y.2]))
    ((D.const False).congr (fun y => by simp [y.2]))

theorem D.or (h : D E c) (k : D E d) : D E (fun x => c x ∨ d x) :=
  D.cases h
    ((D.const True).congr (fun y => by simp [y.2]))
    ((k.along Subtype.val).congr (fun y => by simp [y.2]))

#print axioms P.cases
#print axioms Q.ite
#print axioms BP.cons

end Stitch.Tape
