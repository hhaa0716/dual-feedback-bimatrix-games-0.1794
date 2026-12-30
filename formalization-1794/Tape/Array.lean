import Tape.Small

namespace Stitch.Tape
variable {X Y : Type} {E : X → W} {F : Y → W} {n : X → ℕ}

abbrev idxEnv (E : X → W) (n : X → ℕ) (y : Step n) := pair (E y.1) (ones y.2.val)

theorem P.base (E : X → W) (n : X → ℕ) : P (idxEnv E n) (fun y => E y.1) :=
  P.fst (g := fun y => ones y.2.val) (P.id _)

theorem U.index (E : X → W) (n : X → ℕ) : U (idxEnv E n) (fun y => y.2.val) :=
  P.snd (f := fun y => E y.1) (P.id _)

abbrev Arr (E : X → W) (n : X → ℕ) (a : ∀ x, Fin (n x) → W) :=
  P (idxEnv E n) (fun y => a y.1 y.2)

theorem Arr.get {a : ∀ x, Fin (n x) → W} (h : Arr E n a) {r : Y → X}
    (sub : P F (fun y => E (r y))) (i : ∀ y, Fin (n (r y)))
    (hi : U F (fun y => (i y).val)) : P F (fun y => a (r y) (i y)) := by
  let g := fun y => (⟨r y,i y⟩ : Step n)
  exact P.comp (sub.fork hi) (P.along h g)

abbrev ZA (E : X → W) (n : X → ℕ) (a : ∀ x, Fin (n x) → ℤ) :=
  Z (idxEnv E n) (fun y => a y.1 y.2)

theorem ZA.get {a : ∀ x, Fin (n x) → ℤ} (h : ZA E n a) {r : Y → X}
    (sub : P F (fun y => E (r y))) (i : ∀ y, Fin (n (r y)))
    (hi : U F (fun y => (i y).val)) : Z F (fun y => a (r y) (i y)) := by
  let g := fun y => (⟨r y,i y⟩ : Step n)
  exact Z.comp (Z.along h g) (sub.fork hi)

abbrev QA (E : X → W) (n : X → ℕ) (a : ∀ x, Fin (n x) → ℚ) :=
  Q (idxEnv E n) (fun y => a y.1 y.2)

theorem QA.get {a : ∀ x, Fin (n x) → ℚ} (h : QA E n a) {r : Y → X}
    (sub : P F (fun y => E (r y))) (i : ∀ y, Fin (n (r y)))
    (hi : U F (fun y => (i y).val)) : Q F (fun y => a (r y) (i y)) := by
  let g := fun y => (⟨r y,i y⟩ : Step n)
  exact Q.comp (Q.along h g) (sub.fork hi)

abbrev UA (E : X → W) (n : X → ℕ) (a : ∀ x, Fin (n x) → ℕ) :=
  U (idxEnv E n) (fun y => a y.1 y.2)

theorem UA.get {a : ∀ x, Fin (n x) → ℕ} (h : UA E n a) {r : Y → X}
    (sub : P F (fun y => E (r y))) (i : ∀ y, Fin (n (r y)))
    (hi : U F (fun y => (i y).val)) : U F (fun y => a (r y) (i y)) := by
  let g := fun y => (⟨r y,i y⟩ : Step n)
  exact U.comp (U.along h g) (sub.fork hi)

def MA (E : X → W) (m n : X → ℕ) (a : ∀ x, Fin (m x) → Fin (n x) → ℚ) : Prop :=
  ∀ {Y : Type} {F : Y → W} {r : Y → X}, P F (fun y => E (r y)) →
    ∀ (i : ∀ y, Fin (m (r y))) (j : ∀ y, Fin (n (r y))),
    U F (fun y => (i y).val) → U F (fun y => (j y).val) →
    Q F (fun y => a (r y) (i y) (j y))

end Stitch.Tape
