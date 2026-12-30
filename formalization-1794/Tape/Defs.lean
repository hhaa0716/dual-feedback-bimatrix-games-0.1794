import Tape.Core
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Size
import Mathlib.Data.Rat.Defs

namespace Stitch.Tape
def ones (k : ℕ) : W := List.replicate k true
open scoped Classical in
noncomputable def truth (p : Prop) := decide p
@[simp] theorem truth_true {p : Prop} : truth p = true ↔ p := by simp [truth]
@[simp] theorem truth_false {p : Prop} : truth p = false ↔ ¬p := by simp [truth]
variable {X : Type}
abbrev U (E : X → W) (n : X → ℕ) := P E (fun x => ones (n x))
abbrev B (E : X → W) (n : X → ℕ) := P E (fun x => (n x).bits)
abbrev BP (E : X → W) (b : X → Bool) := P E (fun x => [b x])
abbrev D (E : X → W) (c : X → Prop) := BP E (fun x => truth (c x))
def Z (E : X → W) (i : X → ℤ) := B E (fun x => (i x).natAbs) ∧ D E (fun x => i x < 0)
def Q (E : X → W) (q : X → ℚ) := Z E (fun x => (q x).num) ∧ B E (fun x => (q x).den)
abbrev Step (n : X → ℕ) := Σ x, Fin (n x)
def state (E : X → W) {n : X → ℕ} (s : X → ℕ → W) (y : Step n) : W :=
  pair (E y.1) (pair (ones y.2.val) (s y.1 y.2.val))
end Stitch.Tape
