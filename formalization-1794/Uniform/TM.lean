import Mathlib.Computability.TuringMachine.Computable

/-! A finite collection of binary stacks. Every test and every primitive
operation costs one TM2 transition. Sequencing is a static label connection.
A successful run may be weakened to any larger budget. -/
namespace Stitch.Uniform

abbrev Store (K : Type) := K → List Bool

inductive Cmd (K : Type) where
  | skip
  | push (k : K) (b : Bool)
  | pop (k : K)
  | seq (p q : Cmd K)
  | cond (k : K) (f : Option Bool → Bool) (p q : Cmd K)
  | loop (k : K) (p : Cmd K)

variable {K : Type} [DecidableEq K]

inductive Runs : Cmd K → Store K → Store K → ℕ → Prop where
  | skip {s} : Runs .skip s s 1
  | push {s : Store K} {k b} : Runs (.push k b) s (Function.update s k (b :: s k)) 1
  | pop {s : Store K} {k} : Runs (.pop k) s (Function.update s k (s k).tail) 1
  | seq {p q s t u n m} (a : Runs p s t n) (b : Runs q t u m) :
      Runs (.seq p q) s u (n+m)
  | yes {s : Store K} {k} {f : Option Bool → Bool} {p q t n}
      (h : f (s k).head? = true) (a : Runs p s t n) : Runs (.cond k f p q) s t (1+n)
  | no {s : Store K} {k} {f : Option Bool → Bool} {p q t n}
      (h : f (s k).head? = false) (a : Runs q s t n) : Runs (.cond k f p q) s t (1+n)
  | done {s : Store K} {k p} (h : s k = []) : Runs (.loop k p) s s 1
  | more {s : Store K} {k p t u n m} (h : s k ≠ []) (a : Runs p s t n)
      (b : Runs (.loop k p) t u m) : Runs (.loop k p) s u (1+n+m)
  | up {p s t n m} (a : Runs p s t n) (le : n ≤ m) : Runs p s t m

/-- A single designated stack holds the word and all other stacks are empty. -/
def isolated (k : K) (w : List Bool) : Store K := fun i => if i = k then w else []

end Stitch.Uniform
