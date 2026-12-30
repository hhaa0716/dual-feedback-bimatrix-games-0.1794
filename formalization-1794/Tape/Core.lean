import Uniform.TM

namespace Stitch.Tape
abbrev W := List Bool
def pair (u v : W) : W := u.flatMap (fun b => [true,b]) ++ false :: v

inductive Prog where
  | ident
  | nil
  | push (b : Bool)
  | pop
  | fst
  | snd
  | fork (p q : Prog)
  | comp (p q : Prog)
  | test (f : Option Bool → Bool) (p q : Prog)
  | loop (p : Prog)

/-- The loop takes a pair of a word counting iterations and a state.
One step maps the state to its successor. -/
inductive Run : Prog → W → W → ℕ → Prop where
  | ident {x : W} : Run .ident x x (x.length + 1)
  | nil {x : W} : Run .nil x [] (x.length + 1)
  | push {x : W} {b} : Run (.push b) x (b :: x) (x.length + 2)
  | pop {x : W} : Run .pop x x.tail (x.length + 1)
  | fst {x y} : Run .fst (pair x y) x ((pair x y).length + 1)
  | snd {x y} : Run .snd (pair x y) y ((pair x y).length + 1)
  | fork {p q x y z n m} (a : Run p x y n) (b : Run q x z m) :
      Run (.fork p q) x (pair y z) (2*n+m+2)
  | comp {p q x y z n m} (a : Run p x y n) (b : Run q y z m) :
      Run (.comp p q) x z (n+m)
  | test {p q x y n} {f : Option Bool → Bool}
      (a : Run (if f x.head? then p else q) x y n) : Run (.test f p q) x y (n+1)
  | loop {p} {u : W} {s : ℕ → W} {n : ℕ}
      (h : ∀ i, i < u.length → Run p (s i) (s (i+1)) n) :
      Run (.loop p) (pair u (s 0)) (s u.length) ((pair u (s 0)).length + 1 + u.length*(n+1))
  | up {p x y n m} (a : Run p x y n) (h : n ≤ m) : Run p x y m

def P {X : Type} (E f : X → W) : Prop :=
  ∃ (p : Prog) (q : Polynomial ℕ), ∀ x, Run p (E x) (f x) (q.eval (E x).length)

def Small {X : Type} (E : X → W) (f : X → ℕ) : Prop :=
  ∃ q : Polynomial ℕ, ∀ x, f x ≤ q.eval (E x).length

end Stitch.Tape
