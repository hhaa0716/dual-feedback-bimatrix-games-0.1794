import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.Polynomial.Eval.Defs

namespace Stitch.Uniform
abbrev State (k : ℕ) := Fin k → ℕ

inductive Expr (k : ℕ) where
  | const (n : ℕ)
  | var (i : Fin k)
  | add (a b : Expr k)
  | sub (a b : Expr k)
  | mul (a b : Expr k)

def Expr.eval {k : ℕ} (a : Expr k) (s : State k) : ℕ :=
  match a with
  | .const n => n
  | .var i => s i
  | .add u v => u.eval s + v.eval s
  | .sub u v => u.eval s - v.eval s
  | .mul u v => u.eval s * v.eval s

inductive Word : ℕ → Type where
  | const {k : ℕ} (b : List Bool) : Word k
  | append {k : ℕ} (u v : Word k) : Word k
  | loop {k : ℕ} (n : Expr k) (body : Word (k+1)) : Word k

def concat {n : ℕ} (f : Fin n → List Bool) : List Bool := (List.ofFn f).flatten

def Word.eval {k : ℕ} (w : Word k) (s : State k) : List Bool :=
  match w with
  | .const b => b
  | .append u v => u.eval s ++ v.eval s
  | .loop n body => concat fun i : Fin (n.eval s) => body.eval (Fin.cons i.val s)

end Stitch.Uniform
