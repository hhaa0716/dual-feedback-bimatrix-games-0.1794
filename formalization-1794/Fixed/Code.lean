import OracleCost.ApproximateEncodedOracle
import Mathlib.Data.Nat.Size
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A first-order formula tree. Arity is explicit, and input slots and
all positions in a matrix instruction are natural or finite indices.
There are no real constants or external LP instructions. -/
namespace Stitch.Fixed
open Feedback.ApproximateEncodedOracle

inductive Code where
  | atom (i : ℕ)
  | lit (q : ℚ)
  | add (a b : Code)
  | sub (a b : Code)
  | mul (a b : Code)
  | div (a b : Code)
  | branch (a b c d : Code)
  | total (n : ℕ) (args : Fin n → Code)
  | best (n : ℕ) [NeZero n] (seed : Fin n) (args : Fin n → Code)
  | lp (m n : ℕ) [NeZero m] [NeZero n] (p : Option (Fin m ⊕ Fin n))
      (args : Fin m → Fin n → Code)

namespace Code

def gate {m n : ℕ} [NeZero m] [NeZero n] (p : Option (Fin m ⊕ Fin n))
    (A : Fin m → Fin n → ℚ) : ℚ :=
  let out := (solve (fun i j => max (-1) (min 1 (A i j))) (10^25)).value
  match p with
  | none => if rat out.upper ≤ 897/5000 then 0 else 1
  | some (.inl i) => rat (out.rowNumerators[i], out.rowDen)
  | some (.inr j) => rat (out.colNumerators[j], out.colDen)

def eval (c : Code) (a : ℕ → ℚ) : ℚ :=
  match c with
  | .atom i => a i
  | .lit q => q
  | .add u v => u.eval a + v.eval a
  | .sub u v => u.eval a - v.eval a
  | .mul u v => u.eval a * v.eval a
  | .div u v => u.eval a / v.eval a
  | .branch u v w z => if u.eval a ≤ v.eval a then w.eval a else z.eval a
  | .total _ f => ∑ i, (f i).eval a
  | @Code.best _ _ _ f => Finset.univ.sup' Finset.univ_nonempty fun i => (f i).eval a
  | @Code.lp _ _ _ _ p f => gate p fun i j => (f i j).eval a

/-- A space charge in bits. Opcode fields use four bits, indices and
arities use unary with a terminator, and literals have a sign followed
by the two binary magnitudes prefixed by their unary lengths. The matrix
gate reserves room for a projection tag and a unary position. -/
def size (c : Code) : ℕ :=
  match c with
  | .atom i => 5+i
  | .lit q => 7+2*(q.num.natAbs.size+q.den.size)
  | .add u v => 4+u.size+v.size
  | .sub u v => 4+u.size+v.size
  | .mul u v => 4+u.size+v.size
  | .div u v => 4+u.size+v.size
  | .branch u v w z => 4+u.size+v.size+w.size+z.size
  | .total n f => 5+n+(∑ i, (f i).size)
  | @Code.best n _ _ f => 6+2*n+(∑ i, (f i).size)
  | @Code.lp m n _ _ _ f => 9+2*(m+n)+(∑ i, ∑ j, (f i j).size)

end Code
end Stitch.Fixed
