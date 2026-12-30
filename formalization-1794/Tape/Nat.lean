import Tape.NatConvert
import Tape.NatMul
import Tape.NatGcd

/-!
# Polynomial-time binary natural arithmetic

Use `B E n` for a canonical binary output. The bit length is available as a
unary loop counter through `B.size`. Conversion to unary for the full number
requires a separate numerical bound in `B.unary`.

* `Tape.NatCore` normalizes numerals and iterates size-bounded registers.
* `Tape.NatAdd` and `Tape.NatCmp` give carrying, borrowing and comparisons.
* `Tape.NatMul`, `Tape.NatDiv` and `Tape.NatGcd` give multiplication, long
  division and Euclid's algorithm.
* `Tape.NatConvert` relates binary and unary computations.
-/
