import Numeric.Sound
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Stitch.Packed
open IntCert
abbrev Vec := Fin 11 → Fin 3 → Int
def B : Nat := 2^128
def H : Nat := 2^127
def N : Nat := (B^33 - 1)/(B-1)
def mask : Nat := N*H
def small : Nat := N*(2^45-1)
def ok (x : Nat) : Bool := (x &&& small) == x
def read (x : Nat) (i : Fin 11) (k : Fin 3) : Int := ((x / B^(3*i.val+k.val) % B : Nat) : Int)
def enc (x : Vec) : Int := ∑ i : Fin 11, ∑ k : Fin 3, x i k * (B:Int)^(3*i.val+k.val)
def pos (x : Int) : Int :=
  let z := ((mask:Int) + x).toNat
  (((z &&& (((z &&& mask) >>> 127) * (H-1))) : Nat) : Int)
def total (x : Int) := x % ((B:Int)-1)
end Stitch.Packed