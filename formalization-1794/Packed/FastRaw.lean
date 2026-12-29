import Numeric.Sound

/-! Fast natural-number evaluation of the 33 time lanes. The support
and slack calculations are proved equivalent in Packed.FastFormula.
A nonnegative width guard is checked before any unsigned conversion. -/
namespace Stitch.Packed.Fast
open IntCert

structure Six where
  l0 : Nat
  l1 : Nat
  l2 : Nat
  l3 : Nat
  l4 : Nat
  l5 : Nat
  deriving Inhabited

def B : Nat := 2^128
def H : Nat := 2^127
def N : Nat := (B^33 - 1)/(B-1)
def mask : Nat := N*H
def small : Nat := N*(2^45-1)
def ok (x : Nat) : Bool := (x &&& small) == x
def Six.valid (m : Six) := ok m.l0 && ok m.l1 && ok m.l2 && ok m.l3 && ok m.l4 && ok m.l5
def Six.raw (m : Six) : Dual := ⟨m.l0,m.l1,m.l2,m.l3,m.l4,m.l5⟩

def beat (x y : Nat) :=
  let z := mask+x-y
  z &&& (((z &&& mask) >>> 127) * (H-1))

def line (p : Param) (s : Rows) (j d : Cost) (l : Six) : Int :=
  let a := l.l0 * 1000000000000
  let b := l.l1 * 1000000000000
  let c := l.l2 * 1000000000000
  let e := l.l3 * 1000000000000
  let f := l.l4 * 1000000000000
  let g := l.l5 * 1000000000000
  let x := beat (12000000000000*j.w.toNat + p.c.toNat*j.U.toNat)
                (p.m.toNat*j.S.toNat + a + l.l2*s.Z.toNat)
  let y := beat (p.am.toNat*j.J.toNat + p.ac.toNat*j.U.toNat)
                (p.am.toNat*j.S.toNat + p.ac.toNat*j.F.toNat + l.l0*s.B.toNat + c)
  let x' := beat a (p.c.toNat*j.U.toNat + f + l.l3*s.Z.toNat)
  let y' := beat (p.ac.toNat*j.F.toNat) (p.ac.toNat*j.U.toNat + e + f)
  let u := beat (12000000000000*d.w.toNat + p.c.toNat*d.U.toNat)
                (p.m.toNat*d.S.toNat + b)
  let v := beat (p.am.toNat*d.J.toNat + p.ac.toNat*d.U.toNat + c)
                (p.am.toNat*d.S.toNat + p.ac.toNat*d.F.toNat + l.l1*s.B.toNat)
  let u' := beat b (p.c.toNat*d.U.toNat + g)
  let v' := beat (p.ac.toNat*d.F.toNat + e) (p.ac.toNat*d.U.toNat + g)
  let r := (l.l0+l.l1)*s.bp.toNat + (l.l2+l.l3)*s.zp.toNat + (l.l4+l.l5)*s.cap.toNat
  ((r + (x+y+x'+y'+u+v+u'+v')) % (B-1) : Nat)

def small5 (a b c d e : Int) := decide (0 ≤ a ∧ a ≤ 10^15 ∧ 0 ≤ b ∧ b ≤ 10^15 ∧
  0 ≤ c ∧ c ≤ 10^15 ∧ 0 ≤ d ∧ d ≤ 10^15 ∧ 0 ≤ e ∧ e ≤ 10^15)

def param (p : Param) := small5 p.a p.m p.c p.am p.ac
def constraints (s : Rows) := small5 s.B s.Z s.bp s.zp s.cap
def nn (c : Cost) := decide (0 ≤ c.w ∧ 0 ≤ c.S ∧ 0 ≤ c.U ∧ 0 ≤ c.J ∧ 0 ≤ c.F)
end Stitch.Packed.Fast
