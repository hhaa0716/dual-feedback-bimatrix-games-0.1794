import Numeric.Sound

/-! Coalesce repeated endpoint assignments in the twelve-term blossom. -/
namespace Stitch.Packed
open IntCert
namespace BlossomEval
def plus (p q : Param) : Param :=
  ⟨p.a+q.a, p.m+q.m, p.c+q.c, p.am+q.am, p.ac+q.ac⟩
def scale (n : Int) (p : Param) : Param :=
  ⟨n*p.a, n*p.m, n*p.c, n*p.am, n*p.ac⟩
def zero : Param := ⟨0,0,0,0,0⟩
def combine (p q : Option Param) : Option Param :=
  match p,q with | some x,some y => some (plus x y) | _,_ => none
def times (n : Int) (p : Option Param) : Option Param :=
  match p with | some x => some (scale n x) | _ => none

def point (c : Clip) (x y z b d : Int) : Param :=
  let a := x * (P/Q)
  let m := P - (match c with
    | .affine => raw y b
    | .low => 160*(P/1000)
    | .high => 405*(P/1000))
  let f := mulP m (mulP (min (z*(P/Q)+P/20) (13*P/10)) (base d))
  ⟨a,m,f,mulP a m,mulP a f⟩
def good (p : Param) : Bool :=
  0 < p.m && p.m < P && 0 ≤ p.c && p.c ≤ p.m
def term (c : Clip) (x y z b d : Int) : Option Param :=
  let p := point c x y z b d
  if good p then some p else none

def pair (j : Nat) (b d : Int) (f : Int → Int → Option Param) : Option Param :=
  match j with
  | 0 => times 2 (f b b)
  | 1 => combine (f d b) (f b d)
  | _ => times 2 (f d d)

def triple (i : Nat) (x y : Int) (f : Int → Int → Int → Option Param) :
    Option Param :=
  match i with
  | 0 => times 6 (f x x x)
  | 1 => times 2 (combine (f y x x) (combine (f x y x) (f x x y)))
  | 2 => times 2 (combine (f y y x) (combine (f y x y) (f x y y)))
  | _ => times 6 (f y y y)

def zeroTerm (u : Cover.Box) (k : Control) : Option Param :=
  triple k.i u.a0 u.a1 fun x y z => pair k.j u.b0 u.b1 (term k.clip x y z)

end BlossomEval

def quickBlossom (u : Cover.Box) (k : Control) : Option Param :=
  BlossomEval.zeroTerm u k

end Stitch.Packed
