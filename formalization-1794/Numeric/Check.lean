import Numeric.Formula
import Stitch.CoverList

/-!
Pure numerical checker. No file operations or fixed-size arithmetic in this
module. The only proposed numbers are the half-masses and the multipliers.
-/
namespace Stitch.IntCert

open Stitch.Cover (Box)

def knots : List (Int × Int) :=
  [(220,260), (450,205), (650,140), (800,115), (900,95), (1000,86),
   (1150,78), (1400,68), (1700,61), (2000,55), (2500,50), (3500,41), (4600,31)]

def validBox (u : Box) : Bool :=
  let axis (l h : Nat) := 2180000 ≤ l && l < h && h ≤ 46000000
  let cut (l h : Nat) (v : Int) := v ≤ (l:Int) || (h:Int) ≤ v
  axis u.a0 u.a1 && axis u.b0 u.b1 && axis u.z0 u.z1 &&
  cut u.a0 u.a1 12500000 && cut u.b0 u.b1 18000000 &&
  knots.all fun k => cut u.b0 u.b1 (k.1*(Q/1000))

def base (b : Int) : Int := Id.run do
  let mut lo := 220*(Q/1000)
  let mut y := 260
  if b ≤ lo then return 260*(P/1000)
  for (x', y') in knots.drop 1 do
    let hi := x'*(Q/1000)
    if b ≤ hi then return (P/1000)*((hi-b)*y + (b-lo)*y') / (hi-lo)
    lo := hi
    y := y'
  return 0 -- unreachable for validBox

def raw (a b : Int) : Int :=
  P/4 + 162*(a-Q)*(P/Q/1000) + 21*(min b (18*Q/10)-Q)*(P/Q/1000)

inductive Clip where
  | affine
  | low
  | high
  deriving Repr, DecidableEq

def active (u : Box) : Clip → Bool
  | .affine => raw u.a0 u.b0 ≤ 405*(P/1000) && 160*(P/1000) ≤ raw u.a1 u.b1
  | .low => raw u.a0 u.b0 ≤ 160*(P/1000)
  | .high => 405*(P/1000) ≤ raw u.a1 u.b1

structure Control where
  clip : Clip
  i : Nat
  j : Nat
  deriving Repr, DecidableEq

def controls (u : Box) : List Control :=
  ([Clip.affine, .low, .high].filter (active u)).flatMap fun clip =>
    [0,3,1,2].flatMap fun i => [0,2,1].map fun j => ⟨clip,i,j⟩

/-- All ordered assignments of the three roles for A. -/
def perms : List (Nat × Nat × Nat) :=
  [(0,1,2), (0,2,1), (1,0,2), (1,2,0), (2,0,1), (2,1,0)]

def mulP (a b : Int) : Int := a*b/P

def blossom (u : Box) (k : Control) : Option Param := do
  let A (i : Nat) : Int := if i < k.i then u.a1 else u.a0
  let B (j : Nat) : Int := if j < k.j then u.b1 else u.b0
  let mut p : Param := ⟨0,0,0,0,0⟩
  for (x,y,z) in perms do
    for o in [0,1] do
      let a := A x * (P/Q)
      let m := P - (match k.clip with
        | .affine => raw (A y) (B o)
        | .low => 160*(P/1000)
        | .high => 405*(P/1000))
      let at' := A z * (P/Q)
      let c := mulP m (mulP (min (at'+P/20) (13*P/10)) (base (B (1-o))))
      guard (0 < m && m < P && 0 ≤ c && c ≤ m)
      p := ⟨p.a+a, p.m+m, p.c+c, p.am+mulP a m, p.ac+mulP a c⟩
  return p

def times : List Int :=
  [0,960,1520,1664,1785,1900,2060,2284,2528,2720,2900,3060]

def segments : List (Int × Int) := times.zip (times.drop 1)

def validTimes : Bool :=
  segments.length == 11 && segments.all fun t => t.2-t.1 ≥ 115

def validMass (g : Array Int) : Bool :=
  g.size == 44 && g.all (fun m => 0 ≤ m) && g.toList.sum == D

def dMass (g : Array Int) : Int := (g.toList.drop 22).sum

/-- Segment beginning t, width h, cumulative mass p, endpoints l,u,
and Bernstein coefficient index o. -/
def cost (t h p l u : Int) (isJ : Bool) (o : Nat) : Cost :=
  let w := if o = 0 then 2*l else if o = 1 then l+u else 2*u
  let s := t*w + h*(p + if o = 0 then 0 else if o = 1 then 2*l else l+3*u)
  let j := if isJ then h*D else 0
  ⟨3060*w, s, if t < 1785 then s else 1785*w, j, if t < 1785 then j else 0⟩

def kernel (g : Array Int) : List (Cost × Cost) :=
  segments.zipIdx.flatMap fun ⟨(t,t'),i⟩ =>
    let make (k : Nat) (isJ : Bool) :=
      let left (n : Nat) := g[k+n]?.getD 0
      let right (n : Nat) := g[k+11+n]?.getD 0
      let p := ((List.range i).map fun n => left n + right n).sum
      cost t (t'-t) p (left i) (right i) isJ
    let j := make 0 true
    let d := make 22 false
    [0,1,2].map fun o => (j o, d o)

def rows (u : Box) : Rows := boxRows u.b0 u.b1 u.z0 u.z1

/-- Entry (r,t) contains the six multipliers for slope control r, time
control t. Slopes and time controls are always enumerated by the checker. -/
def checkLeaf (u : Box) (g : Array Int) (dual : Nat → Nat → Dual) :
    Option (List (Control × Int)) := do
  guard (validBox u && validTimes && validMass g)
  let cs := controls u
  guard (!cs.isEmpty)
  let k := (kernel g).zipIdx
  let s := rows u
  let dp := dMass g
  let result ← cs.zipIdx.mapM fun (key,r) => do
    let p ← blossom u key
    let v ← calcControl p s u.z1 dp (k.map fun ((j,d),t) => (j,d,dual r t))
    return (key,v)
  guard (result.any fun x => x.2 > -20*UNIT)
  return result

end Stitch.IntCert
