import Packed.FastRaw
import Packed.FastPoints
import Packed.FastWeights

namespace Stitch.Packed.Fast
open IntCert

def testControl (u : Cover.Box) (g : Array Int) (j d : Cost) (l : Six)
    (k : Control) : Bool :=
  match quickBlossom u k with
  | none => false
  | some p => l.valid && param p &&
    initial p u.z1 (dMass g) + line p (rows u) j d l < threshold

def test (u : Cover.Box) (g : Array Int) (m : List Six) : Bool :=
  let j := quickCost g true
  let d := quickCost g false
  validMass g && constraints (rows u) && nn j && nn d &&
    (controls u).zipIdx.all fun (k,r) => testControl u g j d (m[r]?.getD default) k

def Checked (u : Cover.Box) : Prop :=
  ∃ g m, test u g m = true

theorem accepted (u : Cover.Box) (g : Array Int) (m : List Six) (h : test u g m = true) :
    Checked u := ⟨g,m,h⟩

end Stitch.Packed.Fast
