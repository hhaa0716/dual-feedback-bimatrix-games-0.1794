import Packed.Compute
import Packed.Bounds

/-! One pure Boolean check per leaf. Multipliers are stored as six packed
naturals per slope control. Every time coefficient is computed from the
same mass vector using the original integer kernel. -/
namespace Stitch.Packed
open IntCert

def testLine (u : Cover.Box) (g : Array Int) (j d : Cost) (l : Words)
    (k : Control) : Bool :=
  match blossom u k with
  | none => false
  | some p => l.valid && goodParam p &&
    initial p u.z1 (dMass g) + line p (rows u) j d l < threshold

def test (u : Cover.Box) (g : Array Int) (m : List Words) : Bool :=
  let j := (kernel g).map Prod.fst
  let d := (kernel g).map Prod.snd
  validMass g && goodRows (rows u) && j.all goodCost && d.all goodCost &&
    (controls u).zipIdx.all fun (k,r) =>
      testLine u g (weave j) (weave d) (m[r]?.getD default) k

end Stitch.Packed
