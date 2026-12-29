import Numeric.Check

/-!
Packed format. Byte values are promoted to Nat before any computation.
Each word is a nonnegative integer encoded in six bytes, little endian.
-/
namespace Stitch.IntCert

open Stitch.Cover (Box)

@[inline]
def byte (data : ByteArray) (i : Nat) : Nat :=
  (data[i]?.getD 0).toNat

def word (data : ByteArray) (n : Nat) : Int :=
  let i := 6*n
  Int.ofNat (byte data i +
    256*(byte data (i+1) +
    256*(byte data (i+2) +
    256*(byte data (i+3) +
    256*(byte data (i+4) +
    256*byte data (i+5))))))

def endpoints (u : Box) : List Int :=
  [u.a0, u.a1, u.b0, u.b1, u.z0, u.z1]

def wordCount (u : Box) : Nat := 6 + 44 + (controls u).length*33*6

def readDual (data : ByteArray) (r t : Nat) : Dual :=
  let i := 50 + 6*(33*r+t)
  ⟨word data i, word data (i+1), word data (i+2),
   word data (i+3), word data (i+4), word data (i+5)⟩

def readMass (data : ByteArray) : Array Int :=
  Array.ofFn fun i : Fin 44 => word data (6+i.val)

/-- Check the frame length against the required branches. A missing word
cannot be silently interpreted as zero. Check all six endpoints against the
box from the independently constructed covering tree. -/
def checkFrame (u : Box) (data : ByteArray) : Option (List (Control × Int)) := do
  guard (data.size == 6*wordCount u)
  guard ((List.range 6).map (word data) == endpoints u)
  checkLeaf u (readMass data) (readDual data)

end Stitch.IntCert
