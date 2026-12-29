import Numeric.Sound

namespace Stitch.IntCert.Native

open Stitch.Cover (Box leaves)

/-- Hexadecimal bytes with two letters "zz" for a run of six zero bytes.
This function only provides candidates to the ordinary checker. -/
def unpack (s : String) : ByteArray := Id.run do
  let a := s.toUTF8
  if a.size % 2 != 0 then return ByteArray.empty
  let mut bs := ByteArray.emptyWithCapacity a.size
  for i in [0:a.size/2] do
    let x := a[2*i]?.getD 0
    let y := a[2*i+1]?.getD 0
    if x == 122 && y == 122 then
      for _ in [0:6] do bs := bs.push 0
    else
      let digit (c : UInt8) := (48 ≤ c && c ≤ 57) || (97 ≤ c && c ≤ 102)
      if !digit x || !digit y then return ByteArray.empty
      let h (c : UInt8) := if c < 97 then c - 48 else c - 87
      bs := bs.push (h x * 16 + h y)
  return bs

def frames (boxes : List Box) (s : String) : List ByteArray := Id.run do
  let bs := unpack s
  let mut ds := []
  let mut off := 0
  for u in boxes do
    let limit := off + 6 * wordCount u
    ds := bs.extract off limit :: ds
    off := limit
  return if off == bs.size then ds.reverse else []

def slice (i j : Nat) := (leaves.drop i).take (j - i)

def Passed (i j : Nat) : Prop :=
  ∀ u ∈ slice i j, ∃ d vs, checkFrame u d = some vs

def test (i j : Nat) (s : String) : Bool :=
  verifyList (slice i j) (frames (slice i j) s)

theorem passed {i j : Nat} (s : String) (h : test i j s = true) : Passed i j := by
  intro u hu
  obtain ⟨d, _, vs, hd⟩ := verifyList_mem (us := slice i j) (ds := frames (slice i j) s) h hu
  exact ⟨d, vs, hd⟩

theorem join {i j k : Nat} (l : Passed i j) (r : Passed j k)
    (h : i ≤ j ∧ j ≤ k) : Passed i k := by
  intro u hu
  unfold slice at hu
  rw [show k - i = (j - i) + (k - j) by omega, List.take_add, List.drop_drop,
      show i + (j - i) = j by omega] at hu
  exact (List.mem_append.mp hu).elim (l u) (r u)

theorem complete {k : Nat} (h : Passed 0 k) (all : leaves.length = k) : VerifiedCover := by
  intro u hu
  apply h u
  rw [slice, Nat.sub_zero, List.drop_zero, ← all, List.take_length]
  exact hu

#print axioms complete
#print axioms passed
#print axioms join

end Stitch.IntCert.Native

