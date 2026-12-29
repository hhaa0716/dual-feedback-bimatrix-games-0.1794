import Numeric.Decode

namespace Stitch.IntCert

open Stitch.Cover (Box leaves)

def tightBox : Box := ⟨10500000,10800000,15000000,15500000,12000000,12200000⟩

def showBox (u : Box) : String :=
  String.intercalate " " ((endpoints u).map toString)

def writeBoxes (path : String) : IO Unit := IO.FS.withFile path .write fun h => do
  for u in leaves do h.putStrLn (showBox u)
  h.flush
  IO.println s!"Cover.leaves {leaves.length}"

abbrev Result := Option (List (Control × Int))

structure Stats where
  count : Nat := 0
  slopes : Nat := 0
  worst : Int := -20*UNIT
  box : Box := tightBox
  key : Control := ⟨.affine,0,0⟩

def collect (s : Stats) (q : Array (Box × Task Result)) : IO Stats := do
  let mut acc := s
  for (u, task) in q do
    let some vs := task.get |
      throw (IO.userError s!"Rejected leaf {acc.count+1}, box {showBox u}")
    for (key,v) in vs do
      if v > acc.worst then acc := { acc with worst := v, box := u, key := key }
    acc := { acc with count := acc.count+1, slopes := acc.slopes+vs.length }
  return acc

/-- The pending task queue is bounded. Results are consumed in leaf order. -/
def runCheck (path : String) (boxes : List Box) : IO Unit := do
  let stats ← IO.FS.withFile path .read fun h => do
    let mut acc : Stats := {}
    let mut pending := #[]
    for u in boxes do
      let header ← h.read 2
      if header.size != 2 then throw (IO.userError s!"Missing frame for {showBox u}")
      let n := byte header 0 + 256*byte header 1
      let data ← h.read (6*n).toUSize
      if data.size != 6*n then throw (IO.userError s!"Truncated frame for {showBox u}")
      pending := pending.push (u, Task.spawn fun _ => checkFrame u data)
      if pending.size == 128 then
        acc ← collect acc pending
        pending := #[]
        if acc.count % 8192 == 0 then
          IO.println s!"Verified {acc.count} leaves"
          (← IO.getStdout).flush
    if (← h.read 1).size != 0 then throw (IO.userError "Trailing frame or data")
    collect acc pending
  if stats.count == 0 || stats.count != boxes.length then throw (IO.userError "Leaf count")
  IO.println s!"Accepted leaves {stats.count}"
  IO.println s!"Active branches {stats.slopes/12}"
  IO.println s!"Slope controls {stats.slopes}"
  IO.println s!"Support bounds {33*stats.slopes}"
  IO.println s!"Worst upper bound {stats.worst}/{3*UNIT}"
  IO.println s!"Tightest box {showBox stats.box}"
  IO.println s!"Tightest slope control {repr stats.key}"
  IO.println s!"Every numerator strictly below {threshold}"
  IO.println "PASS"

end Stitch.IntCert

open Stitch.IntCert in
def main (args : List String) : IO Unit := do
  match args with
  | ["--leaves", path] => writeBoxes path
  | ["--tight", path] => runCheck path [tightBox]
  | ["--full", path] => runCheck path Stitch.Cover.leaves
  | _ => throw (IO.userError "Usage: check (--leaves file.txt | --tight file.bin | --full file.bin)")
