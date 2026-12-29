import Stitch.Endgame

namespace Stitch.Partition
noncomputable section

abbrev Seg := Fin 11
def knot (s : ℕ) : ℕ := ([0,960,1520,1664,1785,1900,2060,2284,2528,2720,2900,3060][s]?).getD 3060
def start (s : Seg) : ℕ := knot s.val * (Endgame.windows/3060)
def count (s : Seg) : ℕ := (knot (s.val+1)-knot s.val) * (Endgame.windows/3060)
def x (s : Seg) : ℝ := (knot s.val : ℝ)/3060
def h (s : Seg) : ℝ := ((knot (s.val+1):ℝ)-knot s.val)/3060
def fast (s : Seg) : Bool := decide (s.val < 4)
def localT (s : Seg) (i : ℕ) : ℝ := (i:ℝ)/count s
structure Mass where
  l : Seg → ℝ
  u : Seg → ℝ
def Mass.prior (d : Mass) (s : Seg) := ∑ j : Seg, if j.val < s.val then d.l j + d.u j else 0
def Mass.total (d : Mass) := ∑ j : Seg, (d.l j + d.u j)
def Mass.nn (d : Mass) := ∀ s, 0 ≤ d.l s ∧ 0 ≤ d.u s
def Mass.cum (d : Mass) (s : Seg) (i : ℕ) := d.prior s + 2*d.l s*localT s i + (d.u s-d.l s)*(localT s i)^2

end
end Stitch.Partition

