import Uniform.Input
import Uniform.Fan

/-! One context for the entire disjoint union of matrix sizes. Its two
template registers contain the dimensions. The payoff data are available
only to the circuit at evaluation time. -/
namespace Stitch.Uniform
open Fixed

structure Instance where
  m : ℕ
  n : ℕ
  hm : NeZero m
  hn : NeZero n
  g : Bit.GamePair (Fin m) (Fin n)

attribute [instance] Instance.hm Instance.hn

namespace Instance

def env : Ctx Instance where
  k := 2
  val x := Fin.cons x.n (fun _ : Fin 1 => x.m)
  input x := (Bit.decode (canonical x.g)).atSlot

theorem rows : Num env m := ⟨.var (1 : Fin 2),fun _ => rfl⟩
theorem cols : Num env n := ⟨.var (0 : Fin 2),fun _ => rfl⟩

noncomputable def A (x : Instance) (i : Fin x.m) (j : Fin x.n) : ℝ := x.g.1 i j
noncomputable def B (x : Instance) (i : Fin x.m) (j : Fin x.n) : ℝ := x.g.2 i j

theorem left : Mat env m n A := by
  intro Y D f s i j hi hj
  apply (Rep.atom ((hi.mul (cols.along s)).add hj)).congr
  intro y
  rw [s.input]
  exact lookupA (f y).g (i y) (j y)

theorem right : Mat env m n B := by
  intro Y D f s i j hi hj
  apply (Rep.atom (((rows.mul cols).along s).add ((hi.mul (cols.along s)).add hj))).congr
  intro y
  rw [s.input]
  exact lookupB (f y).g (i y) (j y)

theorem boxes (x : Instance) (h : Normalized x.g) : Game.Box x.A ∧ Game.Box x.B := by
  constructor
  · intro i j
    unfold A
    exact_mod_cast h.1 i j
  · intro i j
    unfold B
    exact_mod_cast h.2 i j

end Instance
end Stitch.Uniform
