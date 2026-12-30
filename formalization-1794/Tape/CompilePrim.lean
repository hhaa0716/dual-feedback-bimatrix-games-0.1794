import Tape.CompileCore
import Tape.CompileDrain

/-! The four primitive word operations use only the active stack. -/

namespace Stitch.Tape
open Uniform Function

theorem implements_ident : Implements .ident := by
  refine ⟨0, 2, ?_⟩
  intro K _ i _ _
  refine ⟨.skip, ?_⟩
  intro x y n h s hs _
  obtain ⟨k,hk,hi⟩ := instruction h
  unfold Instruction at hi
  obtain ⟨rfl,rfl⟩ := hi
  rw [← hs, update_eq_self]
  exact Runs.skip.up (by omega)

theorem implements_nil : Implements .nil := by
  refine ⟨0, 2, ?_⟩
  intro K _ i _ _
  obtain ⟨c,hc⟩ := eraseStack i
  refine ⟨c, ?_⟩
  intro x y n h s hs _
  obtain ⟨k,hk,hi⟩ := instruction h
  unfold Instruction at hi
  obtain ⟨rfl,rfl⟩ := hi
  exact (hc s).up (by rw [hs]; omega)

theorem implements_pop : Implements .pop := by
  refine ⟨0, 2, ?_⟩
  intro K _ i _ _
  refine ⟨.pop i, ?_⟩
  intro x y n h s hs _
  obtain ⟨k,hk,hi⟩ := instruction h
  unfold Instruction at hi
  obtain ⟨rfl,rfl⟩ := hi
  rw [← hs]
  exact Runs.pop.up (by omega)

theorem implements_push (b : Bool) : Implements (.push b) := by
  refine ⟨0, 2, ?_⟩
  intro K _ i _ _
  refine ⟨.push i b, ?_⟩
  intro x y n h s hs _
  obtain ⟨k,hk,hi⟩ := instruction h
  unfold Instruction at hi
  obtain ⟨rfl,rfl⟩ := hi
  rw [← hs]
  exact Runs.push.up (by omega)

#print axioms implements_ident
#print axioms implements_nil
#print axioms implements_pop
#print axioms implements_push
end Stitch.Tape
