import Tape.Close
import Tape.Scalar
import Tape.Aggregate
import Tape.Matrix
import Tape.CompileMachine

/-!
A single reader at each fixed depth. The induction decreases depth only at
a child. The number of children, all matrix dimensions, and all coefficient
lengths remain variable. The solver uses the depth fixed by the 897/5000
construction, independently of the input game.
-/
namespace Stitch.Tape
open Stitch.Uniform Fixed Turing StateTransition

theorem reader (d : ℕ) : Reads d := by
  induction d with
  | zero => exact zero_ok
  | succ d ih =>
    apply read_by_tags
    intro k
    cases k with
    | atom => exact atom_ok _
    | lit => exact lit_ok _
    | add => exact add_ok ih
    | sub => exact sub_ok ih
    | mul => exact mul_ok ih
    | div => exact div_ok ih
    | branch => exact branch_ok ih
    | total => exact total_ok ih
    | best => exact best_ok ih
    | lp => exact lp_ok ih

/-- Discharges the machine premise in Uniform.Bridge. -/
theorem evaluator (d : ℕ) : Evaluator d := close (reader d)

theorem solver (cert : Endgame.StaticHyp Endgame.windows) : TapeSolver :=
  solver_of_evaluator cert evaluator

/-- The same deterministic transition table, timed in the individual
binary sizes of the entries. The input tape still uses the canonical
row-major bit stream. The output tape contains only the strategy bits. -/
def DenseSolver : Prop :=
  ∃ (f : Instance → List Bool) (K Q : Type) (_ : Fintype K) (_ : Fintype Q)
    (d : DecidableEq K) (i o : K) (q : Q) (δ : MultiTape.Table K Q)
    (P : Polynomial ℕ), ∀ x : Instance,
      Nonempty (EvalsToInTime (@MultiTape.step K Q d δ)
        (some q, MultiTape.tapes (@isolated K d i (canonical x.g)))
        (some (none, MultiTape.tapes (@isolated K d o (f x)))) (P.eval (denseBits x.g))) ∧
      (Normalized x.g → Solved x.g (f x))

theorem dense_solver (h : TapeSolver) : DenseSolver := by
  obtain ⟨f,⟨K,Q,fk,fq,d,i,o,q,δ,P,run⟩,ok⟩ := h
  refine ⟨f,K,Q,fk,fq,d,i,o,q,δ,P.comp padding,fun x => ⟨?_,ok x⟩⟩
  obtain ⟨a⟩ := run x
  rw [Polynomial.eval_comp]
  exact ⟨⟨a.toEvalsTo,a.steps_le_m.trans (mono P (canonical_padding x.g le_rfl))⟩⟩

#print axioms reader
#print axioms evaluator
#print axioms solver
#print axioms dense_solver
end Stitch.Tape
