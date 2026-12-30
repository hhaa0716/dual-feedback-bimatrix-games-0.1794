import Tape.Compile
import Uniform.TapeMachine
import Uniform.TMClean

/-! Both realizations use fixed finite control. The tape transition count
is bounded by twice the compiled stack budget, including final cleanup. -/
namespace Stitch.Tape
open Uniform

variable {X : Type} {e f : X → W}

/-- One deterministic multitape machine on literal binary input and output.
Its cost polynomial is evaluated on the length of the input word. -/
theorem P.toMultiTape (h : P e f) : MultiTape.Computes e f := by
  obtain ⟨p,Q,hr⟩ := h
  obtain ⟨k,i,c,B,hc⟩ := compile_clean p
  refine MultiTape.realize i i c (Polynomial.C B * (Q + 1)) e f ?_
  intro x
  rw [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_add,Polynomial.eval_one]
  exact hc (hr x)

/-- Mathlib's stack-machine formulation with a finite alphabet on each stack. -/
theorem P.toTM2 (h : P e f) :
    ∃ A : Turing.TM2ComputableInPolyTime e _root_.id f, ∀ k, Finite (A.tm.Γ k) := by
  obtain ⟨p,Q,hr⟩ := h
  obtain ⟨k,i,o,c,A,hc⟩ := compile p
  refine compile_poly i o c (A.comp Q) e f ?_
  intro x
  rw [Polynomial.eval_comp]
  exact hc (hr x)

#print axioms P.toMultiTape
#print axioms P.toTM2
end Stitch.Tape
