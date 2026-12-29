import Uniform.TapeMachine
import Uniform.Raw
import Uniform.LoopProgram

/-!
# End-to-end length-dependent printing on ordinary bit tapes

Each theorem exhibits a single deterministic multitape Turing machine for
a fixed word template. Its transition table and number of tapes are
independent of the input. In particular the raw input theorem includes
all counting and clean-up transitions.
-/
namespace Stitch.Uniform
open Polynomial

theorem MultiTape.compile_poly {α K : Type} [Fintype K] [DecidableEq K]
    (i o : K) (p : Cmd K) (P : Polynomial ℕ) (e f : α → List Bool)
    (h : ∀ a, ∃ t, Runs p (isolated i (e a)) t (P.eval (e a).length) ∧ t o = f a) :
    MultiTape.Computes e f := by
  obtain ⟨q,Q,hQ⟩ := cleanup i o p P
  refine MultiTape.realize i o q Q e f ?_
  intro a
  obtain ⟨t,hr,he⟩ := h a
  rw [← he]
  exact hQ _ t hr

/-- One finite machine for all unary lengths. -/
theorem word_multitape_unary (w : Word 1) :
    MultiTape.Computes (fun n : ℕ => List.replicate n true) (fun n => w.eval (fun _ => n)) := by
  obtain ⟨_,i,o,c,p,_,hc⟩ := Loops.word_program w
  apply MultiTape.compile_poly i o c p
  simpa only [List.length_replicate] using hc

/-- On every binary input, this machine first counts the bits, then
generates the word for that input length and leaves every work tape blank. -/
theorem word_multitape (w : Word 1) :
    MultiTape.Polytime (fun x : List Bool => w.eval (fun _ => x.length)) := by
  obtain ⟨_,i,o,c,p,hio,hc⟩ := Loops.word_program w
  apply MultiTape.compile_poly o o (.seq (scan i o) c) (X*3 + 1 + p) id
  intro x
  obtain ⟨t,hr,he⟩ := hc x.length
  refine ⟨t,?_,he⟩
  simp only [id,eval_add,eval_mul,eval_X,eval_ofNat,eval_one]
  exact (scan_runs i o hio x).seq hr

#print axioms word_multitape_unary
#print axioms word_multitape
end Stitch.Uniform
