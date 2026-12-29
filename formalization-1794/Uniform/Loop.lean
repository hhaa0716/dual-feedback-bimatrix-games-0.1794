import Uniform.LoopProgram
import Uniform.TMClean

namespace Stitch.Uniform

/-- Each fixed word template admits a single polynomial-time TM2 generator.
It starts with only a unary length and halts with only the exact bit word,
using a fixed finite control, a fixed finite stack set and finite alphabets. -/
theorem word_poly (w : Word 1) : BinaryPolytime (fun n => w.eval (fun _ => n)) := by
  obtain ⟨_,i,o,c,p,_,hc⟩ := Loops.word_program w
  exact uniform_generator i o c p _ hc

#print axioms word_poly
end Stitch.Uniform
