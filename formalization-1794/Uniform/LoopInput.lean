import Uniform.Loop
import Uniform.Raw

namespace Stitch.Uniform

/-- Read the entire original bitstring to compute the unary length before
printing. The input stack, emptied by the count, becomes the output stack. -/
theorem word_raw (w : Word 1) : RawPolytime (fun n => w.eval (fun _ => n)) := by
  obtain ⟨_,i,o,c,p,hio,hc⟩ := Loops.word_program w
  exact raw_generator i o o hio c p _ hc

#print axioms word_raw
end Stitch.Uniform
