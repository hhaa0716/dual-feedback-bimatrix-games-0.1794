import Optional.All
import Stitch.Cover

/-!
Opt-in result. Each block uses the official native_decide tactic once.
The generated axioms remain visible through #print axioms.
-/

namespace Stitch.IntCert.Native

theorem accepted : Stitch.IntCert.VerifiedCover :=
  complete allBlocks Stitch.Cover.leaves_length

#print accepted
#print axioms accepted
end Stitch.IntCert.Native
