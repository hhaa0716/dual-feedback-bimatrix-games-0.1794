import Tape.Codec
import Tape.Read
import Uniform.Address
import Uniform.Bridge

namespace Stitch.Tape
open Fixed Stitch.Uniform

def slots (x : Instance) := (Bit.decode (canonical x.g)).atSlot

def Reads (d : ℕ) : Prop :=
  ∀ {X : Type} {E : X → W} {x : X → Instance} {c : X → Code} {t : X → W},
    P E (fun z => canonical (x z).g) →
    P E (fun z => (c z).encode ++ t z) →
    (∀ z, Shallow d (c z)) →
    Q E (fun z => (c z).eval (slots (x z))) ∧ P E t

def ReadsVec (d : ℕ) : Prop :=
  ∀ {X : Type} {E : X → W} {x : X → Instance} {m : X → ℕ}
    {c : ∀ z, Fin (m z) → Code} {t : X → W},
    P E (fun z => canonical (x z).g) → U E m →
    P E (fun z => Code.pack (fun i => (c z i).encode) ++ t z) →
    (∀ z i, Shallow d (c z i)) →
    QA E m (fun z i => (c z i).eval (slots (x z))) ∧ P E t

def ReadsMatrix (d : ℕ) : Prop :=
  ∀ {X : Type} {E : X → W} {x : X → Instance} {m n : X → ℕ}
    {c : ∀ z, Fin (m z) → Fin (n z) → Code} {t : X → W},
    P E (fun z => canonical (x z).g) → U E m → U E n →
    P E (fun z => Code.pack (fun i => Code.pack (fun j => (c z i j).encode)) ++ t z) →
    (∀ z i j, Shallow d (c z i j)) →
    MA E m n (fun z i j => (c z i j).eval (slots (x z))) ∧ P E t

end Stitch.Tape
