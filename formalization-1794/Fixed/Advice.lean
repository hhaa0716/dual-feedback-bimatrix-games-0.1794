import Fixed.CodeWire
import Fixed.Execute

/-! Prefix-free formulas can be concatenated, in order, with no further
framing. The number of programs for each player is read from the game
header. A single interpreter suffices for all shapes. -/
namespace Stitch.Fixed.Circuit

variable {m n : ℕ}

def serialize (c : Circuit m n) : List Bool :=
  Code.pack (fun i => (c.left i).encode) ++ Code.pack (fun j => (c.right j).encode)

def restore (m n : ℕ) (s : List Bool) : Circuit m n :=
  let rd := Code.read s.length
  let u := Code.parseVec rd m s
  let v := Code.parseVec rd n u.2
  ⟨u.1, v.1⟩

theorem serialize_length (c : Circuit m n) : c.serialize.length = c.size := by
  simp only [serialize, List.length_append, Code.length_pack, Code.encode_length, size]

private theorem unpack (f : Fin n → Code) {fuel : ℕ} (h : (∑ i, (f i).size) ≤ fuel)
    (t : List Bool) :
    Code.parseVec (Code.read fuel) n (Code.pack (fun i => (f i).encode) ++ t) = (f,t) := by
  apply Code.parse_pack
  intro i
  apply Code.read_append
  exact (Finset.single_le_sum (f := fun i => (f i).size)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans h

theorem restore_serialize (c : Circuit m n) : restore m n c.serialize = c := by
  have hl := unpack c.left (fuel := c.size) (Nat.le_add_right _ _)
    (Code.pack fun j => (c.right j).encode)
  have hr := unpack c.right (fuel := c.size) (Nat.le_add_left _ _) []
  rw [List.append_nil] at hr
  simp only [restore, serialize_length]
  simp only [serialize, hl, hr]

theorem serialize_injective : Function.Injective (@serialize m n) :=
  Function.LeftInverse.injective restore_serialize

private def runAt (m n : ℕ) (u : List Bool) (a : Bit.Parsed) : List Bool :=
  let c := restore m n u
  Bit.ratStream (fun i => (c.left i).eval a.atSlot) (fun j => (c.right j).eval a.atSlot)

/-- The program and input are the only arguments to this evaluator. -/
def interpret (u s : List Bool) : List Bool :=
  let a := Bit.decode s
  runAt a.rows a.cols u a

private def meterAt (m n : ℕ) (u : List Bool) (a : Bit.Parsed) : ℕ :=
  let c := restore m n u
  u.length + (a.charge + (∑ i, (c.left i).ticks a.atSlot) +
    (∑ j, (c.right j).ticks a.atSlot) + (runAt m n u a).length)

/-- The resource measure is program length plus the circuit tariff.
It does not time the host language's deserializer. -/
def meter (u s : List Bool) : ℕ :=
  let a := Bit.decode s
  meterAt a.rows a.cols u a

variable {I J : Type} [Fintype I] [Fintype J]

theorem interpret_serialize (c : Circuit (Fintype.card I) (Fintype.card J))
    (g : Bit.GamePair I J) :
    interpret c.serialize (Bit.encode g) = c.execute (Bit.encode g) := by
  dsimp only [interpret]
  rw [(Bit.decode_shape g).1, (Bit.decode_shape g).2.1]
  simp only [runAt, restore_serialize, execute]

theorem meter_serialize (c : Circuit (Fintype.card I) (Fintype.card J))
    (g : Bit.GamePair I J) :
    meter c.serialize (Bit.encode g) = c.size + c.charge (Bit.encode g) := by
  dsimp only [meter]
  rw [(Bit.decode_shape g).1, (Bit.decode_shape g).2.1]
  simp only [meterAt, runAt, restore_serialize, serialize_length, charge, execute]

end Stitch.Fixed.Circuit

namespace Stitch.Fixed

/-- The instruction string is chosen for an input shape and length cap
before the input entries are quantified. Its size is also counted when
there is no normalized game satisfying the cap. -/
def AdviceBound : Prop :=
  ∃ P : Polynomial ℕ, ∀ {I J : Type} [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J] (l : ℕ), ∃ u : List Bool, u.length ≤ P.eval l ∧
    ∀ g : Bit.GamePair I J, (Bit.encode g).length ≤ l →
      Circuit.meter u (Bit.encode g) ≤ P.eval l ∧
      (Normalized g → Solves g (Circuit.interpret u (Bit.encode g)))

theorem advice_of_circuits (h : CircuitBound) : AdviceBound := by
  obtain ⟨P,hP⟩ := h
  refine ⟨P, ?_⟩
  intro I J _ _ _ _ l
  obtain ⟨c,hc⟩ := hP (I := I) (J := J) l
  by_cases he : ∃ g : Bit.GamePair I J, (Bit.encode g).length ≤ l
  · obtain ⟨g,hg⟩ := he
    refine ⟨c.serialize, ?_, fun f hf => ?_⟩
    · rw [Circuit.serialize_length]
      exact (Nat.le_add_right _ _).trans (hc g hg).1
    · rw [Circuit.interpret_serialize, Circuit.meter_serialize]
      exact hc f hf
  · exact ⟨[], Nat.zero_le _, fun g hg => (he ⟨g,hg⟩).elim⟩

theorem advice (cert : Endgame.StaticHyp Endgame.windows) : AdviceBound :=
  advice_of_circuits (circuits cert)

#print axioms Circuit.restore_serialize
#print axioms advice
end Stitch.Fixed
