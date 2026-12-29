import Bit.Decode
import Bit.Main

/-!
From the cost theorem on a family of rational matrices to a statement
about input and output bit strings. The same runs serve every instance of
a given shape and length cap. In addition to their gate charges we pay
for the initial scan and the full length of the framed output. The
indexed input table is the one obtained by parsing the given bits.

This theorem concerns the explicitly charged formula model. In particular,
it does not assert the time needed to generate that family of formulas.
-/

noncomputable section
namespace Stitch.Bit

variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

def Procedure.onBits (alg : Procedure) (s : List Bool) : Game.Dist I × Game.Dist J :=
  let g : GamePair I J := decodedGame s
  alg.run (fun i j => (g.1 i j : ℝ)) (fun i j => (g.2 i j : ℝ))

theorem Procedure.onBits_encode (alg : Procedure) {l : ℕ} (x : Family I J l) :
    alg.onBits (encode x.1) = alg.run (matrixA x) (matrixB x) := by
  simp only [Procedure.onBits, decode_game]
  rfl

/-- The charge includes the initial decode, execution of all coordinates,
and every bit of the framed output. In particular, the passage from a
word vector to a single self-delimiting bit string is charged explicitly. -/
def BitRun (S : Solver) (K : Contract S) (alg : Procedure) (N : ℕ)
    (I J : Type) [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] (l b : ℕ) : Prop :=
  let M : Model (Family I J l) := machine S N
  let out := fun x : Family I J l => alg.onBits (I := I) (J := J) (encode x.1)
  (∀ i (x : Family I J l), ((decode (encode x.1)).atSlot i : ℝ) = M.input i x) ∧
  ∃ (s : I → Family I J l → ℕ) (t : J → Family I J l → ℕ),
    (∀ i, Runs M K (fun x => (out x).1.w i) (s i)) ∧
    (∀ j, Runs M K (fun x => (out x).2.w j) (t j)) ∧
    ∀ x : Family I J l,
      (decode (encode x.1)).charge + (∑ i, s i x) + (∑ j, t j x) +
        (stream (out x).1 (out x).2).length ≤ b ∧
      (∀ i, Fits b ((out x).1.w i)) ∧ (∀ j, Fits b ((out x).2.w j)) ∧
      (Game.Box (matrixA x) → Game.Box (matrixB x) →
        OutputSpec (matrixA x) (matrixB x) (out x).1 (out x).2 b)

def EndToEnd (S : Solver) (K : Contract S) (alg : Procedure) : Prop :=
  ∃ (N : ℕ) (p : Polynomial ℕ), ∀ {I J : Type} [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J] (l : ℕ) [Nonempty (Family I J l)],
    BitRun S K alg N I J l (p.eval l)

omit [Nonempty I] [Nonempty J] in
private theorem scan_bound {l : ℕ} (x : Family I J l) :
    (decode (encode x.1)).charge ≤ decodeP.eval l := by
  have h : (encode x.1).length ≤ l := (encode_length _).trans_le x.2
  apply (decode_charge x.1).trans
  simp only [decodeP, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_ofNat]
  exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

theorem end_to_end {S : Solver} {K : Contract S} {alg : Procedure}
    (h : Uniform S K alg) : EndToEnd S K alg := by
  obtain ⟨N,p,H⟩ := h
  refine ⟨N, decodeP + 3*p, ?_⟩
  intro I J _ _ _ _ l _
  obtain ⟨hc,ho⟩ := H (I := I) (J := J) l
  have hs := hc.stream
  obtain ⟨s,t,h₁,h₂,ht⟩ := hc
  simp only [BitRun, Procedure.onBits_encode, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_ofNat]
  refine ⟨fun i x => decode_machine S N x i, s,t,h₁,h₂,fun x => ?_⟩
  obtain ⟨hi,hj,hcost⟩ := ht x
  have hread := scan_bound x
  have hw := (hs x).2.2
  dsimp only at hw
  have hg : (∑ i, s i x) + (∑ j, t j x) ≤ p.eval l :=
    (Nat.add_le_add (Finset.sum_le_sum fun _ _ => Nat.le_add_right _ _)
      (Finset.sum_le_sum fun _ _ => Nat.le_add_right _ _)).trans hcost
  have le : p.eval l ≤ decodeP.eval l + 3*p.eval l := by omega
  refine ⟨by omega, fun i => (hi i).up le, fun j => (hj j).up le, fun ha hb => ?_⟩
  exact ⟨hw.trans (Nat.mul_le_mul_left _ le), (ho x ha hb).2⟩

/-- Select the cap equal to the physical bit length of any given input.
All games of the same shape up to that cap still share the runs. -/
theorem EndToEnd.actual {S : Solver} {K : Contract S} {alg : Procedure}
    (h : EndToEnd S K alg) :
    ∃ (N : ℕ) (p : Polynomial ℕ), ∀ {I J : Type} [Fintype I] [Fintype J]
      [Nonempty I] [Nonempty J] (g : GamePair I J),
      BitRun S K alg N I J (encode g).length (p.eval (encode g).length) := by
  obtain ⟨N,p,H⟩ := h
  refine ⟨N,p,?_⟩
  intro I J _ _ _ _ g
  let : Nonempty (Family I J (encode g).length) := ⟨⟨g, (encode_length g).symm.le⟩⟩
  exact H (encode g).length

#print axioms end_to_end
#print axioms EndToEnd.actual

end Stitch.Bit
end
