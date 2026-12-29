import Uniform.Bounded
import Uniform.Preserved

/-!
The first result charges actual tape transitions up through program generation,
then the existing bit tariff for interpreting the emitted bits on the same game.
The second result bypasses table lookup: another fixed machine emits precisely
the selected circuit next to the unchanged game. Neither theorem assigns a
Turing step count to the rational interpreter.
-/
namespace Stitch.Uniform
open Fixed MultiTape Turing StateTransition

theorem monotone_nat (p : Polynomial ℕ) {i j : ℕ} (h : i ≤ j) :
    p.eval i ≤ p.eval j := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.eval_add, Polynomial.eval_add]
    exact Nat.add_le_add hp hq
  | monomial n a =>
    rw [Polynomial.eval_monomial, Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h n)

/-- The time to print from the input, plus the execution tariff, is bounded
in the unpadded binary size. The printer does not receive that size. -/
def DenseUniform : Prop :=
  ∃ (gen : ℕ → List Bool) (K Q : Type) (_ : Fintype K) (_ : Fintype Q) (d : DecidableEq K)
    (i o : K) (q : Q) (δ : Table K Q) (P : Polynomial ℕ),
    ∀ x : Instance, let s := canonical x.g
                    let b := gen s.length
                    ∃ t : ℕ, Nonempty (EvalsToInTime (@step K Q d δ)
                      (some q, tapes (@isolated K d i s))
                      (some (none, tapes (@isolated K d o b))) t) ∧
                      t + Bundle.charge b s ≤ P.eval (denseBits x.g) ∧
                      (Normalized x.g → Solved x.g (Bundle.execute b s))

theorem dense_uniform (h : LengthUniform) : DenseUniform := by
  obtain ⟨gen,⟨_,_,_,K,Q,fk,fq,d,i,o,q,δ,T,run⟩,P,ok⟩ := h
  refine ⟨gen,K,Q,fk,fq,d,i,o,q,δ,(T + P).comp padding,?_⟩
  intro x
  let s := canonical x.g
  obtain ⟨hc,hs⟩ := (ok s.length).2 x.m x.n x.g le_rfl
  refine ⟨T.eval s.length,run s,?_,hs⟩
  rw [Polynomial.eval_comp]
  apply le_trans _ (monotone_nat (T+P) (canonical_padding x.g le_rfl))
  rw [Polynomial.eval_add]
  exact Nat.add_le_add_left hc _

/-- A game-dependent machine input, with the generated program depending
only on its two dimensions. There is no size cap and no lookup table here. -/
def DirectUniform : Prop :=
  ∃ (u : ℕ → ℕ → List Bool) (P : Polynomial ℕ),
    MultiTape.Produces (fun x : Instance => canonical x.g) (fun x => u x.m x.n) ∧
      ∀ x : Instance, let s := canonical x.g
                      let b := u x.m x.n
                      Circuit.meter b s ≤ P.eval (denseBits x.g) ∧
                      (Normalized x.g → Solved x.g (Circuit.interpret b s))

theorem direct_uniform (cert : Endgame.StaticHyp Endgame.windows) : DirectUniform := by
  obtain ⟨w,d,ok⟩ := generate cert
  obtain ⟨S,hS⟩ := grid_bound w
  obtain ⟨P,hP⟩ := run_bound d S
  refine ⟨grid w,P.comp padding,preserved w,?_⟩
  intro x
  obtain ⟨c,hc,ha,hb,hs⟩ := ok x.m x.n
  have hl := canonical_padding x.g le_rfl
  have hd := (canonical_dims x.g).trans hl
  have hz := hS (padding.eval (denseBits x.g)) x.m x.n (by omega) (by omega)
  rw [hc,Circuit.serialize_length] at hz
  have hcost := hP x.g c hl hz ha hb
  obtain ⟨hm,hn,_⟩ := canonical_shape x.g
  dsimp only
  rw [hc, Polynomial.eval_comp]
  simp only [Circuit.interpret,Circuit.meter,hm,hn]
  constructor
  · change c.serialize.length + (Circuit.restore x.m x.n c.serialize).charge (canonical x.g) ≤ _
    rw [Circuit.restore_serialize,Circuit.serialize_length]
    exact (Nat.le_add_left _ _).trans hcost
  · change Normalized x.g → Solved x.g
      ((Circuit.restore x.m x.n c.serialize).execute (canonical x.g))
    rw [Circuit.restore_serialize]
    exact hs x.g

#print axioms dense_uniform
#print axioms direct_uniform
end Stitch.Uniform
