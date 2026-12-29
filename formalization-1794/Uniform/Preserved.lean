import Uniform.TapeMachine
import Uniform.Direct
import Uniform.Address

/-!
# Printing a circuit with the original instance still on tape

The designated input and output tapes are distinct. At termination the
whole input is restored under its head, the output tape holds exactly the
requested bit string, and every other tape is blank. No information about
the instance is supplied to the control except the actual input bits.
-/
namespace Stitch.Uniform

namespace MultiTape
open StateTransition Function
open Compiler (compile)

theorem bits_injective : Injective bits := by
  intro x y h
  induction x generalizing y with
  | nil =>
    have e := congrArg Turing.Tape.head h
    rw [bits_head, bits_head] at e
    cases y <;> simp_all
  | cons b x ih =>
    have e := congrArg Turing.Tape.head h
    rw [bits_head, bits_head] at e
    have t := congrArg (fun z : Turing.Tape Symbol => (z.write none).move .right) h
    rw [bits_pop, bits_pop] at t
    cases y with
    | nil => contradiction
    | cons c y =>
      have eb : b = c := Option.some.inj e
      exact congrArg₂ List.cons eb (ih t)

/-- A fixed polynomial-time deterministic transducer restoring the original
input on its tape and writing a literal binary word on a different tape. -/
def Produces {α : Type} (e f : α → List Bool) : Prop :=
  ∃ (K Q : Type) (_ : Fintype K) (_ : Fintype Q) (d : DecidableEq K)
    (i o : K) (q : Q) (δ : Table K Q) (P : Polynomial ℕ), i ≠ o ∧ ∀ a,
      Nonempty (EvalsToInTime (@step K Q d δ)
        (some q, tapes (@isolated K d i (e a)))
        (some (none, tapes (@update K (fun _ => List Bool) d
          (@isolated K d i (e a)) o (f a)))) (P.eval (e a).length))

theorem produce {α K : Type} [Fintype K] [DecidableEq K]
    (i o : K) (hio : i ≠ o) (p : Cmd K) (P : Polynomial ℕ) (e f : α → List Bool)
    (h : ∀ a, Runs p (isolated i (e a)) (Loops.put (isolated i (e a)) o (f a))
      (P.eval (e a).length)) :
    Produces e f := by
  refine ⟨K, Control K (compile p).labels, inferInstance, inferInstance, inferInstance,
    i, o, .inl (compile p).entry, table ((compile p).code id none), 2*P, hio, ?_⟩
  intro a
  have ea : Loops.put (isolated i (e a)) o (f a) = update (isolated i (e a)) o (f a) := by
    simp [Loops.put, isolated, hio.symm]
  rw [Polynomial.eval_mul, Polynomial.eval_ofNat, ← ea]
  exact simulate (h a) (Compiler.layout p ((compile p).code id none) id none (fun _ => rfl))

end MultiTape

private theorem canonical_prefix (x : Instance) : ∃ tail : List Bool,
    canonical x.g = Fixed.Code.unary x.m ++ Fixed.Code.unary x.n ++ tail := by
  unfold canonical
  simp only [Fixed.Code.unary,List.append_assoc]
  exact ⟨_,rfl⟩

/-- The same machine covers every valid dimension pair and every rational
game. Its budget is evaluated at the entire original input length. -/
theorem preserved (w : Word 2) :
    MultiTape.Produces (fun x : Instance => canonical x.g) (fun x => grid w x.m x.n) := by
  obtain ⟨_,i,o,p,P,hio,h⟩ := direct_clean w
  refine MultiTape.produce i o hio p P _ _ ?_
  intro x
  obtain ⟨tail,he⟩ := canonical_prefix x
  rw [he]
  exact h x.m x.n tail

#print axioms MultiTape.bits_injective
#print axioms preserved
end Stitch.Uniform
