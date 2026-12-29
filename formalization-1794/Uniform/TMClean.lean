import Uniform.TMCompile
import Uniform.Clear

/-!
Compile a fixed binary stack program with polynomially bounded runs
into one polynomial-time TM2. The workspace cleanup is included in
the time bound, and the alphabet condition covers *all* stacks.
-/
namespace Stitch.Uniform
open Turing

variable {K : Type} [Fintype K] [DecidableEq K]

theorem compile_poly {α : Type} (i o : K) (p : Cmd K) (P : Polynomial ℕ)
    (ea : α → List Bool) (f : α → List Bool)
    (h : ∀ a, ∃ t, Runs p (isolated i (ea a)) t (P.eval (ea a).length) ∧ t o = f a) :
    ∃ A : TM2ComputableInPolyTime ea id f, ∀ k, Finite (A.tm.Γ k) := by
  obtain ⟨q,Q,hQ⟩ := cleanup i o p P
  have ht (a : α) : Nonempty (TM2OutputsInTime (Compiler.machine i o q)
      (ea a) (some (f a)) (Q.eval (ea a).length)) := by
    obtain ⟨t,hr,he⟩ := h a
    rw [← he]
    exact Compiler.complete i o q (hQ _ t hr)
  let A : TM2ComputableInPolyTime ea id f :=
    { tm := Compiler.machine i o q
      inputAlphabet := Equiv.refl Bool
      outputAlphabet := Equiv.refl Bool
      time := Q
      outputsFun := fun a => by
        change TM2OutputsInTime (Compiler.machine i o q)
          ((ea a).map id) (some ((f a).map id)) (Q.eval (ea a).length)
        erw [List.map_id,List.map_id]
        exact Classical.choice (ht a) }
  exact ⟨A, fun _ => inferInstanceAs (Finite Bool)⟩

/-- One machine takes a unary length and outputs a binary word.
Every work alphabet is finite as well as the control and input alphabet. -/
def BinaryPolytime (f : ℕ → List Bool) : Prop :=
  ∃ A : TM2ComputableInPolyTime (fun n => List.replicate n true) id f,
    ∀ k, Finite (A.tm.Γ k)

theorem uniform_generator (i o : K) (p : Cmd K) (P : Polynomial ℕ)
    (f : ℕ → List Bool)
    (h : ∀ n, ∃ t, Runs p (isolated i (List.replicate n true)) t (P.eval n) ∧ t o = f n) :
    BinaryPolytime f := by
  apply compile_poly i o p P (fun n => List.replicate n true) f
  simpa only [List.length_replicate] using h

#print axioms Compiler.complete
#print axioms compile_poly
#print axioms uniform_generator
end Stitch.Uniform
