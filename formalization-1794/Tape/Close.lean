import Tape.Spec
import Tape.Vector
import Tape.Two
import Tape.Output

/-!
# A single evaluator for every input at a fixed depth

The machine receives a game and a pair of serialized vectors of formulae.
It obtains the vector sizes from the unary game header. The first read
returns the exact second vector as its suffix. Both output vectors use
the same row-major addressing of payoffs.
-/
namespace Stitch.Tape

open Fixed Stitch.Uniform

private structure Request (d : ℕ) where
  x : Instance
  c : Circuit x.m x.n
  left : ∀ i, Shallow d (c.left i)
  right : ∀ j, Shallow d (c.right j)

private theorem dimensions {X : Type} {E : X → W} (x : X → Instance)
    (input : P E (fun z => canonical (x z).g)) :
    U E (fun z => (x z).m) ∧ U E (fun z => (x z).n) := by
  have pre (z : X) : ∃ t, canonical (x z).g =
      Code.unary (x z).m ++ (Code.unary (x z).n ++ t) := by
    unfold canonical
    simp only [Code.unary,List.append_assoc]
    exact ⟨_,rfl⟩
  choose t ht using pre
  have data : P E (fun z => Code.unary (x z).m ++ (Code.unary (x z).n ++ t z)) :=
    input.congr ht
  obtain ⟨hm,rest⟩ := data.unary
  exact ⟨hm,rest.unary.1⟩

/-- A clean halt on the answer alone. The time bound is polynomial
in the total lengths of the two binary inputs, with no circuit tariff. -/
theorem eval_clean {d : ℕ} (h : Reads d) :
    ∃ (k : ℕ) (i j : Fin k) (p : Cmd (Fin k)) (q : Polynomial ℕ), i ≠ j ∧
      ∀ (x : Instance) (c : Circuit x.m x.n),
        (∀ l, Shallow d (c.left l)) → (∀ r, Shallow d (c.right r)) →
        let s := canonical x.g
        Runs p (Function.update (isolated i s) j c.serialize) (isolated j (c.execute s))
          (q.eval (s.length + c.serialize.length)) := by
  let a := fun z : Request d => canonical z.x.g
  let b := fun z : Request d => z.c.serialize
  let E := fun z => pair (a z) (b z)
  have input : P E a := P.fst (g := b) (P.id E)
  have code : P E b := P.snd (f := a) (P.id E)
  obtain ⟨hm,hn⟩ := dimensions (X := Request d) (E := E) Request.x input
  let rest := fun z : Request d => Code.pack (fun j => (z.c.right j).encode)
  have read : ReadsVec d := h.vec
  obtain ⟨left,tail⟩ := read (X := Request d) (E := E) (x := Request.x) (m := fun z => z.x.m)
    (c := fun z => z.c.left) (t := rest) input hm code Request.left
  have tail' : P E (fun z => rest z ++ []) := tail.congr (fun z => (List.append_nil _).symm)
  obtain ⟨right,_⟩ := read (X := Request d) (E := E) (x := Request.x) (m := fun z => z.x.n)
    (c := fun z => z.c.right) (t := fun _ => []) input hn tail' Request.right
  have output : P E (fun z => z.c.execute (a z)) :=
    Q.stream (X := Request d) (E := E) (m := fun z => z.x.m) (n := fun z => z.x.n)
      (a := fun z i => (z.c.left i).eval (slots z.x))
      (b := fun z j => (z.c.right j).eval (slots z.x)) hm hn left right
  obtain ⟨k,i,j,p,q,hij,run⟩ := P.two_clean (a := a) (b := b) output
  exact ⟨k,i,j,p,q,hij,fun x c hl hr => run ⟨x,c,hl,hr⟩⟩

theorem close {d : ℕ} (h : Reads d) : Uniform.Evaluator d := by
  obtain ⟨k,i,j,p,q,hij,run⟩ := eval_clean h
  refine ⟨k,i,j,j,p,q,hij,fun x c hl hr => ?_⟩
  refine ⟨_,(run x c hl hr).up (mono q ?_),by simp [isolated]⟩
  rw [Circuit.serialize_length]
  exact Nat.add_le_add_left (Nat.le_add_right _ _) _

#print axioms eval_clean
#print axioms close
end Stitch.Tape
