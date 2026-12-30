import Tape.Words
import Fixed.CodeFields

/-!
Parsing unary length fields and slicing a word. One pass removes at most
one leading true bit per iteration, then holds the suffix unchanged.
The proof also handles empty and unterminated fields.
-/
namespace Stitch.Tape
open Fixed

private def peel (s : W) : W :=
  if s.head?.getD false then s.tail else s

private theorem peel_length (s : W) (i : ℕ) : (peel^[i] s).length ≤ s.length := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', peel]
    split
    · rw [List.length_tail]
      exact (Nat.sub_le _ _).trans ih
    · exact ih

private theorem peel_parse (s : W) :
    Code.readUnary s = (s.length - (peel^[s.length] s).length, (peel^[s.length] s).tail) := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    cases b with
    | false =>
      have e : peel (false :: s) = false :: s := rfl
      rw [Function.iterate_fixed e, Nat.sub_self]
      rfl
    | true =>
      rw [List.length_cons, Function.iterate_succ_apply, show peel (true :: s) = s from rfl,
        Code.readUnary, ih]
      have h := peel_length s s.length
      rw [show s.length + 1 - (peel^[s.length] s).length =
        s.length - (peel^[s.length] s).length + 1 by omega]


variable {X : Type} {E f g : X → W} {m : X → ℕ}

/-- Emit a unary field including its terminating false bit. -/
theorem U.write (h : U E m) : P E (fun x => Code.unary (m x)) :=
  P.append h (P.const [false])

/-- Parse the initial unary field and return the exact remaining bits. -/
theorem P.unaryPrefix (h : P E f) :
    U E (fun x => (Code.readUnary (f x)).1) ∧ P E (fun x => (Code.readUnary (f x)).2) := by
  let n := fun x => (f x).length
  let s := fun (x : X) (i : ℕ) => peel^[i] (f x)
  have scan : P E (fun x => s x (n x)) := by
    refine P.iter (s := s) h.len h ?_ ?_
    · obtain ⟨q,hq⟩ := h.length
      exact ⟨q,fun x i _ => (peel_length (f x) i).trans (hq x)⟩
    · have hp := P.prev E n s
      exact (D.ite hp.head.eq_true hp.tail hp).congr
        (fun y => (Function.iterate_succ_apply' peel y.2.val (f y.1)).symm)
  exact ⟨U.congr (U.sub h.len scan.len) (fun x => congrArg Prod.fst (peel_parse (f x)).symm),
    scan.tail.congr (fun x => congrArg Prod.snd (peel_parse (f x)).symm)⟩

theorem P.unary (h : P E (fun x => Code.unary (m x) ++ f x)) : U E m ∧ P E f := by
  simpa only [Code.read_unary] using h.unaryPrefix

theorem P.split (h : P E (fun x => f x ++ g x)) (hl : U E (fun x => (f x).length)) :
    P E f ∧ P E g :=
  ⟨(h.take hl).congr (fun _ => List.take_left), (h.drop hl).congr (fun _ => List.drop_left)⟩

#print axioms P.unaryPrefix
#print axioms P.split
end Stitch.Tape
