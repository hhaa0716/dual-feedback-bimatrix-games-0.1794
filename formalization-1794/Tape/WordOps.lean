import Tape.Iter
import Tape.Branch

/-!
# Operations on binary words

The reverse-append loop reads the original word at the loop index.
Each intermediate state is a reversed prefix followed by the accumulator,
so its length is bounded by the sum of the two input lengths.
-/

namespace Stitch.Tape

variable {X : Type} {E f g : X → W} {n : X → ℕ}

theorem P.len (h : P E f) : U E (fun x => (f x).length) := h.wordLen

theorem P.drop (h : P E f) (hn : U E n) : P E (fun x => (f x).drop (n x)) := by
  let s : X → ℕ → W := fun x i => (f x).drop i
  refine P.iter (s := s) hn (h.congr (fun _ => List.drop_zero.symm)) ?_ ?_
  · obtain ⟨q,hq⟩ := h.length
    refine ⟨q,fun x i _ => ?_⟩
    simp only [s,List.length_drop]
    exact (Nat.sub_le _ _).trans (hq x)
  · exact (P.prev E n s).tail.congr (fun _ => List.tail_drop)

private theorem advance_rev (u v : W) {i : ℕ} (hi : i < u.length) :
    (u.drop i).head?.getD false :: ((u.take i).reverse ++ v) =
      (u.take (i+1)).reverse ++ v := by
  rw [List.head?_drop,List.getElem?_eq_getElem hi,List.take_succ_eq_append_getElem hi,
    List.reverse_append,List.reverse_singleton,List.append_assoc]
  rfl

private theorem rev_append (h : P E f) (k : P E g) :
    P E (fun x => (f x).reverse ++ g x) := by
  let m := fun x => (f x).length
  let s : X → ℕ → W := fun x i => ((f x).take i).reverse ++ g x
  have a : P E (fun x => s x (m x)) := by
    refine P.iter (s := s) h.len (k.congr (fun x => by simp [s])) ?_ ?_
    · obtain ⟨q,hq⟩ := h.length.add k.length
      refine ⟨q,fun x i _ => ?_⟩
      simp only [s,List.length_append,List.length_reverse,List.length_take]
      exact (Nat.add_le_add_right (min_le_right _ _) _).trans (hq x)
    · have u := (P.env E m s).comp (h.along (fun y : Step m => y.1))
      have b := (u.drop (U.idx E m s)).head
      exact P.congr (b.cons (P.prev E m s))
        (fun y => advance_rev (f y.1) (g y.1) y.2.isLt)
  exact a.congr (fun x => by simp [s,m])

theorem P.rev (h : P E f) : P E (fun x => (f x).reverse) :=
  (rev_append h (P.const [])).congr (fun _ => List.append_nil _)

theorem P.append (h : P E f) (k : P E g) : P E (fun x => f x ++ g x) :=
  (rev_append h.rev k).congr (fun _ => by rw [List.reverse_reverse])

theorem P.take (h : P E f) (hn : U E n) : P E (fun x => (f x).take (n x)) := by
  have a := (h.rev.drop (h.drop hn).len).rev
  exact a.congr (fun x => by rw [List.length_drop, ← List.reverse_take,List.reverse_reverse])

end Stitch.Tape
