import Tape.Array
import Tape.Read
import Fixed.CodeVector

/-! Producing and indexing vectors. A writer appends one entry per step,
while a reader skips one length-prefixed entry per step. Indexing only
requires the requested index, even if the arity is not given. -/
namespace Stitch.Tape
open Fixed

def frame (w : W) : W := Code.unary w.length ++ w

def vec {n : ℕ} (a : Fin n → W) : W := Code.pack (fun i => frame (a i))

variable {X : Type} {E f g : X → W} {n : X → ℕ} {a : ∀ x, Fin (n x) → W}

theorem P.frame (h : P E f) : P E (fun x => frame (f x)) := h.len.write.append h

theorem P.unframe (h : P E (fun x => Stitch.Tape.frame (f x) ++ g x)) : P E f ∧ P E g := by
  have hw : P E (fun x => Code.unary (f x).length ++ (f x ++ g x)) :=
    h.congr (fun _ => List.append_assoc _ _ _)
  exact hw.unary.2.split hw.unary.1

section
variable {k : ℕ}

private def firstWords (v : Fin k → W) (i : ℕ) := ((List.ofFn v).take i).flatten
private def restWords (v : Fin k → W) (i : ℕ) := ((List.ofFn v).drop i).flatten

private theorem parts (v : Fin k → W) (i : ℕ) :
    firstWords v i ++ restWords v i = Code.pack v := by
  unfold firstWords restWords
  rw [← List.flatten_append, List.take_append_drop]
  induction k with
  | zero => simp [Code.pack]
  | succ k ih => rw [List.ofFn_succ, List.flatten_cons, Code.pack, ih]

private theorem first_step (v : Fin k → W) (i : Fin k) :
    firstWords v i.val ++ v i = firstWords v (i.val + 1) := by
  have h : i.val < (List.ofFn v).length := by simp
  unfold firstWords
  rw [List.take_succ_eq_append_getElem h, List.flatten_append, List.getElem_ofFn]
  simp

private theorem rest_step (v : Fin k → W) (i : Fin k) :
    restWords v i.val = v i ++ restWords v (i.val + 1) := by
  have h : i.val < (List.ofFn v).length := by simp
  unfold restWords
  rw [List.drop_eq_getElem_cons h, List.flatten_cons, List.getElem_ofFn]

private theorem pack_size (v : Fin k → W) (b : ℕ) (h : ∀ i, (v i).length ≤ b) :
    (Code.pack v).length ≤ k * b := by
  induction k with
  | zero => simp [Code.pack]
  | succ k ih =>
    rw [Code.pack, List.length_append, Nat.succ_mul, Nat.add_comm (k * b)]
    exact Nat.add_le_add (h 0) (ih (fun i => v i.succ) (fun i => h i.succ))

end

theorem Arr.pack (hn : U E n) (h : Arr E n a) : P E (fun x => Code.pack (a x)) := by
  let s := fun x i => firstWords (a x) i
  have write : P E (fun x => s x (n x)) := by
    refine P.iter (s := s) hn (P.const []) ?_ ?_
    · obtain ⟨p,hp⟩ := hn.bound
      obtain ⟨q,hq⟩ := P.length h
      let t : Polynomial ℕ := 2 * Polynomial.X + 1 + p
      refine ⟨p * q.comp t,fun x i _ => ?_⟩
      rw [Polynomial.eval_mul, Polynomial.eval_comp]
      have hl : (s x i).length ≤ (Code.pack (a x)).length := by
        rw [← parts (a x) i, List.length_append]
        exact Nat.le_add_right _ _
      refine hl.trans ((pack_size _ (q.eval (t.eval (E x).length)) ?_).trans
        (Nat.mul_le_mul_right _ (hp x)))
      intro j
      refine (hq ⟨x,j⟩).trans (mono q ?_)
      simp only [idxEnv, pair_length, ones, List.length_replicate, t, Polynomial.eval_add,
        Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
      exact Nat.add_le_add_left (j.isLt.le.trans (hp x)) _
    · have he : P (state (n := n) E s) (idxEnv E n) := (P.env E n s).fork (U.idx E n s)
      exact ((P.prev E n s).append (he.comp h)).congr (fun y => first_step (a y.1) y.2)
  apply write.congr
  intro x
  have hd : (List.ofFn (a x)).drop (n x) = [] := List.drop_eq_nil_of_le (by simp)
  simpa [s, restWords, hd] using parts (a x) (n x)

theorem Arr.vec (hn : U E n) (h : Arr E n a) : P E (fun x => vec (a x)) :=
  Arr.pack (a := fun x i => frame (a x i)) hn (P.frame h)

theorem Arr.of_vec (h : P E (fun x => Stitch.Tape.vec (a x))) : Arr E n a := by
  let v := fun x i => frame (a x i)
  let m := fun y : Step n => y.2.val
  let s := fun (y : Step n) i => restWords (v y.1) i
  have hv := (P.base E n).comp (h.along (fun y : Step n => y.1))
  have read : P (idxEnv E n) (fun y => s y (m y)) := by
    refine P.iter (s := s) (U.index E n) (hv.congr ?_) ?_ ?_
    · intro y
      simpa [s, firstWords, Stitch.Tape.vec, v] using (parts (v y.1) 0).symm
    · obtain ⟨q,hq⟩ := hv.length
      refine ⟨q,fun y i _ => le_trans ?_ (hq y)⟩
      change (s y i).length ≤ (Code.pack (v y.1)).length
      rw [← parts (v y.1) i, List.length_append]
      exact Nat.le_add_left _ _
    · let j := fun z : Step m => (⟨z.2.val,z.2.isLt.trans z.1.2.isLt⟩ : Fin (n z.1.1))
      have step : P (state (n := m) (idxEnv E n) s)
          (fun z => frame (a z.1.1 (j z)) ++ s z.1 (z.2.val + 1)) :=
        (P.prev (idxEnv E n) m s).congr (fun z => rest_step (v z.1.1) (j z))
      exact step.unframe.2
  have last : P (idxEnv E n) (fun y => frame (a y.1 y.2) ++ s y (m y + 1)) :=
    read.congr (fun y => rest_step (v y.1) y.2)
  exact last.unframe.1

#print axioms Arr.pack
#print axioms Arr.of_vec
end Stitch.Tape
