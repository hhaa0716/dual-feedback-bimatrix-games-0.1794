import Tape.Spec

/-! To read an entry, skip the preceding entries and then parse the one
at the requested index. The loop stores an unconsumed suffix of the input.
The same construction skips a whole row when indexing a matrix. -/
namespace Stitch.Tape
open Fixed

section
variable {k : ℕ}

private def unread (a : Fin k → W) (t : W) (i : ℕ) : W :=
  ((List.ofFn a).drop i).flatten ++ t

private theorem unread_zero (a : Fin k → W) (t : W) :
    Code.pack a ++ t = unread a t 0 := by
  unfold unread
  rw [List.drop_zero]
  suffices Code.pack a = (List.ofFn a).flatten by rw [this]
  induction k with
  | zero => simp [Code.pack]
  | succ k ih => rw [List.ofFn_succ, List.flatten_cons, Code.pack, ih]

private theorem unread_next (a : Fin k → W) (t : W) (i : Fin k) :
    unread a t i.val = a i ++ unread a t (i.val + 1) := by
  have hi : i.val < (List.ofFn a).length := by simp
  unfold unread
  rw [List.drop_eq_getElem_cons hi, List.flatten_cons, List.getElem_ofFn, List.append_assoc]

private theorem unread_end (a : Fin k → W) (t : W) : unread a t k = t := by
  have hd : (List.ofFn a).drop k = [] := List.drop_eq_nil_of_le (by simp)
  simp [unread,hd]

private theorem unread_length (a : Fin k → W) (t : W) (i : ℕ) :
    (unread a t i).length ≤ (Code.pack a ++ t).length := by
  rw [unread_zero, unread, unread, List.drop_zero]
  have h := congrArg List.flatten (List.take_append_drop i (List.ofFn a))
  rw [List.flatten_append] at h
  rw [← h, List.append_assoc]
  conv_rhs => rw [List.length_append]
  exact Nat.le_add_left _ _

end

private theorem scan {X : Type} {E : X → W} {m : X → ℕ} {a : ∀ x, Fin (m x) → W}
    {t : X → W} (hm : U E m) (hw : P E (fun x => Code.pack (a x) ++ t x))
    (next : ∀ {Y : Type} {F : Y → W} {r : Y → X}
      (i : ∀ y, Fin (m (r y))) {u : Y → W},
      P F (fun y => E (r y)) → P F (fun y => a (r y) (i y) ++ u y) → P F u) :
    P (idxEnv E m) (fun y => a y.1 y.2 ++ unread (a y.1) (t y.1) (y.2.val + 1)) ∧
      P E t := by
  have skip : ∀ {Y : Type} {F : Y → W} (r : Y → X) (j : Y → ℕ),
      P F (fun y => E (r y)) → U F j → (∀ y, j y ≤ m (r y)) →
      P F (fun y => unread (a (r y)) (t (r y)) (j y)) := by
    intro Y F r j sub hj hjm
    let s := fun y i => unread (a (r y)) (t (r y)) i
    have init := sub.comp (hw.along r)
    refine P.iter (s := s) hj (init.congr (fun _ => unread_zero _ _)) ?_ ?_
    · obtain ⟨q,hq⟩ := init.length
      exact ⟨q,fun y i _ => (unread_length _ _ i).trans (hq y)⟩
    · let i := fun z : Step j => (⟨z.2.val, z.2.isLt.trans_le (hjm z.1)⟩ : Fin (m (r z.1)))
      refine next (r := fun z : Step j => r z.1) i
        ((P.env F j s).comp (sub.along Sigma.fst)) ?_
      exact (P.prev F j s).congr (fun z => unread_next _ _ (i z))
  constructor
  · exact (skip Sigma.fst (fun y => y.2.val) (P.base E m) (U.index E m)
      (fun y => y.2.isLt.le)).congr (fun y => unread_next _ _ y.2)
  · exact (skip id m (P.id E) hm (fun _ => le_rfl)).congr (fun x => unread_end (a x) (t x))

theorem Reads.vec {d : ℕ} (h : Reads d) : ReadsVec d := by
  intro X E x m c t hg hm hw hc
  let a := fun z i => (c z i).encode
  obtain ⟨hp,ht⟩ := scan (a := a) (t := t) hm hw (by
    intro Y F r i u sub hu
    exact (h (x := fun y => x (r y)) (c := fun y => c (r y) (i y)) (t := u)
      (sub.comp (hg.along r)) hu (fun y => hc (r y) (i y))).2)
  refine ⟨?_,ht⟩
  exact (h (x := fun y : Step m => x y.1) (c := fun y => c y.1 y.2)
    ((P.base E m).comp (hg.along Sigma.fst)) hp (fun y => hc y.1 y.2)).1

theorem Reads.matrix {d : ℕ} (h : Reads d) : ReadsMatrix d := by
  intro X E x m n c t hg hm hn hw hc
  let a := fun z i => Code.pack (fun j => (c z i j).encode)
  obtain ⟨hp,ht⟩ := scan (a := a) (t := t) hm hw (by
    intro Y F r i u sub hu
    exact (h.vec (x := fun y => x (r y)) (m := fun y => n (r y))
      (c := fun y => c (r y) (i y)) (t := u) (sub.comp (hg.along r))
      ((hn.along r).comp sub) hu (fun y => hc (r y) (i y))).2)
  refine ⟨?_,ht⟩
  have rows := (h.vec (x := fun y : Step m => x y.1) (m := fun y => n y.1)
    (c := fun y => c y.1 y.2) ((P.base E m).comp (hg.along Sigma.fst))
    ((hn.along Sigma.fst).comp (P.base E m)) hp (fun y => hc y.1 y.2)).1
  intro Y F r sub i j hi hj
  exact rows.get (r := fun y => (⟨r y,i y⟩ : Step m)) (sub.fork hi) j hj

#print axioms Reads.vec
#print axioms Reads.matrix
end Stitch.Tape
