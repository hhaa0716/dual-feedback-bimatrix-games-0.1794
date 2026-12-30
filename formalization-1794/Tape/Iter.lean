import Tape.Small

namespace Stitch.Tape
variable {X : Type} {E f : X → W} {n : X → ℕ}

theorem pair_length (u v : W) : (pair u v).length = 2*u.length+1+v.length := by
  induction u with
  | nil => simp [pair,Nat.add_comm]
  | cons b u ih =>
    change (true :: b :: pair u v).length = _
    rw [List.length_cons,List.length_cons,ih,List.length_cons]
    omega

private theorem raw {s : X → ℕ → W} (h : P E f) (init : P E (fun x => s x 0))
    (bound : ∃ q : Polynomial ℕ, ∀ x i, i ≤ (f x).length → (s x i).length ≤ q.eval (E x).length)
    (step : P (fun y : Step (fun x => (f x).length) => s y.1 y.2.val)
      (fun y => s y.1 (y.2.val+1))) :
    P E (fun x => s x (f x).length) := by
  obtain ⟨b,hb⟩ := bound
  obtain ⟨p,a,hp⟩ := h.fork init
  obtain ⟨q,c,hq⟩ := step
  obtain ⟨d,hd⟩ := h.length
  refine ⟨.comp p (.loop q),a+(a+1+d*(c.comp b+1)),fun x => ?_⟩
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_comp,Polynomial.eval_one]
  refine Run.comp (hp x) (Run.up (Run.loop (s := s x) (n := c.eval (b.eval (E x).length)) ?_) ?_)
  · intro i hi
    exact (hq ⟨x,⟨i,hi⟩⟩).up (mono c (hb x i hi.le))
  · exact Nat.add_le_add (Nat.add_le_add_right (hp x).lengths.2 _)
      (Nat.mul_le_mul_right _ (hd x))

theorem P.wordLen (h : P E f) : U E (fun x => (f x).length) := by
  apply raw (s := fun _ i => ones i) h (P.const [])
  · obtain ⟨p,hp⟩ := h.length
    exact ⟨p,fun x i hi => by simpa [ones] using hi.trans (hp x)⟩
  · exact ((P.id _).push true).congr (fun y => by simp [ones,List.replicate_succ])

theorem P.env (E : X → W) (n : X → ℕ) (s : X → ℕ → W) :
    P (state (n:=n) E s) (fun y => E y.1) :=
  P.fst (g := fun y => pair (ones y.2.val) (s y.1 y.2.val)) (P.id _)

theorem U.idx (E : X → W) (n : X → ℕ) (s : X → ℕ → W) :
    U (state (n:=n) E s) (fun y => y.2.val) :=
  P.fst (g := fun y => s y.1 y.2.val) (P.snd (f := fun y => E y.1) (P.id _))

theorem P.prev (E : X → W) (n : X → ℕ) (s : X → ℕ → W) :
    P (state (n:=n) E s) (fun y => s y.1 y.2.val) :=
  P.snd (f := fun y => ones y.2.val) (P.snd (f := fun y => E y.1) (P.id _))

theorem P.iter {s : X → ℕ → W} (hn : U E n) (init : P E (fun x => s x 0))
    (bound : ∃ q : Polynomial ℕ, ∀ x i, i ≤ n x → (s x i).length ≤ q.eval (E x).length)
    (step : P (state (n:=n) E s) (fun y => s y.1 (y.2.val+1))) :
    P E (fun x => s x (n x)) := by
  let t := fun x i => pair (E x) (pair (ones i) (s x i))
  have it : P E (fun x => t x (ones (n x)).length) := by
    apply raw (s := t) hn ((P.id E).fork ((P.const []).fork init))
    · obtain ⟨p,hp⟩ := bound
      obtain ⟨q,hq⟩ := hn.bound
      refine ⟨2*Polynomial.X+1+(2*q+1+p),fun x i hi => ?_⟩
      simp only [ones,List.length_replicate] at hi
      have h := hp x i hi
      have hz := hq x
      simp only [t,pair_length,ones,List.length_replicate,Polynomial.eval_add,Polynomial.eval_mul,
        Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_ofNat]
      omega
    · have hh := (P.env E n s).fork ((P.push (U.idx E n s) true).fork step)
      have ht : P (fun y : Step n => t y.1 y.2.val) (fun y => t y.1 (y.2.val+1)) :=
        hh.congr (fun y => by simp [t,ones,List.replicate_succ])
      have eq : (fun x => (ones (n x)).length) = n := funext (fun x => by simp [ones])
      exact (show ∀ m : X → ℕ, m = n →
        P (fun y : Step m => t y.1 y.2.val) (fun y => t y.1 (y.2.val+1))
        from fun _ e => by subst_vars; exact ht) _ eq
  have hv : P E (fun x => t x (n x)) := it.congr (fun x => by simp [ones])
  exact P.snd (f := fun x => ones (n x)) (P.snd (f := E) hv)

end Stitch.Tape
