import Uniform.Rep

namespace Stitch.Uniform
open Fixed

variable {X : Type} {E : Ctx X} {m : X → ℕ}

private theorem pack_eq {n : ℕ} (f : Fin n → List Bool) : Code.pack f = concat f := by
  induction n with
  | zero => simp [Code.pack,concat]
  | succ n ih => rw [Code.pack, ih]; simp [concat,List.ofFn_succ]

theorem Bits.pack {f : ∀ x, Fin (m x) → List Bool} (hm : Num E m)
    (hb : Bits (extend E m) (fun y => f y.1 y.2)) : Bits E (fun x => Code.pack (f x)) :=
  (Bits.loop (f := f) hm hb).congr fun _ => (pack_eq _).symm

theorem Bits.unary (hm : Num E m) : Bits E (fun x => Code.unary (m x)) :=
  (Bits.replicate hm true).append (Bits.const [false])

theorem Bits.padded {n i : X → ℕ} (hn : Num E n) (hi : Num E i) :
    Bits E (fun x => Code.unary (i x) ++ List.replicate (n x - i x) false) :=
  (Bits.unary hi).append (Bits.replicate (hn.sub hi) false)

theorem Rep.atom (hm : Num E m) : Rep E (fun x => (E.input x (m x) : ℝ)) :=
  ⟨fun x => .atom (m x),0,(Bits.const [false,false,false,false]).append (Bits.unary hm),
    fun _ => trivial,fun _ => rfl⟩

theorem vector {a : ∀ x, Fin (m x) → ℝ} (hm : Num E m) (h : Arr E m a) :
    ∃ (f : ∀ x, Fin (m x) → Code) (d : ℕ),
      Bits E (fun x => Code.pack (fun i => (f x i).encode)) ∧
      (∀ x i, Shallow d (f x i)) ∧ ∀ x i, ((f x i).eval (E.input x) : ℝ) = a x i := by
  obtain ⟨c,d,hc,hd,hv⟩ := h (weaken E m) (fun y => y.2) (here E m)
  let f := fun x (i : Fin (m x)) => c ⟨x,i⟩
  exact ⟨f,d,Bits.pack (f := fun x i => (f x i).encode) hm hc,fun x i => hd ⟨x,i⟩,
    fun x i => hv ⟨x,i⟩⟩

theorem Rep.total {a : ∀ x, Fin (m x) → ℝ} (hm : Num E m) (h : Arr E m a) :
    Rep E (fun x => ∑ i, a x i) := by
  obtain ⟨f,d,hc,hd,hv⟩ := vector hm h
  refine ⟨fun x => Code.total (m x) (f x), d+1,?_,?_,?_⟩
  · exact (Bits.const [false,true,true,true]).append ((Bits.unary hm).append hc)
  · intro x; rw [Shallow]; exact hd x
  · intro x; rw [Code.eval, Rat.cast_sum]; exact Finset.sum_congr rfl (fun i _ => hv x i)

theorem Rep.nat (hm : Num E m) : Rep E (fun x => (m x : ℝ)) :=
  (Rep.total (a := fun x _ => 1) hm (by intro Y D g s i hi; exact one)).congr (fun x => by simp)

theorem Rep.best [∀ x, NeZero (m x)] {a : ∀ x, Fin (m x) → ℝ} {v : X → ℝ}
    (hm : Num E m) (h : Arr E m a)
    (hv : ∀ x, (∃ i, v x = a x i) ∧ ∀ i, a x i ≤ v x) : Rep E v := by
  obtain ⟨f,d,hc,hd,he⟩ := vector hm h
  refine ⟨fun x => Code.best (m x) 0 (f x), d+1,?_,?_,?_⟩
  · exact (Bits.const [true,false,false,false]).append
      (((Bits.unary hm).append (Bits.padded hm (Num.const 0))).append hc)
  · intro x; rw [Shallow]; exact hd x
  · intro x
    rw [Code.eval]
    let F := fun i => (f x i).eval (E.input x)
    apply le_antisymm
    · obtain ⟨i,_,hmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty F
      rw [hmax]
      exact (he x i).le.trans ((hv x).2 i)
    · obtain ⟨i,hi⟩ := (hv x).1
      rw [hi, ← he x i, Rat.cast_le]
      exact Finset.le_sup' F (Finset.mem_univ i)

end Stitch.Uniform
