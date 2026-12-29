import Uniform.TM

/-! Embedding a program in a larger collection of stacks preserves its
transition budget. All stacks outside the image stay empty. -/
namespace Stitch.Uniform

variable {K L : Type}

def Cmd.rename (p : Cmd K) (f : K → L) : Cmd L :=
  match p with
  | .skip => .skip
  | .push k b => .push (f k) b
  | .pop k => .pop (f k)
  | .seq p q => .seq (p.rename f) (q.rename f)
  | .cond k test p q => .cond (f k) test (p.rename f) (q.rename f)
  | .loop k p => .loop (f k) (p.rename f)

noncomputable def expand (f : K → L) (s : Store K) : Store L := by
  classical
  exact fun i => if h : ∃ k, f k = i then s h.choose else []

theorem expand_apply (f : K → L) (hf : Function.Injective f) (s : Store K) (k : K) :
    expand f s (f k) = s k := by
  have h : ∃ i, f i = f k := ⟨k,rfl⟩
  rw [expand, dif_pos h, hf h.choose_spec]

private theorem expand_out (f : K → L) (s : Store K) {i : L}
    (h : ¬ ∃ k, f k = i) : expand f s i = [] := by
  rw [expand, dif_neg h]

variable [DecidableEq K] [DecidableEq L]

theorem expand_update (f : K → L) (hf : Function.Injective f) (s : Store K)
    (k : K) (w : List Bool) :
    expand f (Function.update s k w) = Function.update (expand f s) (f k) w := by
  funext i
  by_cases h : ∃ j, f j = i
  · obtain ⟨j,rfl⟩ := h
    by_cases he : j = k
    · subst j
      rw [expand_apply f hf, Function.update_self, Function.update_self]
    · rw [expand_apply f hf, Function.update_of_ne he,
        Function.update_of_ne (hf.ne he), expand_apply f hf]
  · have he : i ≠ f k := fun e => h ⟨k,e.symm⟩
    rw [expand_out f _ h, Function.update_of_ne he, expand_out f _ h]

theorem expand_isolated (f : K → L) (hf : Function.Injective f) (k : K) (w : List Bool) :
    expand f (isolated k w) = isolated (f k) w := by
  funext i
  by_cases h : ∃ j, f j = i
  · obtain ⟨j,rfl⟩ := h
    rw [expand_apply f hf]
    simp [isolated, hf.eq_iff]
  · have he : i ≠ f k := fun e => h ⟨k,e.symm⟩
    rw [expand_out f _ h, isolated, if_neg he]

theorem Runs.rename {p : Cmd K} {s t : Store K} {n : ℕ} (h : Runs p s t n)
    (f : K → L) (hf : Function.Injective f) :
    Runs (p.rename f) (expand f s) (expand f t) n := by
  induction h with
  | skip => exact .skip
  | @push s k b =>
    simpa only [Cmd.rename, expand_update f hf, expand_apply f hf] using
      (Runs.push (s := expand f s) (k := f k) (b := b))
  | @pop s k =>
    simpa only [Cmd.rename, expand_update f hf, expand_apply f hf] using
      (Runs.pop (s := expand f s) (k := f k))
  | seq _ _ ia ib => exact .seq ia ib
  | yes h _ ia => exact .yes (by rw [expand_apply f hf]; exact h) ia
  | no h _ ia => exact .no (by rw [expand_apply f hf]; exact h) ia
  | done h => exact .done (by rw [expand_apply f hf]; exact h)
  | more h _ _ ia ib => exact .more (by rw [expand_apply f hf]; exact h) ia ib
  | up _ le ia => exact .up ia le

#print axioms Runs.rename
end Stitch.Uniform
