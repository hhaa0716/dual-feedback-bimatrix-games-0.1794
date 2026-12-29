import Uniform.Template

/-! A polynomial length bound for a fixed printing template. Only the
unary sizes of the parameters vary. The body of a loop has access to
its own index as well as all outer parameters. -/
namespace Stitch.Uniform

private theorem expr_bound {k : ℕ} (a : Expr k) :
    ∃ P : Polynomial ℕ, ∀ (l : ℕ) (s : State k), (∀ i, s i ≤ l) → a.eval s ≤ P.eval l := by
  induction a with
  | const n => exact ⟨Polynomial.C n,fun _ _ _ => by simp [Expr.eval]⟩
  | var i => exact ⟨Polynomial.X,fun _ _ h => by simpa [Expr.eval] using h i⟩
  | add _ _ ih ig =>
    obtain ⟨P,hP⟩ := ih
    obtain ⟨Q,hQ⟩ := ig
    refine ⟨P+Q,fun l s h => ?_⟩
    rw [Expr.eval,Polynomial.eval_add]
    exact Nat.add_le_add (hP l s h) (hQ l s h)
  | sub _ _ ih _ =>
    obtain ⟨P,hP⟩ := ih
    refine ⟨P,fun l s h => ?_⟩
    rw [Expr.eval]
    exact (Nat.sub_le _ _).trans (hP l s h)
  | mul _ _ ih ig =>
    obtain ⟨P,hP⟩ := ih
    obtain ⟨Q,hQ⟩ := ig
    refine ⟨P*Q,fun l s h => ?_⟩
    rw [Expr.eval,Polynomial.eval_mul]
    exact Nat.mul_le_mul (hP l s h) (hQ l s h)

private theorem concat_bound {n b : ℕ} (f : Fin n → List Bool)
    (h : ∀ i, (f i).length ≤ b) : (concat f).length ≤ n*b := by
  induction n with
  | zero => simp [concat]
  | succ n ih =>
    unfold concat at *
    rw [List.ofFn_succ, List.flatten_cons, List.length_append, Nat.succ_mul, Nat.add_comm (n*b)]
    exact Nat.add_le_add (h 0) (ih (fun i => f i.succ) (fun i => h i.succ))

theorem word_bound {k : ℕ} (w : Word k) :
    ∃ P : Polynomial ℕ, ∀ (l : ℕ) (s : State k), (∀ i, s i ≤ l) →
      (w.eval s).length ≤ P.eval l := by
  induction w with
  | const b => exact ⟨Polynomial.C b.length,fun _ _ _ => by simp [Word.eval]⟩
  | append _ _ ih ig =>
    obtain ⟨P,hP⟩ := ih
    obtain ⟨Q,hQ⟩ := ig
    refine ⟨P+Q,fun l s h => ?_⟩
    rw [Word.eval, List.length_append, Polynomial.eval_add]
    exact Nat.add_le_add (hP l s h) (hQ l s h)
  | loop n body ih =>
    obtain ⟨P,hP⟩ := expr_bound n
    obtain ⟨Q,hQ⟩ := ih
    refine ⟨P * Q.comp (Polynomial.X + P),fun l s h => ?_⟩
    rw [Word.eval,Polynomial.eval_mul,Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_X]
    refine (concat_bound _ ?_).trans (Nat.mul_le_mul_right _ (hP l s h))
    intro i
    apply hQ
    intro j
    cases j using Fin.cases with
    | zero =>
      simpa using ((i.isLt.le.trans (hP l s h)).trans (Nat.le_add_left _ l))
    | succ j => simpa using (h j).trans (Nat.le_add_right _ (P.eval l))

theorem word_length (w : Word 1) :
    ∃ P : Polynomial ℕ, ∀ l : ℕ, (w.eval (fun _ => l)).length ≤ P.eval l := by
  obtain ⟨P,hP⟩ := word_bound w
  exact ⟨P,fun l => hP l _ (fun _ => le_rfl)⟩

#print axioms word_length
end Stitch.Uniform
