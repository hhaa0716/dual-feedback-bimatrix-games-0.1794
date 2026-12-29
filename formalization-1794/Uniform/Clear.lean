import Uniform.TM
import Mathlib.Data.Finset.Erase

/-! The TM2 output convention requires all other stacks to be empty.
A single pop loop per auxiliary stack suffices. Only the finite control
and the initial and terminal stack numbers determine this suffix. -/
namespace Stitch.Uniform

variable {K : Type} [DecidableEq K]

theorem Runs.stack_length {p : Cmd K} {s t : Store K} {n : ℕ}
    (h : Runs p s t n) (j : K) : (t j).length ≤ (s j).length + n := by
  induction h with
  | skip => omega
  | @push s k b =>
    by_cases e : j = k
    · simp [e]
    · simp [Function.update_of_ne e]
  | @pop s k =>
    by_cases e : j = k
    · simp [e]
      omega
    · simp [Function.update_of_ne e]
  | seq _ _ ha hb => omega
  | yes _ _ ha => omega
  | no _ _ ha => omega
  | done => omega
  | more _ _ _ ha hb => omega
  | up _ _ ha => omega

private theorem erase_one (s : Store K) (k : K) :
    Runs (.loop k (.pop k)) s (Function.update s k []) (2*(s k).length + 1) := by
  suffices ∀ (l : List Bool) (r : Store K), r k = l →
      Runs (.loop k (.pop k)) r (Function.update r k []) (2*l.length + 1) from
    this _ s rfl
  intro l
  induction l with
  | nil =>
    intro r hr
    rw [← hr,Function.update_eq_self,hr]
    exact .done hr
  | cons x xs ih =>
    intro r hr
    have hne : r k ≠ [] := by simp [hr]
    have hrec := ih (Function.update r k (r k).tail) (by simp [hr])
    rw [Function.update_idem] at hrec
    exact (.up (.more hne .pop hrec) (by simp; omega))

private def clearAll : List K → Cmd K
  | [] => .skip
  | k :: l => .seq (.loop k (.pop k)) (clearAll l)

private theorem clearAll_spec (l : List K) (s : Store K) (b : ℕ)
    (h : ∀ j, (s j).length ≤ b) :
    Runs (clearAll l) s (fun j => if j ∈ l then [] else s j) (l.length*(2*b+1)+1) := by
  induction l generalizing s with
  | nil =>
    simp only [clearAll, List.not_mem_nil, if_false, List.length_nil, zero_mul, zero_add]
    exact .skip
  | cons k l ih =>
    let r := Function.update s k []
    have hr : ∀ j, (r j).length ≤ b := by
      intro j
      by_cases e : j = k
      · simp [e,r]
      · simpa [r,Function.update_of_ne e] using h j
    have hh := ih r hr
    have eq : (fun j => if j ∈ l then [] else r j) =
        (fun j => if j ∈ k :: l then [] else s j) := by
      funext j
      by_cases e : j = k
      · simp [e,r]
      · simp [e,r]
    rw [eq] at hh
    apply Runs.up (Runs.seq (erase_one s k) hh)
    rw [List.length_cons, Nat.succ_mul l.length]
    have := h k
    omega

theorem cleanup [Fintype K] (i o : K) (p : Cmd K) (P : Polynomial ℕ) :
    ∃ q : Cmd K, ∃ Q : Polynomial ℕ, ∀ (a : List Bool) (t : Store K),
      Runs p (isolated i a) t (P.eval a.length) →
      Runs q (isolated i a) (isolated o (t o)) (Q.eval a.length) := by
  let l := (Finset.univ.erase o).toList
  refine ⟨.seq p (clearAll l),
    P + (Polynomial.C l.length * (2*(Polynomial.X + P) + 1) + 1), ?_⟩
  intro a t h
  have hb (j : K) : (t j).length ≤ a.length + P.eval a.length := by
    refine (h.stack_length j).trans (Nat.add_le_add_right ?_ _)
    unfold isolated
    split <;> simp
  have eq : (fun j => if j ∈ l then [] else t j) = isolated o (t o) := by
    funext j
    by_cases e : j = o <;> simp [isolated,l,e]
  have hh := clearAll_spec l t _ hb
  rw [eq] at hh
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_ofNat]
  exact .seq h hh

#print axioms cleanup
end Stitch.Uniform
