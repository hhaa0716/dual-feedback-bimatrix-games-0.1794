import Tape.CompileFork
import Tape.CompilePrim
import Tape.CompileProj
import Tape.CompileLoop

/-!
# Compiler from word programs to binary stack commands

All temporary stacks are reused across iterations and left blank on exit.
For a fixed program the compiled running time is bounded by a linear
function of its source run budget.
-/
namespace Stitch.Tape
open Uniform Function

private theorem implements_comp {p q : Prog} (hp : Implements p) (hq : Implements q) :
    Implements (.comp p q) := by
  obtain ⟨d,A,hp⟩ := hp
  obtain ⟨e,B,hq⟩ := hq
  refine ⟨d+e,A+B,?_⟩
  intro K inst i r hf
  obtain ⟨cp,hcp⟩ := hp i r (hf.take (by omega))
  obtain ⟨cq,hcq⟩ := hq i r (hf.take (by omega))
  refine ⟨.seq cp cq,?_⟩
  intro x y t h s hi he
  obtain ⟨k,ht,hk⟩ := instruction h
  unfold Instruction at hk
  obtain ⟨u,n,m,rfl,hu,hv⟩ := hk
  have first := hcp hu s hi (fun j hj => he j (by omega))
  have empty (j : ℕ) (hj : j < e) : update s i u (r j) = [] := by
    rw [update_of_ne (hf.sep j (by omega)).symm]
    exact he j (by omega)
  have second := hcq hv (update s i u) (by simp) empty
  rw [update_idem] at second
  refine (first.seq second).up ?_
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))

private theorem implements_test {p q : Prog} (f : Option Bool → Bool)
    (hp : Implements p) (hq : Implements q) : Implements (.test f p q) := by
  obtain ⟨d,A,hp⟩ := hp
  obtain ⟨e,B,hq⟩ := hq
  refine ⟨d+e,A+B+1,?_⟩
  intro K inst i r hf
  obtain ⟨cp,hcp⟩ := hp i r (hf.take (by omega))
  obtain ⟨cq,hcq⟩ := hq i r (hf.take (by omega))
  refine ⟨.cond i f cp cq,?_⟩
  intro x y t h s hi he
  obtain ⟨k,ht,hk⟩ := instruction h
  unfold Instruction at hk
  obtain ⟨n,rfl,hu⟩ := hk
  rw [Nat.add_mul,Nat.add_mul,one_mul]
  cases hf : f x.head? with
  | true =>
    simp only [hf, if_true] at hu
    have a := hcp hu s hi (fun j hj => he j (by omega))
    have b := Nat.mul_le_mul_left A (show n+1 ≤ t+1 by omega)
    exact (Runs.yes (f := f) (k := i) (by rw [hi,hf]) a).up (by omega)
  | false =>
    simp only [hf, Bool.false_eq_true, if_false] at hu
    have a := hcq hu s hi (fun j hj => he j (by omega))
    have b := Nat.mul_le_mul_left B (show n+1 ≤ t+1 by omega)
    exact (Runs.no (f := f) (k := i) (by rw [hi,hf]) a).up (by omega)

theorem implements (p : Prog) : Implements p := by
  induction p with
  | ident => exact implements_ident
  | nil => exact implements_nil
  | push b => exact implements_push b
  | pop => exact implements_pop
  | fst => exact implements_fst
  | snd => exact implements_snd
  | fork _ _ a b => exact implements_fork a b
  | comp _ _ a b => exact implements_comp a b
  | test f _ _ a b => exact implements_test f a b
  | loop _ a => exact implements_loop a

/-- Register zero serves as both input and output. The same finite program
works for every input word and every valid source cost certificate. -/
theorem compile_clean (p : Prog) :
    ∃ (k : ℕ) (i : Fin k) (c : Cmd (Fin k)) (B : ℕ), ∀ {x y n},
      Run p x y n → Runs c (isolated i x) (isolated i y) (B*(n+1)) := by
  obtain ⟨d,B,hp⟩ := implements p
  let i : Fin (d+1) := ⟨0,by omega⟩
  let r : ℕ → Fin (d+1) := fun j => ⟨if j < d then j+1 else 0, by split <;> omega⟩
  have hf : Fresh i r d := by
    constructor
    · intro j hj h
      have := congrArg Fin.val h
      simp [i,r,hj] at this
    · intro j hj k hk h
      have := congrArg Fin.val h
      simpa [r,hj,hk] using this
  obtain ⟨c,hc⟩ := hp i r hf
  refine ⟨d+1,i,c,B,?_⟩
  intro x y n h
  have a := hc h (isolated i x) (by simp [isolated])
    (fun j hj => by simp [isolated,(hf.sep j hj).symm])
  have eq : update (isolated i x) i y = isolated i y := by
    funext j
    by_cases hj : j = i <;> simp [isolated,hj]
  rwa [eq] at a

theorem compile (p : Prog) :
    ∃ (k : ℕ) (i o : Fin k) (c : Cmd (Fin k)) (A : Polynomial ℕ), ∀ {x y n},
      Run p x y n → ∃ t, Runs c (isolated i x) t (A.eval n) ∧ t o = y := by
  obtain ⟨k,i,c,B,hc⟩ := compile_clean p
  refine ⟨k,i,i,c,Polynomial.C B * (Polynomial.X + 1),?_⟩
  intro x y n h
  rw [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_add,Polynomial.eval_X,
    Polynomial.eval_one]
  exact ⟨_,hc h,by simp [isolated]⟩

#print axioms compile_clean
#print axioms compile
end Stitch.Tape
