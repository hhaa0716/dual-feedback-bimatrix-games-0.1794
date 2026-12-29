import Uniform.TMClean

/-!
# Feeding the generator the length of an arbitrary binary input

The input stack may be the eventual output stack. Scanning it takes exactly
one loop test, one pop and one push per bit, followed by the last loop test.
-/

namespace Stitch.Uniform
open Turing Function Polynomial

variable {K : Type} [DecidableEq K]

def scan (i j : K) : Cmd K := .loop j (.seq (.pop j) (.push i true))

private theorem scan_aux (i j : K) (hij : i ≠ j) (x : List Bool)
    (s : Store K) (hx : s j = x) :
    Runs (scan i j) s (update (update s j []) i (List.replicate x.length true ++ s i))
      (x.length * 3 + 1) := by
  induction x generalizing s with
  | nil =>
    have h : update s j [] = s := by rw [← hx, update_eq_self]
    simp [h]
    exact .done hx
  | cons b x ih =>
    let t := update (update s j x) i (true :: s i)
    have hstep : Runs (.seq (.pop j) (.push i true)) s t 2 := by
      have h := Runs.seq (Runs.pop (s := s) (k := j)) (Runs.push (k := i) (b := true))
      simpa [t,hx,hij] using h
    have tail := ih t (by simp [t,hij.symm])
    have heq : update (update t j []) i (List.replicate x.length true ++ t i) =
        update (update s j []) i (List.replicate (b :: x).length true ++ s i) := by
      rw [List.length_cons,List.replicate_add]
      simp [t, update_comm hij]
    rw [heq] at tail
    exact (Runs.more (by simp [hx]) hstep tail).up (by simp; omega)

theorem scan_runs (i j : K) (hij : i ≠ j) (x : List Bool) :
    Runs (scan i j) (isolated j x) (isolated i (List.replicate x.length true))
      (x.length * 3 + 1) := by
  have h := scan_aux i j hij x (isolated j x) (by simp [isolated])
  have heq : update (update (isolated j x) j []) i
      (List.replicate x.length true ++ isolated j x i) = isolated i (List.replicate x.length true) := by
    funext k
    by_cases hi : k = i
    · simp [hi,isolated,hij]
    by_cases hj : k = j
    · simp [hj,isolated,hij.symm]
    simp [hi,hj,isolated]
  rwa [heq] at h

/-- Generate from any bit string, with the output depending only on its length. -/
def RawPolytime (f : ℕ → List Bool) : Prop :=
  ∃ A : TM2ComputableInPolyTime id id (fun x : List Bool => f x.length),
    ∀ k, Finite (A.tm.Γ k)

theorem raw_generator [Fintype K] (i o j : K) (hij : i ≠ j) (p : Cmd K) (P : Polynomial ℕ)
    (f : ℕ → List Bool)
    (h : ∀ n, ∃ t, Runs p (isolated i (List.replicate n true)) t (P.eval n) ∧ t o = f n) :
    RawPolytime f := by
  apply compile_poly j o (.seq (scan i j) p) (X*3 + 1 + P) id (fun x : List Bool => f x.length)
  intro x
  obtain ⟨t,hr,he⟩ := h x.length
  refine ⟨t,?_,he⟩
  simp only [id,eval_add,eval_mul,eval_X,eval_ofNat,eval_one]
  exact (scan_runs i j hij x).seq hr

#print axioms raw_generator
end Stitch.Uniform
