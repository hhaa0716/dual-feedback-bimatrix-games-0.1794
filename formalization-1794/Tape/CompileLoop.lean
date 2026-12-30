import Tape.CompileCore
import Tape.CompileSplit

/-! A loop counter occupies one private stack. Its payload may be reversed
during splitting, since only its length is used. Each iteration consumes
one bit and runs the compiled body in its own scratch space. -/
namespace Stitch.Tape
open Uniform Function

private theorem walk {K : Type} [DecidableEq K] (i a : K) (c : Cmd K)
    (s : Store K) (u : W) (f : ℕ → W) (t : ℕ)
    (h : ∀ j, j < u.length → ∀ v : W,
      Runs c (update (update s i (f j)) a v) (update (update s i (f (j+1))) a v) t) :
    Runs (.loop a (.seq (.pop a) c))
      (update (update s i (f 0)) a u) (update (update s i (f u.length)) a [])
      (u.length * (t+2) + 1) := by
  induction u generalizing f with
  | nil =>
    simp only [List.length_nil, zero_mul, zero_add]
    exact .done (by simp)
  | cons b u ih =>
    have hp : Runs (.pop a) (update (update s i (f 0)) a (b :: u))
        (update (update s i (f 0)) a u) 1 := by
      have hh := Runs.pop (s := update (update s i (f 0)) a (b :: u)) (k := a)
      simpa using hh
    have h0 := h 0 (by simp) u
    have tail := ih (fun j => f (j+1)) (fun j hj => h (j+1) (by simpa using hj))
    exact (Runs.more (by simp) (.seq hp h0) tail).up (by rw [List.length_cons, Nat.succ_mul]; omega)

private theorem loop_charge {B n k l t : ℕ} (e : l + 1 + k*(n+1) ≤ t) :
    10*l+10 + (k*(B*(n+1)+2)+1) ≤ (B+10)*(t+1) := by
  have hb : B*(n+1)+2 ≤ (B+10)*(n+1) := by rw [Nat.add_mul]; omega
  have he := Nat.mul_le_mul_left k hb
  rw [Nat.mul_left_comm k (B+10)] at he
  calc
    _ ≤ 10*l+10 + ((B+10) * (k*(n+1))+1) := by omega
    _ ≤ (B+10)*(l+1+k*(n+1)+1) := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]
      omega
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

theorem implements_loop {p : Prog} (hp : Implements p) : Implements (.loop p) := by
  obtain ⟨d,B,hp⟩ := hp
  refine ⟨d+2,B+10,?_⟩
  intro K inst i r hf
  have hia := hf.sep d (by omega)
  have hib := hf.sep (d+1) (by omega)
  have hab : r d ≠ r (d+1) := by
    intro eq
    have := hf.inj d (by omega) (d+1) (by omega) eq
    omega
  obtain ⟨split,hsplit⟩ := splitPair i (r d) (r (d+1)) hia hib hab
  obtain ⟨body,hbody⟩ := hp i r (hf.take (by omega))
  refine ⟨.seq split (.loop (r d) (.seq (.pop (r d)) body)),?_⟩
  intro x y t h s hi hempty
  obtain ⟨u,f,n,rfl,rfl,hle,hstep⟩ := run_loop_cases h
  have first := hsplit s u (f 0) hi (hempty d (by omega)) (hempty (d+1) (by omega))
  have steps (j : ℕ) (hj : j < u.reverse.length) (v : W) :
      Runs body (update (update s i (f j)) (r d) v) (update (update s i (f (j+1))) (r d) v)
        (B*(n+1)) := by
    have he (k : ℕ) (hk : k < d) : update (update s i (f j)) (r d) v (r k) = [] := by
      have ka : r k ≠ r d := by
        intro eq
        have := hf.inj k (by omega) d (by omega) eq
        omega
      rw [update_of_ne ka, update_of_ne (hf.sep k (by omega)).symm]
      exact hempty k (by omega)
    have hb := hbody (hstep j (by simpa using hj)) (update (update s i (f j)) (r d) v) (by simp [hia]) he
    rw [update_comm hia.symm, update_idem] at hb
    exact hb
  have run := walk i (r d) body s u.reverse f (B*(n+1)) steps
  have clear : update s (r d) [] = s := by
    rw [← hempty d (by omega), update_eq_self]
  have clear' : update (update s i (f u.length)) (r d) [] = update s i (f u.length) := by
    rw [update_comm hia,clear]
  rw [List.length_reverse, clear'] at run
  exact (first.seq run).up (loop_charge hle)

#print axioms implements_loop

end Stitch.Tape
