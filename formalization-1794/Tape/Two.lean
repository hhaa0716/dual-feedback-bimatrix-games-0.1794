import Tape.Compile
import Tape.Iter

/-!
# Starting the word machine on two separate input stacks

The framed input is built on the second input stack. A single auxiliary stack
holds the reversal of the first word. Both framing passes are included in
the time bound, evaluated at the sum of the original bit lengths.
-/
namespace Stitch.Tape
open Uniform Function

private theorem pairPrep {K : Type} [DecidableEq K]
    (i j z : K) (hij : i ≠ j) (hiz : i ≠ z) (hjz : j ≠ z) :
    ∃ c : Cmd K, ∀ x y : W, Runs c (update (isolated i x) j y)
      (isolated j (pair x y)) (20*x.length + 20) := by
  obtain ⟨rev,hrev⟩ := drainRev i z hiz
  obtain ⟨put,hput⟩ := drainPair z j hjz.symm
  refine ⟨.seq rev put,?_⟩
  intro x y
  let s := update (isolated i x) j y
  have ha := hrev s x (by simp [s,isolated,hij])
  let t := update (update s i []) z (x.reverse ++ s z)
  have hb := hput t x (by simp [t,s,isolated,hjz.symm,hiz.symm])
  have eq : update (update t z []) j (pair x (t j)) = isolated j (pair x y) := by
    funext k
    by_cases h : k = j
    · simp [h,t,s,isolated,hjz,hij.symm]
    by_cases hk : k = z
    · simp [hk,isolated,hjz.symm]
    by_cases hi : k = i
    · simp [hi,t,isolated,hij,hiz]
    simp [t,s,isolated,h,hk,hi]
  rw [eq] at hb
  exact (ha.seq hb).up (by omega)

/-- Both inputs are literal words on different stacks. The second stack
becomes the output and all other stacks are blank when the machine stops. -/
theorem P.two_clean {X : Type} {a b f : X → W} (h : P (fun x => pair (a x) (b x)) f) :
    ∃ (k : ℕ) (i j : Fin k) (c : Cmd (Fin k)) (q : Polynomial ℕ), i ≠ j ∧ ∀ x,
    Runs c (update (isolated i (a x)) j (b x)) (isolated j (f x))
      (q.eval ((a x).length + (b x).length)) := by
  obtain ⟨p,Q,hr⟩ := h
  obtain ⟨d,B,hp⟩ := implements p
  let i : Fin (d+3) := ⟨0,by omega⟩
  let j : Fin (d+3) := ⟨1,by omega⟩
  let z : Fin (d+3) := ⟨2,by omega⟩
  let r : ℕ → Fin (d+3) := fun k => ⟨if k < d then k+3 else 0,by split <;> omega⟩
  have hij : i ≠ j := by simp [i,j]
  have hiz : i ≠ z := by simp [i,z]
  have hjz : j ≠ z := by simp [j,z]
  have hf : Fresh j r d := by
    constructor
    · intro k hk eq
      have := congrArg Fin.val eq
      simp [j,r,hk] at this
    · intro k hk l hl eq
      have := congrArg Fin.val eq
      simpa [r,hk,hl] using this
  obtain ⟨c,hc⟩ := hp j r hf
  obtain ⟨pre,hpre⟩ := pairPrep i j z hij hiz hjz
  let N := Polynomial.X (R := ℕ)
  refine ⟨d+3,i,j,.seq pre c,20*N + 20 + Polynomial.C B * (Q.comp (2*N+1) + 1),hij,?_⟩
  intro x
  let s := isolated j (pair (a x) (b x))
  have run := hc (hr x) s (by simp [s,isolated])
    (fun k hk => by simp [s,isolated,(hf.sep k hk).symm])
  have eq : update s j (f x) = isolated j (f x) := by
    funext k
    by_cases hj : k = j <;> simp [s,isolated,hj]
  rw [eq] at run
  refine ((hpre (a x) (b x)).seq run).up ?_
  simp only [N, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one]
  refine Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ (Nat.add_le_add_right ?_ _))
  apply mono
  rw [pair_length]
  omega

theorem P.toTwo {X : Type} {a b f : X → W} (h : P (fun x => pair (a x) (b x)) f) :
    ∃ (k : ℕ) (i j o : Fin k) (c : Cmd (Fin k)) (q : Polynomial ℕ), i ≠ j ∧ ∀ x,
    ∃ t, Runs c (update (isolated i (a x)) j (b x)) t
      (q.eval ((a x).length + (b x).length)) ∧ t o = f x := by
  obtain ⟨k,i,j,c,q,hij,hc⟩ := h.two_clean
  exact ⟨k,i,j,j,c,q,hij,fun x => ⟨_,hc x,by simp [isolated]⟩⟩

#print axioms P.two_clean
#print axioms P.toTwo
end Stitch.Tape
