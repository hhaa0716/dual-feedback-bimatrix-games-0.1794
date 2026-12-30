import Tape.CompileCore
import Tape.CompileDup
import Tape.Base

/-!
A fork shares the subprograms' scratch space. One additional stack
receives a copy for the first branch, and another reverses that result
before framing it on top of the second output.
-/
namespace Stitch.Tape
open Uniform Function

theorem implements_fork {p q : Prog} (hp : Implements p) (hq : Implements q) :
    Implements (.fork p q) := by
  obtain ⟨d₁,A,hp⟩ := hp
  obtain ⟨d₂,B,hq⟩ := hq
  let d := d₁ + d₂
  refine ⟨d+2,A+B+40,?_⟩
  intro K inst i r hf
  let a := r d
  let b := r (d+1)
  have hia : i ≠ a := hf.sep d (by omega)
  have hib : i ≠ b := hf.sep (d+1) (by omega)
  have hab : a ≠ b := by
    intro h
    have := hf.inj d (by omega) (d+1) (by omega) h
    omega
  have hua (j : ℕ) (hj : j < d) : r j ≠ a := by
    intro h
    have := hf.inj j (by omega) d (by omega) h
    omega
  have hf₁ : Fresh a r d₁ :=
    ⟨fun j hj => (hua j (by omega)).symm, (hf.take (m := d₁) (by omega)).inj⟩
  obtain ⟨cp,hcp⟩ := hp a r hf₁
  obtain ⟨cq,hcq⟩ := hq i r (hf.take (by omega))
  obtain ⟨dup,hdup⟩ := dupStack i a b hia hib hab
  obtain ⟨rev,hrev⟩ := drainRev a b hab
  obtain ⟨put,hput⟩ := drainPair b i hib.symm
  refine ⟨.seq (.seq (.seq (.seq dup cp) cq) rev) put,?_⟩
  intro x y t h s hi he
  obtain ⟨k,ht,hk⟩ := instruction h
  unfold Instruction at hk
  obtain ⟨u,v,n,m,rfl,rfl,hu,hv⟩ := hk
  have ha : s a = [] := he d (by omega)
  have hb : s b = [] := he (d+1) (by omega)
  have f (z : W) (j : ℕ) (hj : j < d) : update s a z (r j) = [] := by
    rw [update_of_ne (hua j hj)]
    exact he j (by omega)
  have start := hdup s x hi ha hb
  have left := hcp hu (update s a x) (by simp) (fun j hj => f x j (by omega))
  rw [update_idem] at left
  have right := hcq hv (update s a u) (by simp [hia,hi]) (fun j hj => f u j (by omega))
  let z := update (update s a u) i v
  have back := hrev z u (by simp [z,hia.symm])
  let z' := update (update z a []) b (u.reverse ++ z b)
  have last := hput z' u (by simp [z',z,hib.symm,hab.symm,hb])
  have eq : update (update z' b []) i (pair u (z' i)) = update s i (pair u v) := by
    funext j
    by_cases ji : j = i
    · simp [ji,z',z,hib,hia]
    by_cases ja : j = a
    · simp [ja,z',hab,hia.symm,ha]
    by_cases jb : j = b
    · simp [jb,hib.symm,hb]
    simp [z',z,ji,ja,jb]
  rw [eq] at last
  refine ((((start.seq left).seq right).seq back).seq last).up ?_
  have hm := Nat.mul_le_mul_left B (show m+1 ≤ t+1 by omega)
  have hn := Nat.mul_le_mul_left A (show n+1 ≤ t+1 by omega)
  have hx := hu.lengths
  rw [Nat.add_mul, Nat.add_mul]
  omega

#print axioms implements_fork
end Stitch.Tape
