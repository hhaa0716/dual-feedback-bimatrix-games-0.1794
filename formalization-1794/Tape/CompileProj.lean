import Tape.CompileCore
import Tape.CompileSplit
import Tape.CompileDrain

/-! Pair projections restore both scratch stacks and leave only the chosen
word on the active stack. -/
namespace Stitch.Tape
open Uniform Function

private theorem proj_length (x y : W) :
    (pair x y).length = 2*x.length + y.length + 1 := by
  induction x with
  | nil => simp [pair]
  | cons b x ih =>
    have eq : pair (b :: x) y = true :: b :: pair x y := by simp [pair]
    rw [eq]
    simp only [List.length_cons]
    omega

private theorem proj_sep {K : Type} {i : K} {r : ℕ → K}
    (h : Fresh i r 2) : i ≠ r 0 ∧ i ≠ r 1 ∧ r 0 ≠ r 1 :=
  ⟨h.sep 0 (by decide), h.sep 1 (by decide),
    fun e => Nat.zero_ne_one (h.inj 0 (by decide) 1 (by decide) e)⟩

theorem implements_fst : Implements .fst := by
  refine ⟨2,40,?_⟩
  intro K _ i r hf
  obtain ⟨ha,hb,hab⟩ := proj_sep hf
  obtain ⟨c,hc⟩ := splitPair i (r 0) (r 1) ha hb hab
  obtain ⟨d,hd⟩ := eraseStack i
  obtain ⟨e,he⟩ := drainRev (r 0) i ha.symm
  refine ⟨.seq c (.seq d e),?_⟩
  intro x y n h s hs hr
  obtain ⟨k,hk,hi⟩ := instruction h
  unfold Instruction at hi
  obtain ⟨z,rfl,rfl⟩ := hi
  let t := update (update s i z) (r 0) y.reverse
  have h₁ := hc s y z hs (hr 0 (by decide)) (hr 1 (by decide))
  have h₂ := hd t
  have h₃ := he (update t i []) y.reverse (by simp [t,ha.symm])
  have h₀ : update s (r 0) [] = s := by rw [← hr 0 (by decide), update_eq_self]
  have run := h₁.seq (h₂.seq h₃)
  have eq : update (update (update t i []) (r 0) []) i
      (y.reverse.reverse ++ update t i [] i) = update s i y := by
    simp [t,update_comm ha,h₀]
  rw [eq,show t i = z by simp [t,ha],List.length_reverse] at run
  apply run.up
  rw [proj_length] at hk ⊢
  omega

theorem implements_snd : Implements .snd := by
  refine ⟨2,40,?_⟩
  intro K _ i r hf
  obtain ⟨ha,hb,hab⟩ := proj_sep hf
  obtain ⟨c,hc⟩ := splitPair i (r 0) (r 1) ha hb hab
  obtain ⟨d,hd⟩ := eraseStack (r 0)
  refine ⟨.seq c d,?_⟩
  intro x y n h s hs hr
  obtain ⟨k,hk,hi⟩ := instruction h
  unfold Instruction at hi
  obtain ⟨z,rfl,rfl⟩ := hi
  have h₁ := hc s z y hs (hr 0 (by decide)) (hr 1 (by decide))
  have h₂ := hd (update (update s i y) (r 0) z.reverse)
  have h₀ : update s (r 0) [] = s := by rw [← hr 0 (by decide), update_eq_self]
  have run := h₁.seq h₂
  rw [update_self,List.length_reverse,update_idem,update_comm ha,h₀] at run
  apply run.up
  rw [proj_length] at hk ⊢
  omega

#print axioms implements_fst
#print axioms implements_snd
end Stitch.Tape
