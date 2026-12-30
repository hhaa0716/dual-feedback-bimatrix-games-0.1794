import Tape.Core

/-!
# Moving a word between two stacks

The transfer can mark each bit with a leading one. In that mode an initial
zero separates the moved word from the previous destination contents.
-/
namespace Stitch.Tape
open Uniform Function

variable {K : Type} [DecidableEq K]

private def fragment (tag bit : Bool) : W :=
  if tag then [true,bit] else [bit]

private def transferBit (a i : K) (tag b : Bool) : Cmd K :=
  .seq (.pop a) (.seq (.push i b) (if tag then .push i true else .skip))

private def transfer (a i : K) (tag : Bool) : Cmd K :=
  .loop a (.cond a (fun v => v.getD false)
    (transferBit a i tag true) (transferBit a i tag false))

private theorem transferBit_run (a i : K) (hai : a ≠ i) (tag b : Bool) (s : Store K) :
    Runs (transferBit a i tag b) s
      (update (update s a (s a).tail) i (fragment tag b ++ s i)) 3 := by
  cases tag
  · have hr := Runs.seq (Runs.pop (k := a) (s := s))
      (Runs.seq (Runs.push (k := i) (b := b)) Runs.skip)
    simpa [transferBit,fragment,hai.symm] using hr
  · have hr := Runs.seq (Runs.pop (k := a) (s := s))
      (Runs.seq (Runs.push (k := i) (b := b)) (Runs.push (k := i) (b := true)))
    simpa [transferBit,fragment,hai.symm] using hr

private theorem transfer_run (a i : K) (hai : a ≠ i) (tag : Bool) (s : Store K)
    (x : W) (hx : s a = x) :
    Runs (transfer a i tag) s
      (update (update s a []) i (x.reverse.flatMap (fragment tag) ++ s i))
      (5*x.length+1) := by
  induction x generalizing s with
  | nil =>
    have e : update s a [] = s := by rw [← hx, update_eq_self]
    simp [e]
    exact .done hx
  | cons b x ih =>
    let t := update (update s a (s a).tail) i (fragment tag b ++ s i)
    have step : Runs (.cond a (fun v => v.getD false)
        (transferBit a i tag true) (transferBit a i tag false)) s t 4 := by
      cases b
      · exact .no (by simp [hx]) (transferBit_run a i hai tag false s)
      · exact .yes (by simp [hx]) (transferBit_run a i hai tag true s)
    have rest := ih t (by simp [t,hx,hai])
    have e : update (update t a []) i (x.reverse.flatMap (fragment tag) ++ t i) =
        update (update s a []) i ((b::x).reverse.flatMap (fragment tag) ++ s i) := by
      simp [t,update_comm hai.symm,List.reverse_cons,List.flatMap_append]
    rw [e] at rest
    exact (Runs.more (by simp [hx]) step rest).up (by simp; omega)

theorem drainPair (a i : K) (hai : a ≠ i) :
    ∃ c : Cmd K, ∀ (s : Store K) (x : W), s a = x.reverse →
      Runs c s (update (update s a []) i (pair x (s i))) (10*x.length+10) := by
  refine ⟨.seq (.push i false) (transfer a i true), ?_⟩
  intro s x hx
  have rest := transfer_run a i hai true (update s i (false :: s i)) x.reverse
    (by simp [hx,hai])
  rw [List.reverse_reverse,List.length_reverse,update_self,update_comm hai.symm,update_idem]
    at rest
  exact (Runs.seq Runs.push rest).up (by omega)

theorem drainRev (a i : K) (hai : a ≠ i) :
    ∃ c : Cmd K, ∀ (s : Store K) (x : W), s a = x →
      Runs c s (update (update s a []) i (x.reverse ++ s i)) (10*x.length+10) := by
  refine ⟨transfer a i false, ?_⟩
  intro s x hx
  have h := transfer_run a i hai false s x hx
  have e (l : W) : l.flatMap (fragment false) = l := by
    induction l with
    | nil => rfl
    | cons b l ih => rw [List.flatMap_cons,ih]; rfl
  rw [e] at h
  exact h.up (by omega)

theorem eraseStack (i : K) :
    ∃ c : Cmd K, ∀ s : Store K, Runs c s (update s i []) (2*(s i).length+1) := by
  refine ⟨.loop i (.pop i), ?_⟩
  intro s
  generalize hx : s i = x
  induction x generalizing s with
  | nil =>
    have e : update s i [] = s := by rw [← hx,update_eq_self]
    rw [e]
    exact .done hx
  | cons b x ih =>
    have h := ih (update s i (s i).tail) (by simp [hx])
    rw [update_idem] at h
    exact (Runs.more (by simp [hx]) Runs.pop h).up (by simp; omega)

#print axioms drainPair
#print axioms drainRev
#print axioms eraseStack
end Stitch.Tape
