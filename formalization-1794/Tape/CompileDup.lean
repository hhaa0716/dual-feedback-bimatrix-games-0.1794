import Tape.CompileDrain

/-! Duplicate a bit string while preserving the source register and all
other registers. The temporary stack is returned empty. -/
namespace Stitch.Tape
open Uniform Function

variable {K : Type} [DecidableEq K]

private def putBoth (i a b : K) (v : Bool) : Cmd K :=
  .seq (.pop b) (.seq (.push i v) (.push a v))

private def copyStep (i a b : K) : Cmd K :=
  .cond b (fun e => e.getD false) (putBoth i a b true) (putBoth i a b false)

private theorem copyStep_run (i a b : K) (hia : i ≠ a) (hib : i ≠ b) (hab : a ≠ b)
    (s : Store K) (v : Bool) (x : W) (hx : s b = v :: x) :
    Runs (copyStep i a b) s
      (update (update (update s b x) i (v :: s i)) a (v :: s a)) 4 := by
  have h : Runs (putBoth i a b v) s
      (update (update (update s b x) i (v :: s i)) a (v :: s a)) 3 := by
    have hh := Runs.seq (Runs.pop (k := b) (s := s))
      (Runs.seq (Runs.push (k := i) (b := v)) (Runs.push (k := a) (b := v)))
    simpa [putBoth,hx,hia.symm,hib,hab] using hh
  cases v with
  | false => exact .no (by simp [hx]) h
  | true => exact .yes (by simp [hx]) h

private theorem copyLoop_run (i a b : K) (hia : i ≠ a) (hib : i ≠ b) (hab : a ≠ b)
    (s : Store K) (x : W) (hx : s b = x) :
    Runs (.loop b (copyStep i a b)) s
      (update (update (update s b []) i (x.reverse ++ s i)) a (x.reverse ++ s a))
      (5*x.length + 1) := by
  induction x generalizing s with
  | nil =>
    have h : update s b [] = s := by rw [← hx, update_eq_self]
    simp [h]
    exact .done hx
  | cons v x ih =>
    let t := update (update (update s b x) i (v :: s i)) a (v :: s a)
    have hs := copyStep_run i a b hia hib hab s v x hx
    have ht := ih t (by simp [t,hab.symm,hib.symm])
    have eq : update (update (update t b []) i (x.reverse ++ t i)) a (x.reverse ++ t a) =
        update (update (update s b []) i ((v :: x).reverse ++ s i)) a
          ((v :: x).reverse ++ s a) := by
      funext k
      by_cases ka : k = a
      · simp [t,ka]
      by_cases ki : k = i
      · simp [t,ki,hia]
      by_cases kb : k = b
      · simp [kb,hab.symm,hib.symm]
      simp [t,ka,ki,kb]
    rw [eq] at ht
    exact (Runs.more (by simp [hx]) hs ht).up (by simp; omega)

theorem dupStack (i a b : K) (hia : i ≠ a) (hib : i ≠ b) (hab : a ≠ b) :
    ∃ c : Cmd K, ∀ (s : Store K) (x : W), s i = x → s a = [] → s b = [] →
      Runs c s (update s a x) (20*x.length + 20) := by
  obtain ⟨c,hr⟩ := drainRev i b hib
  refine ⟨.seq c (.loop b (copyStep i a b)), ?_⟩
  intro s x hx ha hb
  have move := hr s x hx
  let t := update (update s i []) b (x.reverse ++ s b)
  have copy := copyLoop_run i a b hia hib hab t x.reverse (by simp [t,hb])
  have eq : update (update (update t b []) i (x.reverse.reverse ++ t i)) a
        (x.reverse.reverse ++ t a) = update s a x := by
    funext k
    by_cases ka : k = a
    · simp [t,ka,hab,hia.symm,ha]
    by_cases ki : k = i
    · simp [t,ki,hia,hib,hx]
    by_cases kb : k = b
    · simp [kb,hab.symm,hib.symm,hb]
    simp [t,ka,ki,kb]
  rw [eq] at copy
  exact (move.seq copy).up (by simp; omega)

#print axioms dupStack
end Stitch.Tape
