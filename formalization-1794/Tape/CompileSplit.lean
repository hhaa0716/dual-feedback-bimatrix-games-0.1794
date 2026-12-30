import Tape.Core

/-! Read the self-delimited first field of a pair. A one-bit flag controls
termination, leaving the suffix untouched. The field is accumulated in
reverse so the loop never traverses the suffix. -/
namespace Stitch.Tape
open Uniform Function

variable {K : Type} [DecidableEq K]

private def copyBit (i a : K) : Cmd K :=
  .cond i (fun h => h.getD false) (.push a true) (.push a false)

private theorem copyBit_run (i a : K) (s : Store K) (v : Bool) (w : W)
    (hi : s i = v :: w) :
    Runs (copyBit i a) s (update s a (v :: s a)) 2 := by
  cases v with
  | false => exact .no (by simp [hi]) .push
  | true => exact .yes (by simp [hi]) .push

private def splitBody (i a b : K) : Cmd K :=
  .cond i (fun h => h.getD false)
    (.seq (.pop i) (.seq (copyBit i a) (.pop i)))
    (.seq (.pop i) (.pop b))

private theorem splitLoop (i a b : K) (hia : i ≠ a) (hib : i ≠ b) (hab : a ≠ b)
    (s : Store K) (x y : W) (hi : s i = pair x y) (hb : s b = [true]) :
    Runs (.loop b (splitBody i a b)) s
      (update (update (update s i y) a (x.reverse ++ s a)) b []) (6*x.length+5) := by
  induction x generalizing s with
  | nil =>
    have h : Runs (splitBody i a b) s (update (update s i y) b []) 3 := by
      have hr := Runs.no (k := i) (s := s) (f := fun h => h.getD false)
        (p := Cmd.seq (.pop i) (.seq (copyBit i a) (.pop i))) (by simp [hi,pair])
        (Runs.seq (Runs.pop (k := i)) (Runs.pop (k := b)))
      simpa [splitBody,hi,pair,hib.symm,hb] using hr
    have hu : Runs (.loop b (splitBody i a b)) s (update (update s i y) b []) 5 :=
      .more (by simp [hb]) h (.done (by simp))
    simpa [update_comm hia] using hu
  | cons v x ih =>
    have hp : s i = true :: v :: pair x y := by simp [hi,pair]
    let u := update s i (v :: pair x y)
    let t := update (update s i (pair x y)) a (v :: s a)
    have hstep : Runs (splitBody i a b) s t 5 := by
      have hpop : Runs (.pop i) s u 1 := by
        simpa [u,hp] using (Runs.pop (k := i) (s := s))
      have hcopy := copyBit_run i a u v (pair x y) (by simp [u])
      have hfinish : Runs (.pop i) (update u a (v :: u a)) t 1 := by
        simpa [u,t,hia,hia.symm,update_comm hia.symm] using
          (Runs.pop (k := i) (s := update u a (v :: u a)))
      exact .yes (by simp [hp]) (.seq hpop (.seq hcopy hfinish))
    have tail := ih t (by simp [t,hia]) (by simp [t,hab.symm,hib.symm,hb])
    have eq : update (update (update t i y) a (x.reverse ++ t a)) b [] =
        update (update (update s i y) a ((v :: x).reverse ++ s a)) b [] := by
      simp [t,update_comm hia.symm]
    rw [eq] at tail
    exact (Runs.more (by simp [hb]) hstep tail).up (by simp; omega)

/-- Split a pair onto two stacks, erasing the one-bit flag on exit. -/
theorem splitPair (i a b : K) (hia : i ≠ a) (hib : i ≠ b) (hab : a ≠ b) :
    ∃ c : Cmd K, ∀ (s : Store K) (x y : W), s i = pair x y → s a = [] → s b = [] →
      Runs c s (update (update s i y) a x.reverse) (10*(pair x y).length+10) := by
  refine ⟨.seq (.push b true) (.loop b (splitBody i a b)), ?_⟩
  intro s x y hi ha hb
  have hp : Runs (.push b true) s (update s b [true]) 1 := by
    simpa [hb] using (Runs.push (s := s) (k := b) (b := true))
  have hr := splitLoop i a b hia hib hab (update s b [true]) x y
    (by simp [hib,hi]) (by simp)
  have e : update s b [] = s := by rw [← hb,update_eq_self]
  simp only [update_of_ne hab,ha,List.append_nil,update_comm hib,update_comm hab,
    update_idem,e] at hr
  apply (hp.seq hr).up
  have len : x.length ≤ (pair x y).length := by
    clear hr hp hi
    induction x with
    | nil => exact Nat.zero_le _
    | cons v x ih =>
      have eq : pair (v :: x) y = true :: v :: pair x y := by simp [pair]
      rw [eq]
      simp only [List.length_cons]
      omega
  omega

#print axioms splitPair
end Stitch.Tape
