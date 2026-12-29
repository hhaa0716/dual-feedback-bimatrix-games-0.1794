import Uniform.LoopCore
import Fixed.CodeFields

/-! Read a self-delimiting dimension into a unary register.
A one-bit flag uses the output stack while it is empty. After the main
program finishes, consuming the register restores the exact input prefix. -/
namespace Stitch.Uniform.Header

open Function Fixed.Code Loops

variable {K : Type} [DecidableEq K] {i d o : K}

private def step (i d o : K) : Cmd K :=
  .cond i (fun v => v.getD false) (.seq (.pop i) (.push d true))
    (.seq (.pop i) (.pop o))

def read (i d o : K) : Cmd K :=
  .seq (.push o true) (.loop o (step i d o))

def restore (i d : K) : Cmd K :=
  .seq (.push i false) (.loop d (.seq (.pop d) (.push i true)))

private theorem read_loop (hid : i ≠ d) (hio : i ≠ o) (hdo : d ≠ o)
    (m : ℕ) (l : List Bool) (s : Store K)
    (hi : s i = unary m ++ l) (ho : s o = [true]) :
    Runs (.loop o (step i d o)) s
      (update (update (update s i l) d (List.replicate m true ++ s d)) o []) (4*m+5) := by
  induction m generalizing s with
  | zero =>
    have bit : (s i).head?.getD false = false := by simp [hi,unary]
    have t := Runs.no (s := s) (k := i) (f := fun v => v.getD false)
      (p := Cmd.seq (.pop i) (.push d true)) bit
      (Runs.seq (Runs.pop (k := i)) (Runs.pop (k := o)))
    have done : Runs (.loop o (step i d o)) s (update (update s i l) o []) 5 := by
      simp only [hi,unary,List.replicate_zero,List.nil_append,List.cons_append,List.tail_cons,
        update_of_ne hio.symm,ho] at t
      exact .more (by simp [ho]) t (.done (by simp))
    simpa [update_comm hid] using done
  | succ m ih =>
    have pref : s i = true :: (unary m ++ l) := by
      simp [hi,unary,List.replicate_succ]
    have bit : (s i).head?.getD false = true := by simp [pref]
    let t := update (update s i (unary m ++ l)) d (true :: s d)
    have hs : Runs (step i d o) s t 3 := by
      have hh := Runs.yes (s := s) (k := i) (f := fun v => v.getD false)
        (q := Cmd.seq (.pop i) (.pop o)) bit
        (Runs.seq (Runs.pop (k := i)) (Runs.push (k := d) (b := true)))
      simpa [t,step,pref,hid.symm] using hh
    have hb := ih t (by simp [t,hid]) (by simp [t,hdo.symm,hio.symm,ho])
    have e : update (update (update t i l) d (List.replicate m true ++ t d)) o [] =
        update (update (update s i l) d (List.replicate (m+1) true ++ s d)) o [] := by
      simp [t,update_comm hid.symm,List.replicate_add]
    rw [e] at hb
    exact (Runs.more (by simp [ho]) hs hb).up (by omega)

private theorem drain (hid : i ≠ d) (m : ℕ) (s : Store K)
    (hd : s d = List.replicate m true) :
    Runs (.loop d (.seq (.pop d) (.push i true))) s
      (update (update s d []) i (List.replicate m true ++ s i)) (3*m+1) := by
  induction m generalizing s with
  | zero =>
    have e : update s d [] = s := by rw [show [] = s d from hd.symm,update_eq_self]
    simp [e]
    exact .done hd
  | succ m ih =>
    let t := update (update s d (List.replicate m true)) i (true :: s i)
    have hs : Runs (.seq (.pop d) (.push i true)) s t 2 := by
      have h := Runs.seq (Runs.pop (s := s) (k := d)) (Runs.push (k := i) (b := true))
      simpa [t,hd,hid,List.replicate_succ] using h
    have hb := ih t (by simp [t,hid.symm])
    have e : update (update t d []) i (List.replicate m true ++ t i) =
        update (update s d []) i (List.replicate (m+1) true ++ s i) := by
      simp [t,update_comm hid,List.replicate_add]
    rw [e] at hb
    exact (Runs.more (by simp [hd,List.replicate_succ]) hs hb).up (by omega)

/-- The continuation may fill the output with any word. Restoring the field
does not disturb this output or the other stacks. -/
theorem field (hid : i ≠ d) (hio : i ≠ o) (hdo : d ≠ o)
    (m : ℕ) (l : List Bool) (s : Store K)
    (hi : s i = unary m ++ l) (hd : s d = []) (ho : s o = []) :
    ∃ t, Runs (read i d o) s t (4*m+6) ∧ t i = l ∧ t d = List.replicate m true ∧
      (∀ j, j ≠ i → j ≠ d → t j = s j) ∧
      ∀ w, Runs (restore i d) (put t o w) (put s o w) (3*m+2) := by
  let t := update (update s i l) d (List.replicate m true)
  have ti : t i = l := by simp [t,hid]
  have td : t d = List.replicate m true := by simp [t]
  have frame (j : K) (ji : j ≠ i) (jd : j ≠ d) : t j = s j := by simp [t,ji,jd]
  refine ⟨t,?_,ti,td,frame,?_⟩
  · have hp : Runs (.push o true) s (update s o [true]) 1 := by
      simpa [ho] using (Runs.push (s := s) (k := o) (b := true))
    have h := read_loop hid hio hdo m l (update s o [true]) (by simp [hi,hio]) (by simp)
    have e : update (update (update (update s o [true]) i l) d
        (List.replicate m true ++ update s o [true] d)) o [] = t := by
      have e0 : update s o [] = s := by rw [← ho, update_eq_self]
      simp [t,update_comm hio,update_comm hdo,hdo,hd,e0]
    rw [e] at h
    exact (Runs.seq hp h).up (by omega)
  · intro w
    let a := put t o w
    let b := update a i (false :: a i)
    have hp : Runs (.push i false) a b 1 := .push
    have h := drain hid m b (by simp [b,a,put,hid.symm,hdo,td])
    have e : update (update b d []) i (List.replicate m true ++ b i) = put s o w := by
      funext j
      by_cases ji : j = i
      · subst j; simp [b,a,put,hio,ti,hi,unary]
      by_cases jd : j = d
      · subst j; simp [hid.symm,hdo,put,hd]
      simp [b,a,put,ji,jd,frame _ ji jd,frame o hio.symm hdo.symm,update_apply]
    rw [e] at h
    exact (Runs.seq hp h).up (by omega)

end Stitch.Uniform.Header
