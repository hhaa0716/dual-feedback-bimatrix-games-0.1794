import Uniform.TM
import Uniform.Template

/-! Word generation by a descending counter. The body prepends one block
at a time. Its index is the remaining counter after the current pop, so
the blocks appear in increasing order, and the counter cleans itself. -/

namespace Stitch.Uniform.Loops
open Function

variable {K : Type} [DecidableEq K]

def put (s : Store K) (k : K) (w : List Bool) := update s k (w ++ s k)

theorem put_nil (s : Store K) (k : K) : put s k [] = s := by
  simp [put,update_eq_self]

theorem put_put (s : Store K) (k : K) (u v : List Bool) :
    put (put s k v) k u = put s k (u ++ v) := by
  simp [put, update_idem, List.append_assoc]

theorem put_ne {a b : K} (hne : a ≠ b) (s : Store K) (w : List Bool) :
    put s b w a = s a := update_of_ne hne _ _

theorem put_swap {a b : K} (hne : a ≠ b) (s : Store K) (u v : List Bool) :
    put (update s a u) b v = update (put s b v) a u := by
  unfold put
  rw [update_of_ne (Ne.symm hne), update_comm hne]

def emit (o : K) : List Bool → Cmd K
  | [] => .skip
  | b::bs => .seq (emit o bs) (.push o b)

theorem emit_ok (o : K) (s : Store K) (w : List Bool) :
    Runs (emit o w) s (put s o w) (w.length+1) := by
  induction w with
  | nil => rw [put_nil]; exact .skip
  | cons h t ih =>
    have hp : Runs (.push o h) (put s o t) (put (put s o t) o [h]) 1 := .push
    rw [put_put] at hp
    exact .seq ih hp

def blocks (f : ℕ → List Bool) (n : ℕ) := concat (fun i : Fin n => f i.val)

theorem blocks_succ (f : ℕ → List Bool) (n : ℕ) :
    blocks f (n+1) = blocks f n ++ f n := by
  unfold blocks concat
  rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_singleton]
  rfl

/-- If every iteration preserves the input registers and workspace,
the same budget can be used at each index. -/
theorem countdown {i o : K} (hio : i ≠ o) {body : Cmd K} {P : Store K → Prop}
    {f : ℕ → List Bool} {b cost : ℕ}
    (clear : ∀ s, P s → s i = [])
    (frame : ∀ s w, P s → P (put s o w))
    (run : ∀ (s : Store K), P s → ∀ j, j < b →
      let t := update s i (List.replicate j true)
      Runs body t (put t o (f j)) cost)
    {n : ℕ} (hn : n ≤ b) {s : Store K} (hs : P s) :
    Runs (.loop i (.seq (.pop i) body)) (update s i (List.replicate n true))
      (put s o (blocks f n)) (1+n*(2+cost)) := by
  induction n generalizing s with
  | zero =>
    have he : update s i [] = s := by
      conv => lhs; arg 3; rw [← clear s hs]
      exact update_eq_self _ _
    have hb : blocks f 0 = [] := by simp [blocks,concat]
    rw [List.replicate_zero, he, hb, put_nil, zero_mul, add_zero]
    exact Runs.done (clear s hs)
  | succ j ih =>
    have step : Runs (.pop i) (update s i (List.replicate (j+1) true))
        (update s i (List.replicate j true)) 1 := by
      have hp := Runs.pop (k := i) (s := update s i (List.replicate (j+1) true))
      rw [update_self, List.replicate_succ, List.tail_cons, update_idem] at hp
      exact hp
    have hb := run s hs j hn
    dsimp only at hb
    rw [put_swap hio] at hb
    have rest := ih (by omega) (frame s (f j) hs)
    rw [put_put,← blocks_succ] at rest
    have he : update s i (List.replicate (j+1) true) i ≠ [] := by
      simp [List.replicate_succ]
    exact (Runs.more he (Runs.seq step hb) rest).up (by rw [Nat.succ_mul]; omega)

end Stitch.Uniform.Loops
