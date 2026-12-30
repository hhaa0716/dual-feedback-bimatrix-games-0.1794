import Tape.Core

/-! Size bounds for runs and polynomial-time closure under the non-loop
constructors. The test branches are required only on their respective domains. -/
namespace Stitch.Tape

theorem mono (p : Polynomial ℕ) {i j : ℕ} (h : i ≤ j) :
    p.eval i ≤ p.eval j := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.eval_add, Polynomial.eval_add]
    exact Nat.add_le_add hp hq
  | monomial n a =>
    rw [Polynomial.eval_monomial, Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h n)

private theorem frame_length (x y : W) :
    (pair x y).length = 2*x.length + y.length + 1 := by
  induction x with
  | nil => simp [pair]
  | cons b x ih =>
    change (true :: b :: pair x y).length = _
    rw [List.length_cons, List.length_cons, ih, List.length_cons]
    omega

theorem Run.lengths {p x y n} (h : Run p x y n) : x.length ≤ n ∧ y.length ≤ n := by
  induction h with
  | ident => omega
  | nil => simp
  | push => rw [List.length_cons]; omega
  | pop => rw [List.length_tail]; omega
  | fst => rw [frame_length]; omega
  | snd => rw [frame_length]; omega
  | fork _ _ ia ib => rw [frame_length]; omega
  | comp _ _ ia ib => omega
  | test _ ia => omega
  | @loop p u s n _ ih =>
    cases u with
    | nil => simp [pair]; omega
    | cons b v =>
      have hout := (ih v.length (by simp)).2
      rw [List.length_cons, Nat.succ_mul]
      omega
  | up _ le ia => omega

variable {X Y : Type} {E f g : X → W}

theorem P.length (h : P E f) : Small E (fun x => (f x).length) := by
  obtain ⟨_,q,a⟩ := h
  exact ⟨q, fun x => (a x).lengths.2⟩

theorem P.id (E : X → W) : P E E := by
  refine ⟨.ident, Polynomial.X + 1, fun x => ?_⟩
  rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  exact .ident

theorem P.congr (h : P E f) (he : ∀ x, f x = g x) : P E g := funext he ▸ h

theorem P.along (h : P E f) (a : Y → X) :
    P (fun y => E (a y)) (fun y => f (a y)) := by
  obtain ⟨p,q,hp⟩ := h
  exact ⟨p,q,fun y => hp (a y)⟩

theorem P.comp (h : P E f) (k : P f g) : P E g := by
  obtain ⟨p,a,ha⟩ := h
  obtain ⟨q,b,hb⟩ := k
  refine ⟨.comp p q,a + b.comp a,fun x => ?_⟩
  rw [Polynomial.eval_add, Polynomial.eval_comp]
  exact .comp (ha x) ((hb x).up (mono b (ha x).lengths.2))

theorem P.fork (h : P E f) (k : P E g) : P E (fun x => pair (f x) (g x)) := by
  obtain ⟨p,a,ha⟩ := h
  obtain ⟨q,b,hb⟩ := k
  refine ⟨.fork p q,Polynomial.C 2 * a + b + Polynomial.C 2,fun x => ?_⟩
  rw [Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  exact .fork (ha x) (hb x)

theorem P.fst (h : P E (fun x => pair (f x) (g x))) : P E f := by
  refine h.comp ⟨.fst,Polynomial.X + 1,fun x => ?_⟩
  rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  exact .fst

theorem P.snd (h : P E (fun x => pair (f x) (g x))) : P E g := by
  refine h.comp ⟨.snd,Polynomial.X + 1,fun x => ?_⟩
  rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  exact .snd

theorem P.push (h : P E f) (b : Bool) : P E (fun x => b :: f x) := by
  refine h.comp ⟨.push b,Polynomial.X + Polynomial.C 2,fun x => ?_⟩
  rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  exact .push

theorem P.const (w : W) : P E (fun _ => w) := by
  induction w with
  | nil =>
    refine ⟨.nil,Polynomial.X + 1,fun x => ?_⟩
    rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    exact .nil
  | cons b w ih => exact ih.push b

theorem P.tail (h : P E f) : P E (fun x => (f x).tail) := by
  refine h.comp ⟨.pop,Polynomial.X + 1,fun x => ?_⟩
  rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  exact .pop

theorem P.test {v : Option Bool → Bool}
    (yes : P (fun y : {x // v (E x).head? = true} => E y.1) (fun y => f y.1))
    (no : P (fun y : {x // v (E x).head? = false} => E y.1) (fun y => f y.1)) : P E f := by
  obtain ⟨p,a,ha⟩ := yes
  obtain ⟨q,b,hb⟩ := no
  refine ⟨.test v p q,a + b + 1,fun x => ?_⟩
  rw [Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_one]
  apply Run.test
  cases h : v (E x).head? with
  | true => exact (ha ⟨x,h⟩).up (Nat.le_add_right _ _)
  | false => exact (hb ⟨x,h⟩).up (Nat.le_add_left _ _)

end Stitch.Tape
