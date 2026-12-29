import Bit.Base
import Bit.Width
import Stitch.QHistory

/-! Fixed-horizon histories as rational formulas.

The same pair of bounds works for all input shapes, anchor coordinates and
games. Only the fixed grid, its labels, the horizon and the windows enter the
bounds. Each prediction reads the prefix preceding its own round. -/
noncomputable section
namespace Stitch.Bit
open Prediction Application Interpolation

namespace Hist
variable {L : Type} [Fintype L] {T K : ℕ}

/-- A scalar coordinate of the history. -/
structure Data (L : Type) [Fintype L] (T : ℕ) where
  W : History.Weights L T
  a : ℝ
  u : State T → ℝ
  v : State T → ℝ

/-- No computability assumption about future records. -/
structure Prefix {X : Type} (M : Model X) (d t : ℕ) (z : X → Data L T) : Prop where
  a : Calc M d (fun x => (z x).a)
  w : ∀ j, j < t → ∀ k, Calc M d (fun x => (z x).W.w (j+1) k)
  u : ∀ s : State T, s.val ≤ t → Calc M d (fun x => (z x).u s)
  v : ∀ s : State T, s.val ≤ t → Calc M d (fun x => (z x).v s)

def Family (t : ℕ) (f : Data L T → ℝ) : Prop :=
  ∃ N D : ℕ, ∀ {X : Type} {M : Model X} {d : ℕ} (z : X → Data L T),
    N ≤ M.n → Prefix M d t z → Calc M (d+D) (fun x => f (z x))

namespace Family
variable {t : ℕ} {f g : Data L T → ℝ}

theorem lit {a : ℝ} (ha : Rational.Q a) : Family (L := L) (T := T) t (fun _ => a) := by
  obtain ⟨n,hn⟩ := fits_rat ha
  exact ⟨n,0,fun _ h _ => literal (hn.up h)⟩

theorem delta (j k : ℕ) : Family (L := L) (T := T) t (fun _ => if j = k then 1 else 0) := by
  by_cases h : j = k
  · simp only [if_pos h]
    exact lit Rational.q_one
  · simp only [if_neg h]
    exact lit Rational.q_zero

theorem cong (hf : Family t f) (h : ∀ z, f z = g z) : Family t g :=
  funext h ▸ hf

theorem binary (op : ℝ → ℝ → ℝ)
    (h : ∀ {X : Type} {M : Model X} {d : ℕ} (x y : X → ℝ),
      Calc M d x → Calc M d y → Calc M (d+1) (fun i => op (x i) (y i)))
    (hf : Family t f) (hg : Family t g) : Family t (fun z => op (f z) (g z)) := by
  obtain ⟨n,d,af⟩ := hf
  obtain ⟨m,e,ag⟩ := hg
  refine ⟨max n m, max d e + 1, ?_⟩
  intro X M b z hN hP
  rw [← Nat.add_assoc]
  exact h (fun x => f (z x)) (fun x => g (z x))
    ((af z (max_le_iff.mp hN).1 hP).up (Nat.add_le_add_left (le_max_left _ _) _))
    ((ag z (max_le_iff.mp hN).2 hP).up (Nat.add_le_add_left (le_max_right _ _) _))

theorem add (hf : Family t f) (hg : Family t g) : Family t (fun z => f z + g z) :=
  binary (· + ·) (fun _ _ => Calc.add) hf hg

theorem sub (hf : Family t f) (hg : Family t g) : Family t (fun z => f z - g z) :=
  binary (· - ·) (fun _ _ => Calc.sub) hf hg

theorem mul (hf : Family t f) (hg : Family t g) : Family t (fun z => f z * g z) :=
  binary (· * ·) (fun _ _ => Calc.mul) hf hg

theorem div (hf : Family t f) (hg : Family t g) : Family t (fun z => f z / g z) :=
  binary (· / ·) (fun _ _ => Calc.div) hf hg

theorem sum {J : Type} (s : Finset J) {r : Data L T → J → ℝ}
    (h : ∀ j, Family t (fun z => r z j)) :
    Family t (fun z => ∑ j ∈ s, r z j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact lit Rational.q_zero
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

theorem weight {j : ℕ} (hj : j < t) (l : L) :
    Family (T := T) t (fun z => z.W.w (j+1) l) :=
  ⟨0,0,fun _ _ hp => hp.w j hj l⟩

theorem past (j : ℕ) (hj : j ≤ t) (l : L) (v : ℕ) :
    Family (T := T) t (fun z => History.A z.W j l v) := by
  induction j with
  | zero => simp only [History.A]; exact delta v 0
  | succ j ih =>
    simp only [History.A]
    have hw := weight (T := T) hj l
    exact (((lit Rational.q_one).sub hw).mul (ih (Nat.le_of_succ_le hj))).add
      (hw.mul (delta v (j+1)))

theorem trans (s : State T) (hj : s.val ≤ t) (v : State T) :
    Family (L := L) t (fun z => transition z.W s v) := by
  cases s using Fin.cases with
  | zero => simp only [transition, Fin.val_zero, History.Q]; exact delta v.val 0
  | succ j =>
    simp only [transition, Fin.val_succ, History.Q]
    exact sum _ fun k => (weight (j := j.val) hj k).mul
      (past j.val (Nat.le_of_succ_le hj) k v.val)

theorem power (ht : t ≤ T) {r : Data L T → State T → ℝ}
    (hs : ∀ s : State T, s.val ≤ t → Family t (fun z => r z s))
    (h : ℕ) (s : State T) (hj : s.val ≤ t) :
    Family t (fun z => Windows.run (transition z.W) (r z) h s) := by
  induction h generalizing s with
  | zero => simp only [Windows.run]; exact hs s hj
  | succ h ih =>
    simp only [Windows.run]
    apply sum
    intro v
    by_cases hv : v.val ≤ t
    · exact (trans s hj v).mul (ih v hv)
    · apply (lit Rational.q_zero).cong
      intro z
      rw [show transition z.W s v = 0 from
        History.Q_future z.W (hj.trans ht) (hj.trans_lt (lt_of_not_ge hv)), zero_mul]

theorem buffered (ht : t ≤ T) (n : Fin K → ℕ) (l : L)
    {γ : ℝ} (hg : Rational.Q γ) {r : Data L T → Fin K → State T → ℝ}
    (hs : ∀ i (s : State T), s.val ≤ t → Family t (fun z => r z i s)) :
    Family t (fun z => buffer (transition z.W) n z.a γ (r z) (history z.W t l)) := by
  have ha : Family (L := L) (T := T) t (fun z => z.a) := ⟨0,0,fun _ _ hp => hp.a⟩
  unfold buffer
  refine ((lit hg).mul ha).add ((((lit Rational.q_one).sub (lit hg)).div
    (lit (Rational.q_nat K))).mul ?_)
  apply sum
  intro i
  refine Family.div ?_ (lit (Rational.q_nat (n i)))
  apply sum
  intro h
  apply sum
  intro v
  by_cases hv : v.val ≤ t
  · exact (past t le_rfl l v.val).mul (power ht (r := fun z => r z i) (hs i) h v hv)
  · apply (lit Rational.q_zero).cong
    intro z
    rw [show history z.W t l v = 0 from History.A_future z.W ht (lt_of_not_ge hv) l, zero_mul]

end Family

open Endgame (windows base)

def predict (vertex : L → Label) (t : Fin T) (l : L) (z : Data L T) :=
  buffer (transition z.W) (fun i : Fin windows => Windows.len base i.val) z.a
    (Freeze.gamma (vertex l 0) (vertex l 1))
    (signal z.u z.v (fun k => Freeze.masked (vertex l 0) (vertex l 1) (scale k)))
    (history z.W t.val l)

theorem predict_family (vertex : L → Label) (hv : ∀ l i, Rational.Q (vertex l i))
    (t : Fin T) (l : L) : Family t.val (predict vertex t l) := by
  unfold predict
  refine Family.buffered t.isLt.le _ l (Rational.q_gamma (hv l 0) (hv l 1)) ?_
  intro i s hs
  have hu : Family (L := L) t.val (fun z => z.u s) := ⟨0,0,fun _ _ hp => hp.u _ hs⟩
  have hw : Family (L := L) t.val (fun z => z.v s) := ⟨0,0,fun _ _ hp => hp.v _ hs⟩
  exact hu.add ((Family.lit (Rational.q_masked (hv l 0) (hv l 1) (scale i))).mul (hw.sub hu))

def scalar {I : Type} [Fintype I] (H : Run L I T) (i : I) : Data L T :=
  ⟨H.data.weights, H.anchor.w i, fun s => H.data.u s i, fun s => H.data.v s i⟩

theorem prefix_scalar {X I : Type} [Fintype I] {M : Model X} {d : ℕ}
    (H : X → Run L I T) (t : Fin T) (ha : Vec M d (fun x => (H x).anchor))
    (hs : ∀ j, j < t → ProbVec M d (fun x => ((H x).step j).globalWeights) ∧
      ProbVec M d (fun x => ((H x).step j).u) ∧ ProbVec M d (fun x => ((H x).step j).v))
    (i : I) : Prefix M d t.val (fun x => scalar (H x) i) := by
  refine ⟨ha i, ?_, ?_, ?_⟩
  · intro j hj k
    let u : Fin T := ⟨j, hj.trans t.isLt⟩
    refine ((hs u hj).1 k).congr (fun x => ?_)
    exact (congrFun ((H x).weights_step u) k).symm
  · intro s hj
    cases s using Fin.cases with
    | zero => exact ha i
    | succ j =>
      refine ((hs j hj).2.1 i).congr (fun x => ?_)
      exact (congrFun ((H x).u_step j) i).symm
  · intro s hj
    cases s using Fin.cases with
    | zero => exact ha i
    | succ j =>
      refine ((hs j hj).2.2 i).congr (fun x => ?_)
      exact (congrFun ((H x).v_step j) i).symm

theorem scalar_eq {I : Type} [Fintype I] (H : Run L I T) (t : Fin T) (l : L) (i : I) :
    predict H.vertex t l (scalar H i) = (prediction H.data t l).w i := by
  rw [prediction_buffer]
  rfl

end Hist

/-- A single pair of bounds works at every round and every label.
It is fixed before the input shape, solver and actual game are chosen. -/
theorem history_depth {L : Type} [Fintype L] (T : ℕ) (vertex : L → Prediction.Label)
    (hv : ∀ l i, Rational.Q (vertex l i)) :
    ∃ N D : ℕ, ∀ {X I : Type} [Fintype I] {M : Model X} {d : ℕ}
      (H : X → Application.Run L I T) (t : Fin T),
      N ≤ M.n → (∀ x, (H x).vertex = vertex) → Vec M d (fun x => (H x).anchor) →
      (∀ j, j < t → ProbVec M d (fun x => ((H x).step j).globalWeights) ∧
        ProbVec M d (fun x => ((H x).step j).u) ∧ ProbVec M d (fun x => ((H x).step j).v)) →
      ∀ l, ProbVec M (d+D) (fun x => Application.prediction (H x).data t l) := by
  classical
  have h (p : Fin T × L) := Hist.predict_family vertex hv p.1 p.2
  unfold Hist.Family at h
  choose N D hd using h
  refine ⟨Finset.univ.sup N, Finset.univ.sup D, ?_⟩
  intro X I _ M d H t hN hV ha hs l i
  have hn : N (t,l) ≤ M.n := (Finset.le_sup (f := N) (Finset.mem_univ (t,l))).trans hN
  have he : D (t,l) ≤ Finset.univ.sup D := Finset.le_sup (f := D) (Finset.mem_univ (t,l))
  have hc := hd (t,l) _ hn (Hist.prefix_scalar H t ha hs i)
  apply (hc.up (Nat.add_le_add_left he d)).congr
  intro x
  rw [← hV x]
  exact Hist.scalar_eq _ _ _ _

#print axioms history_depth
end Stitch.Bit
end
