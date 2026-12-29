import Stitch.Application
import Stitch.QBase

/-! Single-output rational formulas with a finite matrix-game LP gate.
The semantic index X ranges over inputs of a fixed shape. Every formula must
work simultaneously on the whole family. -/
noncomputable section
namespace Stitch.Bit
open Game Interpolation

structure Reply (I J : Type) [Fintype I] [Fintype J] where
  flag : ℝ
  row : Game.Dist I
  col : Game.Dist J

structure Solver where
  solve : ∀ {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J],
    (I → J → ℝ) → Reply I J

/-- Exactness is only needed by the exact LP implementation. -/
class Exact (S : Solver) : Prop where
  spec : ∀ {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] (F : I → J → ℝ),
    let y := S.solve F
    (y.flag = 0 ∧ ∀ i, avg y.col (F i) ≤ r) ∨
    (y.flag = 1 ∧ ∀ j, r < avg y.row (fun i => F i j))

theorem Solver.spec (S : Solver) [Exact S] : ∀ {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] (F : I → J → ℝ),
    let y := S.solve F
    (y.flag = 0 ∧ ∀ i, avg y.col (F i) ≤ r) ∨
    (y.flag = 1 ∧ ∀ j, r < avg y.row (fun i => F i j)) := Exact.spec (S := S)

def Fits (n : ℕ) (x : ℝ) : Prop :=
  ∃ a : ℤ, ∃ b : ℕ, 0 < b ∧ a.natAbs ≤ 2^n ∧ b ≤ 2^n ∧ x = (a : ℝ) / (b : ℝ)

structure Model (X : Type) where
  n : ℕ
  big : 5000 ≤ n
  S : Solver
  input : ℕ → X → ℝ

variable {X I J : Type} [Fintype I] [Fintype J]

inductive Calc (M : Model X) : ℕ → (X → ℝ) → Prop
  | atom (i : ℕ) (hi : i < M.n) : Calc M 0 (M.input i)
  | lit {c : ℝ} (h : Fits M.n c) : Calc M 0 (fun _ => c)
  | step {d f} (h : Calc M d f) : Calc M (d+1) f
  | add {d f g} (a : Calc M d f) (b : Calc M d g) : Calc M (d+1) (fun x => f x + g x)
  | sub {d f g} (a : Calc M d f) (b : Calc M d g) : Calc M (d+1) (fun x => f x - g x)
  | mul {d f g} (a : Calc M d f) (b : Calc M d g) : Calc M (d+1) (fun x => f x * g x)
  | div {d f g} (a : Calc M d f) (b : Calc M d g) : Calc M (d+1) (fun x => f x / g x)
  | ite {d f g a b} (hf : Calc M d f) (hg : Calc M d g) (ha : Calc M d a)
      (hb : Calc M d b) : Calc M (d+1) (fun x => if f x ≤ g x then a x else b x)
  | sum {d} {U : Type} [Fintype U] {f : X → U → ℝ} (n : Fintype.card U ≤ M.n)
      (h : ∀ i, Calc M d (fun x => f x i)) : Calc M (d+1) (fun x => ∑ i, f x i)
  | best {d} {U : Type} [Fintype U] [Nonempty U] {f : X → U → ℝ}
      (n : Fintype.card U ≤ M.n) (h : ∀ i, Calc M d (fun x => f x i))
      {v : X → ℝ} (hv : ∀ x, (∃ i, v x = f x i) ∧ ∀ i, f x i ≤ v x) : Calc M (d+1) v
  | lp {d} {U V : Type} [Fintype U] [Fintype V] [Nonempty U] [Nonempty V]
      {F : X → U → V → ℝ} (n : Fintype.card U ≤ M.n) (m : Fintype.card V ≤ M.n)
      (h : ∀ i j, Calc M d (fun x => F x i j))
      (proj : Reply U V → ℝ)
      (hp : proj = Reply.flag ∨ (∃ i, proj = fun y => y.row.w i) ∨
        (∃ j, proj = fun y => y.col.w j)) :
      Calc M (d+1) (fun x => proj (M.S.solve (F x)))

variable {M : Model X} {d e : ℕ} {f : X → ℝ}
theorem Calc.up (h : Calc M d f) (le : d ≤ e) : Calc M e f := by
  induction le with
  | refl => exact h
  | step _ ih => exact ih.step

theorem Calc.congr (h : Calc M d f) {g : X → ℝ} (he : ∀ x, f x = g x) : Calc M d g :=
  funext he ▸ h

def Vec (M : Model X) (d : ℕ) (p : X → Game.Dist I) :=
  ∀ i, Calc M d (fun x => (p x).w i)
def ProbVec (M : Model X) (d : ℕ) (p : X → Prob I) :=
  ∀ i, Calc M d (fun x => (p x).w i)
def Mat (M : Model X) (d : ℕ) (A : X → I → J → ℝ) :=
  ∀ i j, Calc M d (fun x => A x i j)

theorem literal {c : ℝ} (h : Fits M.n c) : Calc M d (fun _ => c) :=
  (Calc.lit h).up (Nat.zero_le _)

theorem small_nat (k : ℕ) (h : k ≤ M.n) : Fits M.n k :=
  ⟨k, 1, by decide, by simpa using h.trans (Nat.lt_two_pow_self (n := M.n)).le,
    by exact Nat.one_le_two_pow, by simp⟩
theorem zero : Calc M d (fun _ => 0) := literal ⟨0,1,by decide,by simp,by exact Nat.one_le_two_pow,by simp⟩
theorem one : Calc M d (fun _ => 1) := by
  simpa using (literal (M := M) (d := d) (small_nat 1 (by have := M.big; omega)))

end Stitch.Bit
end
