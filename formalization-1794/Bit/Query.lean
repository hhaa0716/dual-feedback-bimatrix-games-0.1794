import Bit.Base

/-!
# The fixed-row LP as a bounded-depth rational formula

One LP call returns a flag, a primal column distribution and a dual row
distribution. The unused distribution can be arbitrary, subject to the
width contract. Both possible outputs are counted in the bound.
-/
noncomputable section
namespace Stitch.Bit
open Interpolation Application

variable {X I J V : Type} [Fintype I] [Fintype J] [Fintype V]
variable {M : Model X} {d : ℕ}

theorem calc_r : Calc M d (fun _ => Game.r) := by
  have hm : 5000 ≤ 2^M.n := M.big.trans (Nat.lt_two_pow_self (n := M.n)).le
  exact literal ⟨897, 5000, by decide, by norm_num; omega, hm, by norm_num [Game.r]⟩

theorem calc_R : Calc M d (fun _ => Game.R) := by
  have hm : 5000 ≤ 2^M.n := M.big.trans (Nat.lt_two_pow_self (n := M.n)).le
  exact literal ⟨4103, 5000, by decide, by norm_num; omega, hm,
    by norm_num [Game.R, Game.r]⟩

theorem calc_weight (b : Bool) : Calc M d (fun _ => Game.weight b) := by
  cases b
  · exact calc_r
  · exact calc_R

theorem calc_mix {w : X → Prob V} {u : X → V → Prob I}
    (hv : Fintype.card V ≤ M.n) (hw : ProbVec M d w)
    (hu : ∀ v, ProbVec M d (fun x => u x v)) :
    ProbVec M (d+2) (fun x => Interpolation.mix (w x) (u x)) := by
  intro i
  exact Calc.sum (f := fun x v => (w x).w v * (u x v).w i) hv
    (fun v => (hw v).mul (hu v i))

private theorem with_bool (hi : 2*Fintype.card I ≤ M.n) : Fintype.card (I × Bool) ≤ M.n := by
  simpa only [Fintype.card_prod, Fintype.card_bool, Nat.mul_comm] using hi

theorem calc_normalize {π : X → Game.Dist (I × Bool)}
    (hi : 2*Fintype.card I ≤ M.n) (h : Vec M d π) :
    ProbVec M (d+5) (fun x => Application.prob (Game.normalize (π x))) ∧
    Calc M (d+5) (fun x => Game.slope (π x)) := by
  have mass : Calc M (d+2) (fun x => Game.mass (π x)) :=
    Calc.sum (f := fun x (k : I × Bool) => (π x).w k * Game.weight k.2)
      (with_bool hi) fun k => (h k).mul (calc_weight k.2)
  have raw (i : I) : Calc M (d+2) (fun x => Game.raw (π x) i) :=
    Calc.sum (f := fun x b => (π x).w (i,b) * Game.weight b)
      (by rw [Fintype.card_bool]; have := M.big; omega)
      (fun b => (h (i,b)).mul (calc_weight b))
  exact ⟨fun i => ((raw i).div mass).step.step,
    ((one.sub mass).div mass.step).step⟩

variable [Nonempty I] [Nonempty J]

def query (S : Solver) (A B : I → J → ℝ) (p : Prob I) :=
  S.solve (Game.D A B (asDist p))

def oracle (S : Solver) (A B : I → J → ℝ) (p : Prob I) :=
  (query S A B p).row

theorem oracle_spec (S : Solver) [Exact S] (A B : I → J → ℝ) (p : Prob I) :
    Passed A B p ∨ Dual A B p (oracle S A B p) := by
  rcases S.spec (Game.D A B (asDist p)) with ⟨_,h⟩ | ⟨_,h⟩
  · exact Or.inl ⟨(query S A B p).col,h⟩
  · exact Or.inr h

theorem query_iff (S : Solver) [Exact S] (A B : I → J → ℝ) (p : Prob I) :
    (query S A B p).flag ≤ 0 ↔ Passed A B p := by
  rcases S.spec (Game.D A B (asDist p)) with ⟨hf,h⟩ | ⟨hf,h⟩
  · exact iff_of_true hf.le ⟨(query S A B p).col,h⟩
  · have hd : Dual A B p (oracle S A B p) := h
    exact iff_of_false (by unfold query; rw [hf]; norm_num) (incompatible hd)

theorem query_col (S : Solver) [Exact S] (A B : I → J → ℝ) (p : Prob I)
    (h : (query S A B p).flag ≤ 0) :
    ∀ k, Game.avg (query S A B p).col (Game.D A B (asDist p) k) ≤ Game.r := by
  rcases S.spec (Game.D A B (asDist p)) with ⟨_,hc⟩ | ⟨hf,_⟩
  · exact hc
  · unfold query at h
    rw [hf] at h
    norm_num at h

theorem calc_query {A B : X → I → J → ℝ} {p : X → Prob I}
    (hi : 2*Fintype.card I ≤ M.n) (hj : Fintype.card J ≤ M.n)
    (a : Mat M d A) (b : Mat M d B) (hp : ProbVec M d p) :
    Calc M (d+10) (fun x => (query M.S (A x) (B x) (p x)).flag) ∧
    Vec M (d+10) (fun x => oracle M.S (A x) (B x) (p x)) ∧
    Vec M (d+10) (fun x => (query M.S (A x) (B x) (p x)).col) := by
  have hrow : Fintype.card I ≤ M.n := by omega
  have av {F : X → I → J → ℝ} (h : Mat M d F) (j : J) :
      Calc M (d+2) (fun x => Game.avg (asDist (p x)) (fun i => F x i j)) :=
    Calc.sum (f := fun x i => (p x).w i * F x i j) hrow
      (fun i => (hp i).mul (h i j))
  have best : Calc M (d+3) (fun x => Game.best (Game.flipM (B x)) (asDist (p x))) :=
    Calc.best (f := fun x j => Game.avg (asDist (p x)) (fun i => B x i j)) hj
      (av b) (fun x => ⟨⟨Game.br (Game.flipM (B x)) (asDist (p x)), rfl⟩,
        Game.le_best (Game.flipM (B x)) (asDist (p x))⟩)
  let F := fun x => Game.D (A x) (B x) (asDist (p x))
  have cost : Mat M (d+9) F := by
    intro k j
    have l := (calc_weight k.2).mul ((a k.1 j).step.step.sub (av a j))
    have r := (one.sub (calc_weight k.2)).mul (best.sub (av b j).step)
    exact (l.step.add r).step.step.step
  exact ⟨Calc.lp (F := F) (with_bool hi) hj cost Reply.flag (Or.inl rfl),
    fun i => Calc.lp (F := F) (with_bool hi) hj cost (fun y => y.row.w i)
      (Or.inr (Or.inl ⟨i,rfl⟩)),
    fun j => Calc.lp (F := F) (with_bool hi) hj cost (fun y => y.col.w j)
      (Or.inr (Or.inr ⟨j,rfl⟩))⟩

#print axioms calc_query
#print axioms calc_normalize
#print axioms query_iff

end Stitch.Bit
end
