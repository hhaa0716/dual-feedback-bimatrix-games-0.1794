import Stitch.Game
import Stitch.QTransfer
import Stitch.Interpolation

noncomputable section
namespace Stitch.Rational
open Interpolation
variable {I J : Type} [Fintype I] [Fintype J]

def Q (x : ℝ) := ∃ q : ℚ, x = (q : ℝ)
def QProb (p : Prob I) := ∀ i, Q (p.w i)
def QDist (p : Game.Dist I) := ∀ i, Q (p.w i)
def QMat (A : I → J → ℝ) := ∀ i j, Q (A i j)

variable {x y : ℝ}
theorem q_rat (q : ℚ) : Q (q : ℝ) := ⟨q,rfl⟩
theorem q_nat (n : ℕ) : Q (n : ℝ) := ⟨n, by simp⟩
theorem q_zero : Q 0 := ⟨0, by simp⟩
theorem q_one : Q 1 := ⟨1, by simp⟩

theorem Q.add (a : Q x) (b : Q y) : Q (x + y) := by
  obtain ⟨i,rfl⟩ := a
  obtain ⟨j,rfl⟩ := b
  exact ⟨i + j, by simp⟩

theorem Q.sub (a : Q x) (b : Q y) : Q (x - y) := by
  obtain ⟨i,rfl⟩ := a
  obtain ⟨j,rfl⟩ := b
  exact ⟨i - j, by simp⟩

theorem Q.mul (a : Q x) (b : Q y) : Q (x * y) := by
  obtain ⟨i,rfl⟩ := a
  obtain ⟨j,rfl⟩ := b
  exact ⟨i * j, by simp⟩

theorem Q.div (a : Q x) (b : Q y) : Q (x / y) := by
  obtain ⟨i,rfl⟩ := a
  obtain ⟨j,rfl⟩ := b
  exact ⟨i / j, by simp⟩

theorem q_sum {f : I → ℝ} (h : ∀ i, Q (f i)) : Q (∑ i, f i) := by
  choose q hq using h
  exact ⟨∑ i, q i, by simp [hq]⟩

theorem q_r : Q Game.r := ⟨897 / 5000, by norm_num [Game.r]⟩
theorem q_R : Q Game.R := q_one.sub q_r
theorem q_weight (b : Bool) : Q (Game.weight b) := by
  cases b
  · exact q_r
  · exact q_R

theorem q_point (i : I) : QDist (Game.point i) := by
  classical
  intro j
  unfold Game.point
  dsimp
  split <;> first | exact q_zero | exact q_one

theorem q_mean (p : Prob I) (hp : QProb p) {g : I → ℝ} (hg : ∀ i, Q (g i)) :
    Q (mean p g) :=
  q_sum fun i => (hp i).mul (hg i)

theorem q_mix (p : Prob I) (v : I → Prob J) (hp : QProb p) (hv : ∀ i, QProb (v i)) :
    QProb (mix p v) :=
  fun j => q_mean p hp (g := fun i => (v i).w j) fun i => hv i j

theorem q_mass (π : Game.Dist (I × Bool)) (h : QDist π) : Q (Game.mass π) :=
  q_sum fun i => (h i).mul (q_weight i.2)

theorem q_normalize (π : Game.Dist (I × Bool)) (h : QDist π) :
    QDist (Game.normalize π) :=
  fun i => (q_sum fun b => (h (i,b)).mul (q_weight b)).div (q_mass π h)

theorem q_slope (π : Game.Dist (I × Bool)) (h : QDist π) : Q (Game.slope π) :=
  (q_one.sub (q_mass π h)).div (q_mass π h)

end Stitch.Rational
end
