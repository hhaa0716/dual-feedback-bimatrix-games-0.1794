import Stitch.RationalGame
import Optional.Accepted

/-! Specialize the core theorems to the checked integer witnesses.
The native axiom list remains visible for every result. -/
namespace Stitch.IntCert.Native
open Stitch.Rational Stitch.Grid Stitch.Application

theorem static_1794 : Endgame.StaticHyp Endgame.windows :=
  Verified.static_1794 accepted

theorem game_1794
    {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    {A B : I → J → ℝ} (hA : Game.Box A) (hB : Game.Box B) :
    ∃ p y, Game.Nash A B p y :=
  Complete.game_of_verified accepted hA hB

/-- On the actual grid, rational choices exist. Every such choice yields
a rational run with a first passing query before the explicit deadline. -/
theorem execution_1794
    {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] {A B : I → J → ℝ}
    (hA : Game.Box A) (hB : Game.Box B) (a : QMat A) (b : QMat B)
    {s : Game.Dist I} (qs : QDist s) (hs : Game.Safe A s)
    (hi : ∀ i, Game.Fails A B (Game.point i))
    (hj : ∀ j, Game.Fails (Game.flipM B) (Game.flipM A) (Game.point j)) :
    (∃ σ : Policy A B, QProgram σ) ∧
    ∀ σ : Policy A B, QProgram σ → ∃ H : Run BaseVertex I limit,
      σ.Executes s H ∧ (∀ t, QRound (H.step t)) ∧
      (∀ t l, QProb (prediction H.data t l)) ∧
      (∃ t, (∀ j, j < t → σ.AllDual (prediction H.data j)) ∧ σ.Hit (prediction H.data t)) ∧
      ∃ x y, QDist x ∧ QDist y ∧ Game.Nash A B x y :=
  Rational.execution accepted hA hB a b qs hs hi hj

theorem rational_1794 {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
     (A B : I → J → ℚ)
    (hA : ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1) (hB : ∀ i j, 0 ≤ B i j ∧ B i j ≤ 1) :
    ∃ (x : Strategy I) (y : Strategy J),
      (∀ u : Game.Dist I, Game.pay (realMatrix A) u y.real -
        Game.pay (realMatrix A) x.real y.real ≤ (897 : ℝ) / 5000) ∧
      (∀ v : Game.Dist J, Game.pay (realMatrix B) x.real v -
        Game.pay (realMatrix B) x.real y.real ≤ (897 : ℝ) / 5000) :=
  Rational.game_1794 accepted A B hA hB

#check static_1794
#print axioms static_1794
#check game_1794
#print axioms game_1794
#check execution_1794
#print axioms execution_1794
#check rational_1794
#print axioms rational_1794
end Stitch.IntCert.Native
