import Stitch.RationalGame
import Kernel.Accepted

/-!
Bridge for kernel-reduced witnesses. The hypothesis concerns the checked
integer data, with no requirement that they admit a particular byte encoding.
The fixed-window static inequality also accepts any proof of Certificates.listed.
-/
namespace Stitch.Kernel
open Rational Grid Application

open IntCert in
theorem listed_of_accepted (ok : ∀ B, Cover.Leaf B → Accepted B) :
    Certificates.listed := by
  intro B hB
  obtain ⟨g,hg,h⟩ := ok B hB
  refine ⟨decodeMass g true,decodeMass g false,normalized_real hg,?_⟩
  intro e he i t y hy
  obtain ⟨p,l,v,hb,hc⟩ :=
    h _ (control_mem (clipOf e) ((active_iff B e).mpr he) i t i.isLt t.isLt)
  obtain ⟨ha,hr⟩ := blossom_real hB e i t hb
  rw [← ha]
  exact score_bound (B := B) (l := l) hg hc hr y hy

theorem listed_of_leaves
    (ok : ∀ B, Cover.Leaf B → ∃ g d vs, IntCert.checkLeaf B g d = some vs) :
    Certificates.listed := by
  intro B hB
  obtain ⟨g,d,vs,h⟩ := ok B hB
  exact ⟨_,_,Verified.leaf_tests hB h⟩

theorem static_of_listed (h : Certificates.listed) :
    Endgame.StaticHyp Endgame.windows :=
  Fine.static_of_points (Certificates.points h)

theorem static_of_accepted (ok : ∀ B, Cover.Leaf B → Accepted B) :
    Endgame.StaticHyp Endgame.windows :=
  static_of_listed (listed_of_accepted ok)

theorem static_of_leaves
    (ok : ∀ B, Cover.Leaf B → ∃ g d vs, IntCert.checkLeaf B g d = some vs) :
    Endgame.StaticHyp Endgame.windows :=
  static_of_listed (listed_of_leaves ok)

variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] {A B : I → J → ℝ}

/-- On the actual grid, rational choices exist. Every such choice yields
a rational run with a first passing query before the explicit deadline. -/
theorem execution_of_static (ok : Endgame.StaticHyp Endgame.windows)
    (hA : Game.Box A) (hB : Game.Box B) (a : QMat A) (b : QMat B)
    {s : Game.Dist I} (qs : QDist s) (hs : Game.Safe A s)
    (hi : ∀ i, Game.Fails A B (Game.point i))
    (hj : ∀ j, Game.Fails (Game.flipM B) (Game.flipM A) (Game.point j)) :
    (∃ σ : Policy A B, QProgram σ) ∧
    ∀ σ : Policy A B, QProgram σ → ∃ H : Run BaseVertex I limit,
      σ.Executes s H ∧ (∀ t, QRound (H.step t)) ∧
      (∀ t l, QProb (prediction H.data t l)) ∧
      (∃ t, (∀ j, j < t → σ.AllDual (prediction H.data j)) ∧ σ.Hit (prediction H.data t)) ∧
      ∃ x y, QDist x ∧ QDist y ∧ Game.Nash A B x y := by
  constructor
  · obtain ⟨o,ho,hq⟩ := q_oracle a b
    obtain ⟨σ,he,hf⟩ := choose_program atlas_rat o ho hq
    exact ⟨σ, by rw [← he] at hq; exact ⟨hq,hf⟩⟩
  intro σ hq
  obtain ⟨H,he⟩ := σ.trajectory s limit
  have init := prepare (Game.finite_minimax _ _) hs hi hj
  obtain ⟨t,hprev,hit⟩ := σ.terminates ok hA hB init mesh le_rfl he
  obtain ⟨hR,hP⟩ := rational_run atlas_rat hq qs he
  exact ⟨H,he,hR,hP,⟨t,hprev,hit⟩,rational_hit atlas_rat hq hA hB a b (hP t) hit⟩

private theorem safe_of_static (ok : Endgame.StaticHyp Endgame.windows)
    (hA : Game.Box A) (hB : Game.Box B) (a : QMat A) (b : QMat B)
    {s : Game.Dist I} (qs : QDist s) (hs : Game.Safe A s)
    (hi : ∀ i, Game.Fails A B (Game.point i))
    (hj : ∀ j, Game.Fails (Game.flipM B) (Game.flipM A) (Game.point j)) :
    ∃ x y, QDist x ∧ QDist y ∧ Game.Nash A B x y := by
  obtain ⟨⟨σ,hσ⟩,h⟩ := execution_of_static ok hA hB a b qs hs hi hj
  obtain ⟨_,_,_,_,_,hx⟩ := h σ hσ
  exact hx

theorem output_of_static (ok : Endgame.StaticHyp Endgame.windows)
    (hA : Game.Box A) (hB : Game.Box B) (a : QMat A) (b : QMat B) :
    ∃ x y, QDist x ∧ QDist y ∧ Game.Nash A B x y := by
  have a' : QMat (Game.flipM A) := fun j i => a i j
  have b' : QMat (Game.flipM B) := fun j i => b i j
  rcases q_safe_test hA hB a b with h | hs
  · exact h
  rcases pure_exit hA hB a b with h | hi
  · exact h
  rcases pure_exit (Game.box_flip hB) (Game.box_flip hA) b' a' with
    ⟨y,x,hy,hx,h₁,h₂⟩ | hj
  · exact ⟨x,y,hx,hy,h₂,h₁⟩
  rcases hs with ⟨s,qs,hs⟩ | ⟨s,qs,hs⟩
  · exact safe_of_static ok hA hB a b qs hs hi hj
  obtain ⟨y,x,hy,hx,h₁,h₂⟩ := safe_of_static ok (Game.box_flip hB) (Game.box_flip hA)
    b' a' qs hs hj hi
  exact ⟨x,y,hx,hy,h₂,h₁⟩

theorem rational_of_static (ok : Endgame.StaticHyp Endgame.windows) (A B : I → J → ℚ)
    (hA : ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1) (hB : ∀ i j, 0 ≤ B i j ∧ B i j ≤ 1) :
    ∃ (x : Strategy I) (y : Strategy J),
      (∀ u : Game.Dist I, Game.pay (realMatrix A) u y.real -
        Game.pay (realMatrix A) x.real y.real ≤ (897 : ℝ) / 5000) ∧
      (∀ v : Game.Dist J, Game.pay (realMatrix B) x.real v -
        Game.pay (realMatrix B) x.real y.real ≤ (897 : ℝ) / 5000) := by
  have ha : Game.Box (realMatrix A) := by
    intro i j
    unfold realMatrix
    exact_mod_cast hA i j
  have hb : Game.Box (realMatrix B) := by
    intro i j
    unfold realMatrix
    exact_mod_cast hB i j
  obtain ⟨x,y,hx,hy,h⟩ := output_of_static ok ha hb (fun i j => q_rat _) (fun i j => q_rat _)
  obtain ⟨p,rfl⟩ := extract hx
  obtain ⟨z,rfl⟩ := extract hy
  exact ⟨p,z,Complete.mixed h⟩

theorem game_of_leaves
    (ok : ∀ B, Cover.Leaf B → ∃ g d vs, IntCert.checkLeaf B g d = some vs)
    (hA : Game.Box A) (hB : Game.Box B) :
    ∃ p y, Game.Nash A B p y :=
  Grid.game_1794 (static_of_leaves ok) hA hB

theorem execution_of_leaves
    (ok : ∀ B, Cover.Leaf B → ∃ g d vs, IntCert.checkLeaf B g d = some vs)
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
  execution_of_static (static_of_leaves ok) hA hB a b qs hs hi hj

theorem rational_of_leaves
    (ok : ∀ B, Cover.Leaf B → ∃ g d vs, IntCert.checkLeaf B g d = some vs)
    (A B : I → J → ℚ)
    (hA : ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1) (hB : ∀ i j, 0 ≤ B i j ∧ B i j ≤ 1) :
    ∃ (x : Strategy I) (y : Strategy J),
      (∀ u : Game.Dist I, Game.pay (realMatrix A) u y.real -
        Game.pay (realMatrix A) x.real y.real ≤ (897 : ℝ) / 5000) ∧
      (∀ v : Game.Dist J, Game.pay (realMatrix B) x.real v -
        Game.pay (realMatrix B) x.real y.real ≤ (897 : ℝ) / 5000) :=
  rational_of_static (static_of_leaves ok) A B hA hB

#print axioms static_of_accepted
#print axioms execution_of_static
#print axioms rational_of_static
#print axioms static_of_leaves
#print axioms game_of_leaves
#print axioms execution_of_leaves
#print axioms rational_of_leaves

end Stitch.Kernel
