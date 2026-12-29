import Stitch.QRun

/-! Rational input, rational output, arbitrary real mixed deviations. -/
noncomputable section
namespace Stitch.Rational

structure Strategy (I : Type) [Fintype I] where
  w : I → ℚ
  nn : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1

variable {I J : Type} [Fintype I] [Fintype J]

def Strategy.real (p : Strategy I) : Game.Dist I where
  w i := p.w i
  nn i := by exact_mod_cast p.nn i
  total := by exact_mod_cast p.total

theorem extract {p : Game.Dist I} (hp : QDist p) :
    ∃ x : Strategy I, x.real = p := by
  choose w he using hp
  have hn (i) : 0 ≤ w i := by
    have h := p.nn i
    rw [he] at h
    exact_mod_cast h
  have ht : ∑ i, w i = 1 := by
    have h := p.total
    simp only [he] at h
    exact_mod_cast h
  refine ⟨⟨w,hn,ht⟩, ?_⟩
  have e : p.w = fun i => (w i : ℝ) := funext he
  cases p
  cases e
  rfl

def realMatrix (A : I → J → ℚ) : I → J → ℝ := fun i j => (A i j : ℝ)

variable [Nonempty I] [Nonempty J]

theorem game_1794 (ok : IntCert.VerifiedCover) (A B : I → J → ℚ)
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
  obtain ⟨x,y,hx,hy,h⟩ := output ok ha hb (fun i j => q_rat _) (fun i j => q_rat _)
  obtain ⟨p,rfl⟩ := extract hx
  obtain ⟨z,rfl⟩ := extract hy
  exact ⟨p,z,Complete.mixed h⟩

#print axioms game_1794
end Stitch.Rational
end
