import Stitch.QBase
import Stitch.Freeze

/-! Rationality of the actual interpolation table, clipping and cutoff used in the histories. -/

namespace Stitch.Rational

private theorem q_literal (n : ℕ) [n.AtLeastTwo] : Q (OfNat.ofNat n) := by
  exact ⟨OfNat.ofNat n, (Rat.cast_ofNat n).symm⟩

private theorem q_minimum {a b : ℝ} (ha : Q a) (hb : Q b) : Q (min a b) := by
  rcases le_total a b with h|h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]

private theorem q_maximum {a b : ℝ} (ha : Q a) (hb : Q b) : Q (max a b) := by
  rcases le_total a b with h|h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

private theorem q_prepend {x y x' y' : ℝ} {tail : Freeze.Table x' y'}
    {h : x < x' ∧ 0 ≤ (y-y')/(x'-x) ∧ (y-y')/(x'-x) ≤ 325/1000}
    (hx : Q x) (hy : Q y) (hx' : Q x') (hy' : Q y')
    (ht : ∀ u, Q u → Q (tail.val u)) :
    ∀ u, Q u → Q ((Freeze.Table.prepend x y h tail).val u) := by
  intro u hu
  exact (ht _ (q_maximum hu hx')).add
    (((hy.sub hy').div (hx'.sub hx)).mul (hx'.sub (q_minimum hu hx')))

private theorem q_table : ∀ u, Q u → Q (Freeze.thetaTable.val u) := by
  unfold Freeze.thetaTable
  repeat' first | apply q_prepend | apply Q.div | apply q_literal
  intro u _
  exact Q.div (q_literal 31) (q_literal 1000)

private theorem q_literal_ratio (m n : ℕ) [m.AtLeastTwo] [n.AtLeastTwo] :
    Q (OfNat.ofNat m / OfNat.ofNat n) :=
  (q_literal m).div (q_literal n)

theorem q_gamma {a b : ℝ} (ha : Q a) (hb : Q b) : Q (Freeze.gamma a b) := by
  have h₁ := (q_literal_ratio 162 1000).mul (ha.sub q_one)
  have h₂ := (q_literal_ratio 21 1000).mul ((q_minimum hb (q_literal_ratio 18 10)).sub q_one)
  exact q_maximum (q_literal_ratio 16 100)
    (q_minimum (q_literal_ratio 405 1000) (((q_literal_ratio 25 100).add h₁).add h₂))

theorem q_masked {a b : ℝ} (ha : Q a) (hb : Q b) (t : ℝ) :
    Q (Freeze.masked a b t) := by
  unfold Freeze.masked
  split
  · have ht : Q (Freeze.baseTheta b) := q_table _ (q_maximum hb (q_literal_ratio 22 100))
    exact ht.mul (q_maximum (q_literal_ratio 2 10)
      (q_minimum (q_literal_ratio 13 10) ((q_one.add ha).sub (q_literal_ratio 95 100))))
  · exact q_zero

#print axioms q_gamma
#print axioms q_masked
end Stitch.Rational
