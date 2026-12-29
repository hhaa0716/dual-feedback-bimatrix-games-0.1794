import Stitch.Polar

/-!
# Endpoint tests for the polarization used by the numerical checker

First commute the affine functional with the average. Then enumerate the
six permutations and two choices of side for an arbitrary scalar function.
This keeps the combinatorics independent of the particular branch formulas.
-/
namespace Stitch.Polar
noncomputable section
open Static

private def applyL (L : Functional) (x : ℝ) (p : Param) : ℝ :=
  L.const + L.a*x + L.m*p.m + L.c*p.c + L.am*p.am + L.ac*p.ac

private theorem applyL_avg (L : Functional) (x : Fin 12 → ℝ) (p : Fin 12 → Param) :
    applyL L ((∑ k, x k)/12) (mean12 p) =
      (∑ k, applyL L (x k) (p k))/12 := by
  simp only [applyL, mean12, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  ring

private def six (g : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) : ℝ :=
  (g x y z + g x z y + g y x z + g y z x + g z x y + g z y x)/6

private def pair (g : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (s t x y z : ℝ) : ℝ :=
  (g x y z s t + g x y z t s)/2

private theorem pair_diag (g : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (s : ℝ) :
    pair g s s = fun x y z => g x y z s s := by
  funext x y z
  unfold pair
  ring

private theorem sum12 (f : Fin 12 → ℝ) :
    (∑ k, f k) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := by
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero, add_assoc]
  rfl

private theorem enumerate (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) :
    (∑ k : Fin 12, g (perm k).1 (perm k).2.1 (perm k).2.2 (side k) (1-side k)) =
      g 0 1 2 0 1 + g 0 1 2 1 0 + g 0 2 1 0 1 + g 0 2 1 1 0 +
      g 1 0 2 0 1 + g 1 0 2 1 0 + g 1 2 0 0 1 + g 1 2 0 1 0 +
      g 2 0 1 0 1 + g 2 0 1 1 0 + g 2 1 0 0 1 + g 2 1 0 1 0 := by
  rw [sum12]
  rfl

private theorem perm_avg (g : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (a c : ℕ → ℝ) :
    (∑ k : Fin 12, g (a (perm k).1) (a (perm k).2.1) (a (perm k).2.2)
        (c (side k)) (c (1-side k)))/12 =
      six (pair g (c 1) (c 0)) (a 0) (a 1) (a 2) := by
  rw [enumerate (fun x y z s t => g (a x) (a y) (a z) (c s) (c t))]
  unfold six pair
  ring

private theorem cubic (B : Cover.Box) (g : ℝ → ℝ → ℝ → ℝ) (r : ℝ)
    (h : ∀ i : Fin 4, six g (A B i 0) (A B i 1) (A B i 2) ≤ r) :
    CubicTest B.a₀ B.a₁ r g := by
  have h0 : six g B.a₀ B.a₀ B.a₀ ≤ r := h 0
  have h1 : six g B.a₁ B.a₀ B.a₀ ≤ r := h 1
  have h2 : six g B.a₁ B.a₁ B.a₀ ≤ r := h 2
  have h3 : six g B.a₁ B.a₁ B.a₁ ≤ r := h 3
  unfold six at h0 h1 h2 h3
  exact ⟨le_trans (le_of_eq (by ring)) h0, le_trans (le_of_eq (by ring)) h1,
    le_trans (le_of_eq (by ring)) h2, le_trans (le_of_eq (by ring)) h3⟩

/-- The 4 × 3 endpoint controls are precisely the three tests used by
`Static.blossom_certificate`, including the symmetrized middle test. -/
theorem tests (B : Cover.Box) (e : Axes.Branch) (L : Static.Functional) (bound : ℝ)
    (hh : ∀ i j, L.const + L.a * meanA B i + L.m * (meanP B e i j).m +
      L.c * (meanP B e i j).c + L.am * (meanP B e i j).am +
      L.ac * (meanP B e i j).ac ≤ bound) :
    CubicTest B.a₀ B.a₁ bound (fun x y z =>
      polar L (Axes.mass e) Freeze.factor Freeze.baseTheta x y z B.b₀ B.b₀) ∧
    CubicTest B.a₀ B.a₁ bound (fun x y z =>
      (polar L (Axes.mass e) Freeze.factor Freeze.baseTheta x y z B.b₀ B.b₁ +
       polar L (Axes.mass e) Freeze.factor Freeze.baseTheta x y z B.b₁ B.b₀)/2) ∧
    CubicTest B.a₀ B.a₁ bound (fun x y z =>
      polar L (Axes.mass e) Freeze.factor Freeze.baseTheta x y z B.b₁ B.b₁) := by
  let g := polar L (Axes.mass e) Freeze.factor Freeze.baseTheta
  have test (j : Fin 3) : CubicTest B.a₀ B.a₁ bound (pair g (b B j 1) (b B j 0)) := by
    apply cubic
    intro i
    rw [← perm_avg]
    exact (applyL_avg L (first B i) (term B e i j)).symm.le.trans (hh i j)
  have t0 : CubicTest B.a₀ B.a₁ bound (pair g B.b₀ B.b₀) := test 0
  have t2 : CubicTest B.a₀ B.a₁ bound (pair g B.b₁ B.b₁) := test 2
  rw [pair_diag] at t0 t2
  exact ⟨t0, test 1, t2⟩

#print axioms tests

end
end Stitch.Polar
