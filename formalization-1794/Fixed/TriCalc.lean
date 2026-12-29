import Fixed.Tri
import Bit.Query

/-! Finite formulas for all 729 ordered triples of active constraints.
Cramer's rule uses total field division. The acceptance test checks the
candidate against every constraint, including both mass bounds. -/

noncomputable section
namespace Stitch.Fixed
open Bit

variable {X : Type} {M : Model X} {d : ℕ}
    {F : X → Tri.U → Tri.V → ℝ}

private theorem det_depth {A : X → Matrix (Fin 3) (Fin 3) ℝ}
    (h : ∀ i j, Calc M d (fun x => A x i j)) :
    Calc M (d+7) (fun x => (A x).det) := by
  have mul3 (i j k : Fin 3) : Calc M (d+2) (fun x =>
      A x 0 i * A x 1 j * A x 2 k) :=
    ((h 0 i).mul (h 1 j)).mul (h 2 k).step
  simp_rw [Matrix.det_fin_three]
  have p := (mul3 0 1 2).sub (mul3 0 2 1)
  have q := p.sub (mul3 1 0 2).step
  have u := q.add (mul3 1 2 0).step.step
  have v := u.add (mul3 2 0 1).step.step.step
  exact v.sub (mul3 2 1 0).step.step.step.step

private theorem minus_one_depth : Calc M d (fun _ => (-1 : ℝ)) :=
  literal ⟨-1,1,by decide,by simpa using (Nat.one_le_two_pow (n := M.n)),
    Nat.one_le_two_pow,by norm_num⟩

private theorem coeff_depth (h : Mat M d F) (i : Tri.Rows) (j : Tri.V) :
    Calc M d (fun x => Tri.coeff (F x) i j) := by
  rcases i with i | i | b
  · exact h i j
  · by_cases e : j = i
    · subst j
      simpa [Tri.coeff] using (minus_one_depth (M := M) (d := d))
    · simpa [Tri.coeff, e, Ne.symm e] using (zero (M := M) (d := d))
  · cases b <;> first | exact one | exact minus_one_depth

private theorem bound_depth (i : Tri.Rows) :
    Calc M d (fun _ => Tri.bound i) := by
  rcases i with i | i | b
  · exact calc_r
  · exact zero
  · cases b <;> first | exact one | exact minus_one_depth

private theorem cand_depth (h : Mat M d F) (f : Tri.Basis) (k : Tri.V) :
    Calc M (d+8) (fun x => Tri.cand (F x) f k) := by
  have a (i j : Tri.V) : Calc M d (fun x => Tri.basis (F x) f i j) :=
    coeff_depth h (f i) j
  have b (i j : Tri.V) : Calc M d (fun x =>
      ((Tri.basis (F x) f).updateCol k (Tri.bound ∘ f)) i j) := by
    by_cases e : j = k
    · subst j
      simp only [Matrix.updateCol_self, Function.comp_apply]
      exact bound_depth _
    · simp only [Matrix.updateCol_ne e]
      exact a i j
  exact (det_depth (A := fun x =>
      (Tri.basis (F x) f).updateCol k (Tri.bound ∘ f)) b).div
    (det_depth (A := fun x => Tri.basis (F x) f) a)

private theorem fail_depth (h : Mat M d F) (f : Tri.Basis) :
    Calc M (d+12) (fun x => Tri.fail (F x) f) := by
  have n : Fintype.card Tri.V ≤ M.n := by
    rw [Fintype.card_fin]
    have := M.big
    omega
  have m : Fintype.card Tri.Rows ≤ M.n := by
    simp only [Tri.Rows,Tri.U,Tri.V,Fintype.card_sum,Fintype.card_prod,
      Fintype.card_bool,Fintype.card_fin]
    have := M.big
    omega
  have a (i : Tri.Rows) : Calc M (d+10) (fun x =>
      (Tri.coeff (F x)).mulVec (Tri.cand (F x) f) i) :=
    Calc.sum (f := fun x j => Tri.coeff (F x) i j * Tri.cand (F x) f j)
      n (fun j => ((coeff_depth h i j).up (by omega : d ≤ d+8)).mul (cand_depth h f j))
  exact Calc.sum (f := fun x i =>
      if (Tri.coeff (F x)).mulVec (Tri.cand (F x) f) i ≤ Tri.bound i then 0 else 1)
    m (fun i => (a i).ite (bound_depth i) zero one)

theorem tri_depth (h : Mat M d F) :
    Calc M (d+60) (fun x => (tri (F x)).flag) ∧
    Vec M (d+60) (fun x => (tri (F x)).col) := by
  have n : Fintype.card Tri.Basis ≤ M.n := by
    simp only [Tri.Basis,Tri.Rows,Tri.U,Tri.V,Fintype.card_fun,Fintype.card_sum,
      Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
    have := M.big
    omega
  let v := fun x => Tri.fail (F x)
  have hv (i : Tri.Basis) : Calc M (d+12) (fun x => v x i) := fail_depth h i
  have t : Calc M (d+22) (fun x => v x (Tri.win (F x))) :=
    calc_pick (f := v) (g := v) n hv hv
  constructor
  · exact (t.ite zero zero one).up (by omega)
  · intro j
    have p : Calc M (d+22) (fun x => Tri.cand (F x) (Tri.win (F x)) j) :=
      calc_pick (f := v) (g := fun x f => Tri.cand (F x) f j) n hv
        (fun f => (cand_depth h f j).up (by omega))
    have q : Calc M (d+22) (fun _ => (Game.point (0 : Tri.V)).w j) := by
      by_cases e : j = 0
      · simpa [Game.point,e] using (one (M := M) (d := d+22))
      · simpa [Game.point,e] using (zero (M := M) (d := d+22))
    simp_rw [tri_col]
    exact (t.ite zero p q).up (by omega)

#print axioms tri_depth
end Stitch.Fixed
end

