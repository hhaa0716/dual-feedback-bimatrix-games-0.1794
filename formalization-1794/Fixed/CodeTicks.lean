import Fixed.RationalGate

/-! The rational evaluator's charge function. It assigns one charge to
each occurrence in the syntax tree and takes the operand widths from the
evaluated children. It includes both subtrees of every comparison and the
integer execution of every matrix query. -/
namespace Stitch.Fixed.Code
open Bit

def ticks (c : Code) (a : ℕ → ℚ) : ℕ :=
  match c with
  | .atom i => rationalWidth (a i) + 2
  | .lit q => rationalWidth q + 2
  | .add u v => u.ticks a + v.ticks a + ratPairTicks (u.eval a) (v.eval a)
  | .sub u v => u.ticks a + v.ticks a + ratPairTicks (u.eval a) (v.eval a)
  | .mul u v => u.ticks a + v.ticks a + ratPairTicks (u.eval a) (v.eval a)
  | .div u v => u.ticks a + v.ticks a + ratPairTicks (u.eval a) (v.eval a)
  | .branch u v w z =>
    u.ticks a + v.ticks a + w.ticks a + z.ticks a +
      ratPairTicks (u.eval a) (v.eval a) + ratPairTicks (w.eval a) (z.eval a)
  | .total _ f => (∑ i, (f i).ticks a) + ratSumTicks (fun i => (f i).eval a)
  | @Code.best _ _ k f =>
    (∑ i, (f i).ticks a) + ratMaxTicks k (fun i => (f i).eval a)
  | @Code.lp _ _ _ _ p f =>
    let F := fun i j => (f i j).eval a
    (∑ i, ∑ j, (f i j).ticks a) + gateTicks F + rationalWidth (gate p F) + 2

variable {U V : Type} [Fintype U] [Fintype V]
    {z : U → Code} {a : ℕ → ℚ} {f : U → ℝ} {t : U → ℕ}

private theorem sum_reindexed (ht : ∀ i, (z i).ticks a = t i) :
    (∑ i, (reindex z i).ticks a) = ∑ i, t i :=
  Fintype.sum_equiv (Fintype.equivFin U).symm _ _ (fun _ => ht _)

private theorem rat_reindexed (hv : ∀ i, ((z i).eval a : ℝ) = f i) :
    ∀ i, ((reindex z (Fintype.equivFin U i)).eval a : ℝ) = f i := by
  intro i
  simp only [reindex, Equiv.symm_apply_apply, hv]

theorem total_ticks (hv : ∀ i, ((z i).eval a : ℝ) = f i)
    (ht : ∀ i, (z i).ticks a = t i) :
    (total _ (reindex z)).ticks a = (∑ i, t i) + sumTicks f := by
  rw [ticks, sum_reindexed ht]
  exact congrArg _ (ratSumTicks_eq (q := fun i => (reindex z i).eval a) (rat_reindexed hv))

theorem best_ticks [Nonempty U] (hv : ∀ i, ((z i).eval a : ℝ) = f i)
    (ht : ∀ i, (z i).ticks a = t i) :
    (best _ (Fintype.equivFin U (Classical.arbitrary U)) (reindex z)).ticks a =
      (∑ i, t i) + maxTicks f := by
  rw [ticks, sum_reindexed ht]
  exact congrArg _ (ratMaxTicks_eq (q := fun i => (reindex z i).eval a) (rat_reindexed hv))

theorem matrix_ticks [Nonempty U] [Nonempty V]
    {F : U → V → ℝ} {z : U → V → Code} {t : U → V → ℕ}
    {p : Option (Fin (Fintype.card U) ⊕ Fin (Fintype.card V))} {v : ℝ}
    (hv : ∀ i j, ((z i j).eval a : ℝ) = F i j)
    (ht : ∀ i j, (z i j).ticks a = t i j)
    (he : ((lp _ _ p (matrix z)).eval a : ℝ) = v) :
    (lp _ _ p (matrix z)).ticks a =
      (∑ i, ∑ j, t i j) + (rawContract mwContract).ticks F + width v + 2 := by
  have hs : (∑ i, ∑ j, (matrix z i j).ticks a) = ∑ i, ∑ j, t i j := by
    refine Fintype.sum_equiv (Fintype.equivFin U).symm _ _ fun _ => ?_
    exact Fintype.sum_equiv (Fintype.equivFin V).symm _ _ (fun _ => ht _ _)
  rw [← he, rational_width]
  simp only [ticks, eval, hs, lp_ticks F z a hv]

#print axioms matrix_ticks
end Stitch.Fixed.Code
