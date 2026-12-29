import Fixed.Code
import Fixed.MW

/-! Compile finite-index wiring into the cardinality-based instruction set.
Reindexing happens once for the shape, outside evaluation. -/
noncomputable section
namespace Stitch.Fixed.Code
open Bit

variable {U V : Type} [Fintype U] [Fintype V] {α : Type}

def reindex (f : U → α) (i : Fin (Fintype.card U)) : α :=
  f ((Fintype.equivFin U).symm i)

def matrix (f : U → V → α) (i : Fin (Fintype.card U)) (j : Fin (Fintype.card V)) : α :=
  f ((Fintype.equivFin U).symm i) ((Fintype.equivFin V).symm j)

theorem size_sum (f : U → Code) : (∑ i, (reindex f i).size) = ∑ i, (f i).size :=
  Fintype.sum_equiv (Fintype.equivFin U).symm _ _ (fun _ => rfl)

theorem size_matrix (f : U → V → Code) :
    (∑ i, ∑ j, (matrix f i j).size) = ∑ i, ∑ j, (f i j).size := by
  refine Fintype.sum_equiv (Fintype.equivFin U).symm _ _ fun _ => ?_
  exact Fintype.sum_equiv (Fintype.equivFin V).symm _ _ (fun _ => rfl)

variable {a : ℕ → ℚ} {f : U → Code} {g : U → ℝ}

theorem total_eval (h : ∀ i, ((f i).eval a : ℝ) = g i) :
    ((total _ (reindex f)).eval a : ℝ) = ∑ i, g i := by
  rw [eval, Rat.cast_sum]
  exact Fintype.sum_equiv (Fintype.equivFin U).symm _ _ (fun i => h _)

variable [Nonempty U]

theorem best_eval (seed : Fin (Fintype.card U)) (h : ∀ i, ((f i).eval a : ℝ) = g i) {v : ℝ}
    (hv : (∃ i, v = g i) ∧ ∀ i, g i ≤ v) :
    ((best _ seed (reindex f)).eval a : ℝ) = v := by
  let y := fun i => (reindex f i).eval a
  change (↑(Finset.univ.sup' Finset.univ_nonempty y) : ℝ) = v
  apply le_antisymm
  · obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty y
    rw [hi]
    exact (h _).trans_le (hv.2 _)
  · obtain ⟨i,hi⟩ := hv.1
    rw [hi, ← h i]
    apply Rat.cast_le.mpr
    have hz := Finset.le_sup' y (Finset.mem_univ (Fintype.equivFin U i))
    simpa only [y, reindex, Equiv.symm_apply_apply] using hz

variable [Nonempty V]

omit [Nonempty U] [Nonempty V] in
theorem table (F : U → V → ℝ) (u : U → V → ℚ)
    (h : ∀ i j, (u i j : ℝ) = F i j) :
    (fun i j => max (-1) (min 1 (matrix u i j))) = mwA F := by
  have hw (i j) : u i j = readWire (wire (F i j)) := by
    apply Rat.cast_injective (α := ℝ)
    have hq : Rational.Q (F i j) := ⟨_,(h i j).symm⟩
    rw [h, (fits_rat hq).choose_spec.read_wire]
  funext i j
  simp only [matrix, hw, mwA]

theorem lp_eval (proj : Reply U V → ℝ)
    (hp : proj = Reply.flag ∨ (∃ i, proj = fun y => y.row.w i) ∨
      (∃ j, proj = fun y => y.col.w j)) :
    ∃ p : Option (Fin (Fintype.card U) ⊕ Fin (Fintype.card V)),
      ∀ (F : U → V → ℝ) (z : U → V → Code) (a : ℕ → ℚ),
      (∀ i j, ((z i j).eval a : ℝ) = F i j) →
      ((lp _ _ p (matrix z)).eval a : ℝ) = proj (mwReply F) := by
  have transport (F : U → V → ℝ) (z : U → V → Code) (a : ℕ → ℚ)
      (h : ∀ i j, ((z i j).eval a : ℝ) = F i j) :
      (fun i j => max (-1) (min 1 ((matrix z i j).eval a))) = mwA F :=
    table F (fun i j => (z i j).eval a) h
  rcases hp with rfl | ⟨i,rfl⟩ | ⟨j,rfl⟩
  · refine ⟨none, fun F z a h => ?_⟩
    rw [eval, gate, transport F z a h, mwReply_flag]
    simp only [mwN, apply_ite Rat.cast, Rat.cast_zero, Rat.cast_one]
    rfl
  · refine ⟨some (.inl (Fintype.equivFin U i)), fun F z a h => ?_⟩
    rw [eval, gate, transport F z a h]
    rfl
  · refine ⟨some (.inr (Fintype.equivFin V j)), fun F z a h => ?_⟩
    rw [eval, gate, transport F z a h]
    rfl

#print axioms lp_eval
end Stitch.Fixed.Code
end
