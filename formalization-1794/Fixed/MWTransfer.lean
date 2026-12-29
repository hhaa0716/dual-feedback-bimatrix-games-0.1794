import Feedback.ApproximateLP
import Fixed.MWInput
import Fixed.Reliable

/-! Transport of an additive two-sided certificate to the real semantics.
The upper endpoint is tested before rounding. Its failure puts the lower
endpoint strictly above the weaker threshold, including the boundary. -/
noncomputable section
namespace Stitch.Fixed
open Bit Feedback.ApproximateLP

variable {U V : Type} [Fintype U] [Fintype V]

private def onShape (a : Fin (Fintype.card U) → ℚ)
    (hn : ∀ i, 0 ≤ a i) (ht : ∑ i, a i = 1) : Game.Dist U where
  w i := (a (Fintype.equivFin U i) : ℝ)
  nn i := by exact_mod_cast hn (Fintype.equivFin U i)
  total := by
    calc
      _ = ∑ k, (a k : ℝ) := Fintype.sum_equiv (Fintype.equivFin U) _ _ (fun _ => rfl)
      _ = 1 := by exact_mod_cast ht

def mwValid (F : U → V → ℝ) (y : Reply U V) : Prop :=
  (y.flag = 0 ∧ ∀ i, Game.avg y.col (F i) ≤ Game.r) ∨
  (y.flag = 1 ∧ ∀ j, Weak.r < Game.avg y.row (fun i => F i j))

def ofCertificate {F : U → V → ℝ} (z : Certificate (mwA F) (1/(mwN : ℚ))) :
    Reply U V where
  flag := if z.upper ≤ 897/5000 then 0 else 1
  row := onShape z.x z.x_nonneg z.x_sum
  col := onShape z.y z.y_nonneg z.y_sum

theorem ofCertificate_valid (F : U → V → ℝ)
    (hw : ∀ i j, (readWire (wire (F i j)) : ℝ) = F i j)
    (hb : ∀ i j, -1 ≤ F i j ∧ F i j ≤ 1)
    (z : Certificate (mwA F) (1/(mwN : ℚ))) :
    mwValid F (ofCertificate z) := by
  by_cases hu : z.upper ≤ 897/5000
  · left
    refine ⟨if_pos hu, ?_⟩
    intro i
    let k := Fintype.equivFin U i
    calc
      _ = ∑ l, (mwA F k l : ℝ) * (z.y l : ℝ) := by
        refine Fintype.sum_equiv (Fintype.equivFin V) _ _ (fun j => ?_)
        dsimp only [k]
        rw [mwA_correct F hw hb i j, mul_comm]
        rfl
      _ ≤ Game.r := by
        unfold Game.r
        have hv := Rat.cast_le (K := ℝ) |>.mpr ((z.primal k).trans hu)
        push_cast at hv
        exact hv
  right
  refine ⟨if_neg hu, ?_⟩
  intro j
  let l := Fintype.equivFin V j
  have hl : (897 : ℚ)/5000 - 1/10^24 < z.lower := by
    have hgap := z.gap
    unfold mwN at hgap
    norm_num at hgap
    linarith only [lt_of_not_ge hu, hgap]
  calc
    Weak.r < ∑ k, (z.x k : ℝ) * (mwA F k l : ℝ) := by
      unfold Weak.r Game.r
      have hv := Rat.cast_lt (K := ℝ) |>.mpr (hl.trans_le (z.dual l))
      push_cast at hv
      exact hv
    _ = _ := by
      symm
      refine Fintype.sum_equiv (Fintype.equivFin U) _ _ (fun i => ?_)
      dsimp only [l]
      rw [mwA_correct F hw hb i j]
      rfl

#print axioms ofCertificate_valid
end Stitch.Fixed
end
