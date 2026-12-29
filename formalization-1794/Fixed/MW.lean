import Fixed.MWTransfer
import OracleCost.ApproximateOracleContract
import Stitch.Minimax

/-! Real semantics for the finite integer solver. On every rational table
the branch used is exactly the explicitly metered execution. The extension
off rational tables supplies total semantics for intermediate statements
quantifying over all real inputs. -/
noncomputable section
namespace Stitch.Fixed
open Bit Feedback.ApproximateEncodedOracle

variable {U V : Type} [Fintype U] [Fintype V] [Nonempty U] [Nonempty V]

def mwReply (F : U → V → ℝ) : Reply U V :=
  ofCertificate (certificate (mwA F) mwN mwN_pos (mwA_box F))

theorem mwReply_flag (F : U → V → ℝ) :
    (mwReply F).flag = if rat (solve (mwA F) mwN).value.upper ≤ 897/5000 then 0 else 1 :=
  rfl

theorem mwReply_row (F : U → V → ℝ) (i : U) :
    (mwReply F).row.w i =
      let out := (solve (mwA F) mwN).value
      (rat (out.rowNumerators[Fintype.equivFin U i], out.rowDen) : ℝ) :=
  rfl

theorem mwReply_col (F : U → V → ℝ) (j : V) :
    (mwReply F).col.w j =
      let out := (solve (mwA F) mwN).value
      (rat (out.colNumerators[Fintype.equivFin V j], out.colDen) : ℝ) :=
  rfl

private theorem real_reply (F : U → V → ℝ) : ∃ y, mwValid F y := by
  rcases Game.finite_minimax U V F with ⟨y,hy⟩ | ⟨x,hx⟩
  · exact ⟨⟨0, Game.point (Classical.arbitrary U), y⟩, .inl ⟨rfl, hy⟩⟩
  · refine ⟨⟨1, x, Game.point (Classical.arbitrary V)⟩, .inr ⟨rfl, ?_⟩⟩
    exact fun j => lt_trans (sub_lt_self _ (by positivity : (0 : ℝ) < 1/10^24)) (hx j)

open scoped Classical in
def mw : Solver where
  solve F := if ∀ i j, (readWire (wire (F i j)) : ℝ) = F i j then mwReply F
    else (real_reply F).choose

theorem mw_solve (F : U → V → ℝ) {n : ℕ} (h : ∀ i j, Fits n (F i j)) :
    mw.solve F = mwReply F := by
  unfold mw
  exact if_pos (fun i j => (h i j).read_wire)

theorem mw_agree (F : U → V → ℝ) (h : Rational.QMat F) : mw.solve F = mwReply F := by
  unfold mw
  exact if_pos (fun i j => (fits_rat (h i j)).choose_spec.read_wire)

instance mw_ok : Reliable mw where
  spec F hb := by
    change mwValid F (mw.solve F)
    unfold mw
    dsimp only
    split
    · rename_i hw
      exact ofCertificate_valid F hw hb (certificate (mwA F) mwN mwN_pos (mwA_box F))
    exact (real_reply F).choose_spec

#print axioms mw_ok
#print axioms mw_solve
end Stitch.Fixed
end
