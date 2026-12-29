import Stitch.Blossom
import Stitch.IntScore
import Stitch.Certificates
import Stitch.Fine
import Numeric.Tight

/-! The actual integer program is linked to the discrete static hypothesis.
No integration or approximation hypothesis appears in these theorems. -/
namespace Stitch.Verified
open IntCert Certificates Envelope
noncomputable section

theorem leaf_tests {B : Cover.Box} (hB : Cover.Leaf B)
    {g dual vs} (ok : checkLeaf B g dual = some vs) :
    normalized (decodeMass g true) (decodeMass g false) ∧
    BoxTests B (decodeMass g true) (decodeMass g false) := by
  have hg := (checkLeaf_valid ok).2
  refine ⟨normalized_real hg, ?_⟩
  intro e he i t y hy
  obtain ⟨p, l, v, hb, hc, _⟩ :=
    checkLeaf_control ok (clipOf e) ((active_iff B e).mpr he) i t i.isLt t.isLt
  obtain ⟨ha, hr⟩ := blossom_real hB e i t hb
  rw [← ha]
  exact score_bound (B := B) (l := l) hg hc hr y hy

theorem real_leaf {B : Cover.Box} (hB : Cover.Leaf B)
    {g dual vs} (ok : checkLeaf B g dual = some vs)
    {a b z : ℝ} (ha : Endgame.slope a) (hc : Cover.Contains B a b z) :
    pointBound a b z (decodeMass g true) (decodeMass g false) := by
  obtain ⟨hn, ht⟩ := leaf_tests hB ok
  exact leaf_bound hB hn ht ha hc

/-- Full real continuum of the tightest leaf. Its data are checked by
kernel reduction inside Numeric.Tight. -/
theorem tight {a b z : ℝ} (ha : Endgame.slope a)
    (hc : Cover.Contains Tight.box a b z) :
    pointBound a b z (decodeMass Tight.mass true) (decodeMass Tight.mass false) :=
  real_leaf Tight.member Tight.accepted ha hc

theorem cover_listed (ok : VerifiedCover) : listed := by
  intro B hB
  obtain ⟨g,dual,vs,h⟩ := ok.leaf hB
  exact ⟨_, _, leaf_tests hB h⟩

theorem static_1794 (ok : VerifiedCover) : Endgame.StaticHyp Endgame.windows :=
  Fine.static_of_points (points (cover_listed ok))

theorem static_chunks {parts : List (List ByteArray)} (ok : verifyChunks parts = true) :
    Endgame.StaticHyp Endgame.windows :=
  static_1794 (verifiedCover_of_chunks ok)

#print axioms leaf_tests
#print axioms real_leaf
#print axioms tight
#print axioms static_1794
#print axioms static_chunks
end
end Stitch.Verified

