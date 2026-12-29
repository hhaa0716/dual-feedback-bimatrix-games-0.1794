import Stitch.Envelope
import Stitch.Endpoints

/-! Finite controls on each active branch of a leaf bound the entire real box. -/
namespace Stitch.Certificates
noncomputable section
open Static Envelope Partition

def BoxTests (B : Cover.Box) (j d : Partition.Mass) : Prop :=
  ∀ e, Axes.Active e B.a₀ B.a₁ B.b₀ B.b₁ → ∀ i t,
    ∀ y : Seg → Fin 3 → V8,
    (∀ s k, InCube (y s k) ∧ Feasible (rows B) Endgame.ρ (y s k)) →
    score j d y B.z₁ (Polar.meanA B i) (Polar.meanP B e i t) ≤ limit

theorem leaf_bound {B : Cover.Box} (hl : Cover.Leaf B) {j d : Partition.Mass}
    (hn : normalized j d) (tests : BoxTests B j d)
    {a b z : ℝ} (ha : Endgame.slope a) (hc : Cover.Contains B a b z) :
    pointBound a b z j d := by
  intro y hy
  have hk := hl.knots
  obtain ⟨e, he, hm, t, u, ht, hu, ha', hm₁, hm₂, hv, hθ⟩ :=
    Axes.cover hc.loA hc.hiA hc.loB hc.hiB hk.loA hk.fact hk.cap hk.theta
  have hy' (s : Seg) (k : Fin 3) :
      InCube (y s k) ∧ Feasible (rows B) Endgame.ρ (y s k) :=
    ⟨(hy s k).1, relax (hy s k).1 hc.loB hc.hiB hc.loZ hc.hiZ (hy s k).2⟩

  let L := linearize (score j d y B.z₁)
  have hupp (i : Fin 4) (o : Fin 3) :
      applyL L (Polar.meanA B i) (Polar.meanP B e i o) ≤ limit := by
    rw [show L = linearize (score j d y B.z₁) from rfl, ← score_affine j d y B.z₁ _ _]
    exact tests e he i o y hy'
  obtain ⟨c₀,c₁,c₂⟩ := Polar.tests B e L limit hupp
  have hi := blossom_certificate L (Axes.mass e) Freeze.factor Freeze.baseTheta
      ht hu ha' hm₁ hm₂ hv hθ c₀ c₁ c₂
  refine (mono_cap j d y hc.hiZ ha hn.2.1).trans ?_
  rw [score_affine j d y B.z₁ a (exactParam a b)]
  rw [polar, hm] at hi
  have heq : Freeze.theta a b = Freeze.factor a * Freeze.baseTheta b :=
    mul_comm _ _
  simp only [applyL, exactParam, Endgame.mixMass, Endgame.g, heq]
  exact hi

def listed : Prop := ∀ B, Cover.Leaf B →
  ∃ j d, normalized j d ∧ BoxTests B j d

theorem points (hc : listed) : pointwise := by
  intro a b z ha hb hz
  obtain ⟨B,hl,hi⟩ := Cover.covers ha hb hz
  obtain ⟨j,d,hn,ht⟩ := hc B hl
  exact ⟨j,d,hn,leaf_bound hl hn ht ha hi⟩

#print axioms leaf_bound
#print axioms points
end
end Stitch.Certificates

