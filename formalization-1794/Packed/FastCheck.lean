import Packed.FastTest
import Packed.FastFormula
import Packed.FastBounds
import Packed.FastBlossom
import Packed.FastCost

namespace Stitch.Packed.Fast
open IntCert

private theorem all_good {g : Array Int} (h : validMass g = true) (j : Bool) :
    (List.ofFn fun i => List.ofFn (segmentCost g j i)).flatten.all goodCost = true := by
  apply List.all_eq_true.mpr
  intro x hx
  obtain ⟨_,hi,hk⟩ := List.mem_flatten.mp hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hi
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hk
  exact valid_costs h j i k

theorem sound {u : Cover.Box} (h : Checked u) : Stitch.Kernel.Accepted u := by
  obtain ⟨g,m,h⟩ := h
  unfold test at h
  dsimp only at h
  rw [quickCost_eq, quickCost_eq] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hg,hs⟩, hj⟩, hd⟩, hc⟩ := h
  apply Packed.accepted u g (m.map lift)
  unfold Packed.test
  dsimp only
  rw [(kernel_costs g).1, (kernel_costs g).2, weave_eq, weave_eq]
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨hg,goodrows hs⟩,all_good hg true⟩,all_good hg false⟩,
    List.all_eq_true.mpr ?_⟩
  rintro ⟨k,r⟩ hr
  have ht := List.all_eq_true.mp hc (k,r) hr
  dsimp only at ht ⊢
  let l := m[r]?.getD default
  have hl : (m.map lift)[r]?.getD default = lift l := by
    unfold l
    rw [List.getElem?_map]
    cases m[r]? <;> rfl
  rw [hl]
  unfold testControl at ht
  rw [quickBlossom_eq] at ht
  unfold Packed.testLine
  cases hb : blossom u k with
  | none => simp [hb] at ht
  | some p =>
    simp only [hb, Bool.and_eq_true, decide_eq_true_eq] at ht
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨ht.1.1, goodparam ht.1.2⟩, ?_⟩
    rw [← line_eq l ht.1.2 hs hj hd]
    exact ht.2

#print axioms sound
end Stitch.Packed.Fast
