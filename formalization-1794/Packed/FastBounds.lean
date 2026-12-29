import Packed.Weave
import Packed.Bounds

/-! Uniform bounds for all time controls follow from mass validation alone.
They can be omitted from runtime arithmetic. -/
namespace Stitch.Packed
open IntCert

private theorem mass_entry {g : Array Int} (h : validMass g = true) (n : Nat) :
    0 ≤ g[n]?.getD 0 ∧ g[n]?.getD 0 ≤ D := by
  simp only [validMass, Bool.and_eq_true, beq_iff_eq, ← Array.all_toList,
    List.all_eq_true, decide_eq_true_eq] at h
  by_cases hn : n < g.size
  · rw [Array.getElem?_eq_getElem hn, Option.getD_some]
    have hm : g[n] ∈ g.toList := by
      simp
    exact ⟨h.1.2 _ hm, (List.single_le_sum h.1.2 _ hm).trans_eq h.2⟩
  · rw [Array.getElem?_eq_none (by omega)]
    norm_num [D]

private theorem prefix_bound {f : Nat → Int}
    (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 2*D) (n : Nat) :
    0 ≤ ((List.range n).map f).sum ∧ ((List.range n).map f).sum ≤ (n:Int)*(2*D) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, Int.natCast_succ, add_mul, one_mul]
    exact ⟨add_nonneg ih.1 (hf n).1, add_le_add ih.2 (hf n).2⟩

private theorem cost_limit {t b p l u : Int} (isJ : Bool) (k : Nat)
    (ht : 0 ≤ t ∧ t ≤ 3060) (hb : 0 ≤ b ∧ b ≤ 3060)
    (hp : 0 ≤ p ∧ p ≤ 22*D) (hl : 0 ≤ l ∧ l ≤ D) (hu : 0 ≤ u ∧ u ≤ D) :
    goodCost (cost t b p l u isJ k) = true := by
  let w := if k = 0 then 2*l else if k = 1 then l+u else 2*u
  let q := p + if k = 0 then 0 else if k = 1 then 2*l else l+3*u
  let s := t*w + b*q
  let j := if isJ then b*D else 0
  have hw : 0 ≤ w ∧ w ≤ 2*D := by unfold w; split_ifs <;> omega
  have hq : 0 ≤ q ∧ q ≤ 26*D := by unfold q; split_ifs <;> omega
  have hs : 0 ≤ s ∧ s ≤ 3060*(2*D) + 3060*(26*D) := by
    exact ⟨add_nonneg (mul_nonneg ht.1 hw.1) (mul_nonneg hb.1 hq.1),
      add_le_add (mul_le_mul ht.2 hw.2 hw.1 (by decide))
        (mul_le_mul hb.2 hq.2 hq.1 (by decide))⟩
  have hj : 0 ≤ j ∧ j ≤ 3060*D := by
    unfold j
    split
    · exact ⟨mul_nonneg hb.1 (by decide), mul_le_mul_of_nonneg_right hb.2 (by decide)⟩
    · decide
  change goodCost ⟨3060*w,s,if t < 1785 then s else 1785*w,j,
    if t < 1785 then j else 0⟩ = true
  rw [goodCost, decide_eq_true_eq]
  simp only [abs_le]
  unfold D at hw hs hj
  split_ifs <;> omega

private theorem times_bounds : ∀ i : Fin 11,
    let t := times[i.val]?.getD 0
    let b := times[i.val+1]?.getD 0 - t
    (0 ≤ t ∧ t ≤ 3060) ∧ 0 ≤ b ∧ b ≤ 3060 := by decide

theorem valid_costs {g : Array Int} (h : validMass g = true)
    (isJ : Bool) (i : Fin 11) (k : Fin 3) :
    goodCost (segmentCost g isJ i k) = true := by
  let off : Nat := if isJ then 0 else 22
  let f := fun j : Nat => g[off+j]?.getD 0 + g[off+11+j]?.getD 0
  have hf (j : Nat) : 0 ≤ f j ∧ f j ≤ 2*D := by
    have l := mass_entry h (off+j)
    have r := mass_entry h (off+11+j)
    unfold f
    omega
  have hp := prefix_bound hf i.val
  refine cost_limit isJ k.val (times_bounds i).1 (times_bounds i).2
    ⟨hp.1, hp.2.trans ?_⟩ (mass_entry h (off+i.val)) (mass_entry h (off+11+i.val))
  unfold D
  omega

#print axioms valid_costs
end Stitch.Packed
