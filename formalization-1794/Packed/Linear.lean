import Packed.Weave
import Packed.Positive
import Packed.Test

/-! Lift the exact integer formulas through the lane representation. -/
namespace Stitch.Packed
open IntCert

private theorem enc_add (x y : Vec) :
    enc (fun i k => x i k + y i k) = enc x + enc y := by
  simp only [enc, add_mul, Finset.sum_add_distrib]

private theorem enc_sub (x y : Vec) :
    enc (fun i k => x i k - y i k) = enc x - enc y := by
  simp only [enc, sub_mul, Finset.sum_sub_distrib]

private theorem enc_neg (x : Vec) :
    enc (fun i k => -(x i k)) = -enc x := by
  simp only [enc, neg_mul, Finset.sum_neg_distrib]

private theorem enc_left (a : Int) (x : Vec) :
    enc (fun i k => a * x i k) = a * enc x := by
  simp only [enc, Finset.mul_sum, mul_assoc]

private theorem enc_right (x : Vec) (a : Int) :
    enc (fun i k => x i k * a) = enc x * a := by
  simp only [enc, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

private def encDual (l : Fin 11 → Fin 3 → Dual) : Dual :=
  ⟨enc (fun i k => (l i k).l0), enc (fun i k => (l i k).l1),
   enc (fun i k => (l i k).l2), enc (fun i k => (l i k).l3),
   enc (fun i k => (l i k).l4), enc (fun i k => (l i k).l5)⟩

private theorem unpack (l : Words) (hl : l.valid = true) :
    l.raw = encDual l.atLane ∧ ∀ i k, fits (l.atLane i k) := by
  simp only [Words.valid, Bool.and_eq_true] at hl
  obtain ⟨⟨⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩,h₄⟩,h₅⟩ := hl
  obtain ⟨e₀,w₀⟩ := ok_read _ h₀
  obtain ⟨e₁,w₁⟩ := ok_read _ h₁
  obtain ⟨e₂,w₂⟩ := ok_read _ h₂
  obtain ⟨e₃,w₃⟩ := ok_read _ h₃
  obtain ⟨e₄,w₄⟩ := ok_read _ h₄
  obtain ⟨e₅,w₅⟩ := ok_read _ h₅
  refine ⟨?_, fun i k => ⟨w₀ i k,w₁ i k,w₂ i k,w₃ i k,w₄ i k,w₅ i k⟩⟩
  simp only [Words.raw, encDual, Words.atLane, e₀, e₁, e₂, e₃, e₄, e₅]

set_option maxHeartbeats 1000000 in
private theorem packed_eq {p : Param} {s : Rows}
    {j d : Fin 11 → Fin 3 → Cost} {l : Fin 11 → Fin 3 → Dual}
    (hp : goodParam p = true) (hs : goodRows s = true)
    (hj : ∀ i k, goodCost (j i k) = true)
    (hd : ∀ i k, goodCost (d i k) = true) (hl : ∀ i k, fits (l i k)) :
    packedBound s (encDual l) (objective p (encCost j) (encCost d)) =
      enc (fun i k => bound s (l i k) (objective p (j i k) (d i k))) := by
  let v := fun i k => residual s (l i k) (objective p (j i k) (d i k))
  have bounds := fun i k => residual_bounds hp hs (hj i k) (hd i k) (hl i k)
  have h₀ := pos_eq (fun i k => (v i k).xj) (fun i k => (bounds i k).1)
  have h₁ := pos_eq (fun i k => (v i k).yj) (fun i k => (bounds i k).2.1)
  have h₂ := pos_eq (fun i k => (v i k).xj') (fun i k => (bounds i k).2.2.1)
  have h₃ := pos_eq (fun i k => (v i k).yj') (fun i k => (bounds i k).2.2.2.1)
  have h₄ := pos_eq (fun i k => (v i k).xd) (fun i k => (bounds i k).2.2.2.2.1)
  have h₅ := pos_eq (fun i k => (v i k).yd) (fun i k => (bounds i k).2.2.2.2.2.1)
  have h₆ := pos_eq (fun i k => (v i k).xd') (fun i k => (bounds i k).2.2.2.2.2.2.1)
  have h₇ := pos_eq (fun i k => (v i k).yd') (fun i k => (bounds i k).2.2.2.2.2.2.2.1)
  unfold bound positiveSum
  rw [enc_add, enc_add, enc_add, enc_add, enc_add, enc_add, enc_add, enc_add]
  rw [← h₀, ← h₁, ← h₂, ← h₃, ← h₄, ← h₅, ← h₆, ← h₇]
  simp only [packedBound, posSum, v, IntCert.residual, objective, rhs, encDual, encCost,
    enc_sub, enc_add, enc_neg, enc_left, enc_right]


theorem packed_line {p : Param} {s : Rows} {z dp : Int}
    {j d : Fin 11 → Fin 3 → Cost} {l : Words}
    (hp : goodParam p = true) (hs : goodRows s = true)
    (hj : ∀ i k, goodCost (j i k) = true)
    (hd : ∀ i k, goodCost (d i k) = true) (hl : l.valid = true)
    (ht : initial p z dp + line p s (encCost j) (encCost d) l < threshold) :
    ∃ v, calcControl p s z dp (controlTerms j d l.atLane) = some v := by
  obtain ⟨he,hf⟩ := unpack l hl
  rw [line, he, packed_eq hp hs hj hd hf] at ht
  let c := fun i k => bound s (l.atLane i k) (objective p (j i k) (d i k))
  have hm : ∀ i k, c i k ≤ (2:Int)^120 :=
    fun i k => (residual_bounds hp hs (hj i k) (hd i k) (hf i k)).2.2.2.2.2.2.2.2
  have hb := lt_of_le_of_lt (add_le_add (le_refl (initial p z dp)) (total_eq c hm)) ht
  have hv : (controlTerms j d l.atLane).all (fun t => validDual t.2.2) = true := by
    apply List.all_eq_true.mpr
    intro x hx
    obtain ⟨_,hi,hk⟩ := List.mem_flatten.mp hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hi
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hk
    exact dual_ok (hf i k)
  have len : (controlTerms j d l.atLane).length = 33 := by
    simp [controlTerms]
  have e :
      ((controlTerms j d l.atLane).map
        fun t => bound s t.2.2 (objective p t.1 t.2.1)).sum = ∑ i, ∑ k, c i k := by
    simp only [controlTerms, List.map_flatten, List.sum_flatten, List.map_ofFn, List.sum_ofFn,
      Function.comp_apply, c]
  refine ⟨initial p z dp + ∑ i, ∑ k, c i k, ?_⟩
  simp [calcControl, len, hv, e, hb, guard]

#print axioms packed_line
end Stitch.Packed
