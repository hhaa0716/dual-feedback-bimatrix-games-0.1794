import Stitch.IntBridge
import Stitch.Envelope

/-!
# Reading a leaf's integer masses as real Bernstein controls

The four consecutive blocks of 11 entries give the left and right
half-masses at j and then at d. The checker scales masses by D, times
by 3060 and the five coordinates of each kernel by their product K0.
-/

namespace Stitch.IntCert
open Partition
noncomputable section

def decodeMass (g : Array Int) (isJ : Bool) : Mass :=
  let off := if isJ then 0 else 22
  ⟨fun s => ((g[off+s.val]?.getD 0 : ℤ) : ℝ) / D,
   fun s => ((g[off+11+s.val]?.getD 0 : ℤ) : ℝ) / D⟩

private theorem prefix_sum (f : ℕ → ℤ) (s : Seg) :
    ((List.range s.val).map f).sum =
      ∑ i : Seg, if i.val < s.val then f i.val else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun n => if n < s.val then f n else 0) 11,
    ← Finset.sum_filter]
  have e : ((Finset.range 11).filter (fun n => n < s.val)) = Finset.range s.val := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [e]
  generalize s.val = n
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, ih, Finset.sum_range_succ]

theorem prior_real (g : Array Int) (isJ : Bool) (s : Seg) :
    let off := if isJ then 0 else 22
    ((((List.range s.val).map fun n =>
      g[off+n]?.getD 0 + g[off+11+n]?.getD 0).sum : ℤ) : ℝ) / D =
      (decodeMass g isJ).prior s := by
  dsimp only
  rw [prefix_sum, Int.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  simp only [decodeMass, Int.cast_ite, Int.cast_add, Int.cast_zero]
  split <;> simp only [add_div, zero_div]

private theorem mkCost_real (t w S J : ℤ) :
    Cost.toReal ⟨3060*w, S, if t < 1785 then S else 1785*w, J,
      if t < 1785 then J else 0⟩ =
    Static.mkKernel (decide (t < 1785)) (J / (K0:ℝ)) (w / (D:ℝ)) (S / (K0:ℝ)) := by
  by_cases ht : t < 1785 <;> ext <;>
    norm_num [Cost.toReal, Static.mkKernel, ht, K0, D] <;> ring

/-- Integer time controls before substituting the segment endpoints.
The change of branch at 1785/3060 = 7/12 is exact. -/
theorem cost_real (t b p l u : ℤ) (isJ : Bool) (k : Fin 3) :
    (cost t b p l u isJ k.val).toReal =
    Static.controls (decide (t < 1785)) (b / (3060:ℝ) * if isJ then 1 else 0)
      (t / (3060:ℝ)) (b / (3060:ℝ)) (p / (D:ℝ)) (l / (D:ℝ)) (u / (D:ℝ)) k := by
  have h0 : k.val = 0 ↔ k = 0 := ⟨fun e => Fin.ext e, by rintro rfl; rfl⟩
  have h1 : k.val = 1 ↔ k = 1 := ⟨fun e => Fin.ext e, by rintro rfl; rfl⟩
  simp only [cost, mkCost_real, Static.controls, h0, h1]
  congr 1
  · cases isJ <;> norm_num [K0, D]
    ring
  · split_ifs <;> norm_num [D] <;> ring
  · split_ifs <;> norm_num [K0, D] <;> ring

private theorem times_eq : ∀ i : Seg,
    times[i.val]?.getD 0 = (knot i.val : ℤ) ∧
    times[i.val+1]?.getD 0 = (knot (i.val+1) : ℤ) ∧
    decide (times[i.val]?.getD 0 < 1785) = fast i := by decide

theorem segmentCost_real (g : Array Int) (isJ : Bool) :
    realKernels (segmentCost g isJ) =
      Envelope.kernels (decodeMass g isJ) (if isJ then 1 else 0) := by
  funext i k
  obtain ⟨ht, ht', hf⟩ := times_eq i
  dsimp only [realKernels, segmentCost, Envelope.kernels]
  rw [cost_real, hf, ht', ht, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
    prior_real g isJ i]
  rfl

/-- All eight signed coefficients for every one of the 33 time controls. -/
theorem control_real (g : Array Int) (p : Param) (i : Seg) (k : Fin 3) :
    (objective p (segmentCost g true i k) (segmentCost g false i k)).toReal =
      Envelope.control (decodeMass g true) (decodeMass g false) p.toReal i k := by
  rw [objective_real]
  change Static.coeff p.toReal (realKernels (segmentCost g true) i k)
    (realKernels (segmentCost g false) i k) = _
  rw [segmentCost_real, segmentCost_real]
  rfl

#print axioms segmentCost_real
#print axioms control_real

/-! ## The two real totals and the anchor mass -/

private theorem block_sum (g : Array Int) (n : ℕ) (h : n+11 ≤ g.size) :
    (∑ i : Seg, g[n+i.val]?.getD 0) + (g.toList.drop (n+11)).sum =
      (g.toList.drop n).sum := by
  have e : List.ofFn (fun i : Seg => g[n+i.val]?.getD 0) = (g.toList.drop n).take 11 := by
    apply List.ext_getElem
    · simp only [List.length_ofFn, List.length_take, List.length_drop, Array.length_toList]
      omega
    intro i hi _
    rw [List.length_ofFn] at hi
    have hi' : n+i < g.size := by omega
    simp only [List.getElem_ofFn, Array.getElem?_eq_getElem hi', Option.getD_some,
      List.getElem_take, List.getElem_drop, Array.getElem_toList]
  rw [← List.sum_ofFn, e, ← List.drop_drop, List.sum_take_add_sum_drop]

private theorem total_tail (g : Array Int) (isJ : Bool) (h : g.size = 44) :
    let n := if isJ then 0 else 22
    (decodeMass g isJ).total + (((g.toList.drop (n+22)).sum : ℤ) : ℝ) / D =
      (((g.toList.drop n).sum : ℤ) : ℝ) / D := by
  let n := if isJ then 0 else 22
  have hn : n = 0 ∨ n = 22 := by unfold n; split <;> simp
  have h₁ := block_sum g n (by omega)
  have h₂ := block_sum g (n+11) (by omega)
  rw [← h₂, ← add_assoc] at h₁
  dsimp only [Mass.total, decodeMass]
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div,
    ← add_div, ← add_div, ← Int.cast_sum, ← Int.cast_sum, ← Int.cast_add, ← Int.cast_add]
  exact congrArg (fun a : ℤ => (a : ℝ) / D) h₁

theorem dMass_real {g : Array Int} (hg : validMass g = true) :
    (dMass g : ℝ) / D = (decodeMass g false).total := by
  simp only [validMass, Bool.and_eq_true, beq_iff_eq] at hg
  have h := total_tail g false hg.1.1
  have e : g.toList.drop 44 = [] := List.drop_eq_nil_of_le (by simp [hg.1.1])
  simpa only [dMass, Bool.false_eq_true, ↓reduceIte, show 22+22 = 44 from rfl,
    e, List.sum_nil, Int.cast_zero, zero_div, add_zero] using h.symm

theorem normalized_real {g : Array Int} (hg : validMass g = true) :
    Envelope.normalized (decodeMass g true) (decodeMass g false) := by
  have hd := dMass_real hg
  simp only [validMass, Bool.and_eq_true, beq_iff_eq, Array.all_eq_true, decide_eq_true_eq] at hg
  have nn (i : ℕ) (hi : i < 44) : 0 ≤ ((g[i]?.getD 0 : ℤ) : ℝ) / D := by
    have h : i < g.size := by omega
    rw [Array.getElem?_eq_getElem h, Option.getD_some]
    exact div_nonneg (by exact_mod_cast hg.1.2 i h) (by norm_num [D])
  refine ⟨?_, ?_, ?_⟩
  · intro i
    exact ⟨nn (0+i.val) (by omega), nn (0+11+i.val) (by omega)⟩
  · intro i
    exact ⟨nn (22+i.val) (by omega), nn (22+11+i.val) (by omega)⟩
  · rw [← hd, dMass]
    have h := total_tail g true hg.1.1
    simpa only [↓reduceIte, Nat.zero_add, List.drop_zero, hg.2,
      div_self (by norm_num [D] : (D:ℝ) ≠ 0)] using h

#print axioms dMass_real
#print axioms normalized_real

end
end Stitch.IntCert

