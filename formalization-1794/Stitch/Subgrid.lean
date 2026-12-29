import Stitch.Partition

/-!
# Exact subdivision of the eleven density segments

All breakpoints, including the change in the mixing rule, are on the
window grid. The fine weights are differences of one global cumulative
mass. A segment contributes zero before its left endpoint and its full
mass after its right endpoint, so density jumps cause no ambiguity.
-/

namespace Stitch.Partition
noncomputable section
open Finset

private def boundary (n : ℕ) : ℕ := knot n * (Endgame.windows/3060)

private theorem geometry : ∀ s : Seg,
    0 < count s ∧ knot s.val ≤ knot (s.val+1) ∧
    start s + count s = boundary (s.val+1) ∧
    start s + count s ≤ Endgame.windows ∧
    (if fast s then (start s + count s)*12 ≤ 7*Endgame.windows
     else 7*Endgame.windows ≤ start s*12) := by decide

private theorem ordered : ∀ s t : Seg, s.val < t.val → start s + count s ≤ start t := by
  decide

theorem count_pos (s : Seg) : 0 < count s := (geometry s).1

theorem inside (s : Seg) {i : ℕ} (hi : i < count s) : start s+i < Endgame.windows :=
  lt_of_lt_of_le (Nat.add_lt_add_left hi _) (geometry s).2.2.2.1

theorem sum_partition (f : ℕ → ℝ) : (∑ i ∈ Finset.range Endgame.windows, f i) =
    ∑ s : Seg, ∑ i ∈ Finset.range (count s), f (start s+i) := by
  let F := fun n => ∑ i ∈ range (boundary n), f i
  have diff (s : Seg) :
      F (s.val + 1) - F s.val = ∑ i ∈ range (count s), f (start s+i) := by
    change (∑ i ∈ range (boundary (s.val + 1)), f i) - (∑ i ∈ range (start s), f i) = _
    rw [← (geometry s).2.2.1, sum_range_add, add_sub_cancel_left]
  simp_rw [← diff]
  rw [Fin.sum_univ_eq_sum_range (fun n => F (n+1) - F n), sum_range_sub]
  have h0 : F 0 = 0 := by
    dsimp only [F]
    rw [show boundary 0 = 0 by decide, range_zero, sum_empty]
  rw [h0, sub_zero]
  change _ = ∑ i ∈ range (boundary 11), f i
  rw [show boundary 11 = Endgame.windows by decide]

theorem localT_zero (s : Seg) : localT s 0 = 0 := by simp [localT]

theorem localT_end (s : Seg) : localT s (count s) = 1 := by
  exact div_self (Nat.cast_pos.mpr (count_pos s)).ne'

theorem localT_mono (s : Seg) : Monotone (localT s) := by
  intro i j hij
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (Nat.cast_nonneg _)

theorem local_time (s : Seg) (i : ℕ) :
    Matching.time Endgame.windows (start s+i) = x s + h s*localT s i := by
  have hl : (start s : ℝ) / Endgame.windows = x s := by
    unfold start x
    rw [Nat.cast_mul]
    norm_num [Endgame.windows]
    ring
  have hw : (count s : ℝ) / Endgame.windows = h s := by
    unfold count h
    rw [Nat.cast_mul, Nat.cast_sub (geometry s).2.1]
    norm_num [Endgame.windows]
    ring
  rw [Matching.time, Nat.cast_add, add_div, hl, ← hw, localT]
  have hc : (count s : ℝ) ≠ 0 := (Nat.cast_pos.mpr (count_pos s)).ne'
  rw [div_mul_div_comm, mul_comm (count s : ℝ), mul_div_mul_right _ _ hc]

theorem cutoff (s : Seg) {i : ℕ} (hi : i ≤ count s) :
    min (x s + h s*localT s i) (7/12) = if fast s then x s + h s*localT s i else 7/12 := by
  rw [← local_time, Matching.time]
  have bound := (geometry s).2.2.2.2
  have hw : (0 : ℝ) < Endgame.windows := Nat.cast_pos.mpr Endgame.constants.2.1
  split
  next hs =>
    rw [if_pos hs] at bound
    apply min_eq_left
    rw [div_le_div_iff₀ hw (by norm_num)]
    exact_mod_cast (Nat.mul_le_mul_right 12 (Nat.add_le_add_left hi (start s))).trans bound
  next hs =>
    rw [if_neg hs] at bound
    apply min_eq_right
    rw [div_le_div_iff₀ (by norm_num) hw]
    exact_mod_cast bound.trans (Nat.mul_le_mul_right 12 (Nat.le_add_right _ i))

/-- Local coordinate clipped to the closed segment. -/
private def coord (s : Seg) (n : ℕ) : ℝ := localT s (min (n - start s) (count s))

private theorem coord_mono (s : Seg) : Monotone (coord s) := by
  intro i j hij
  exact localT_mono s (min_le_min (Nat.sub_le_sub_right hij _) le_rfl)

private theorem coord_le (s : Seg) (n : ℕ) : coord s n ≤ 1 :=
  (localT_mono s (min_le_right _ _)).trans_eq (localT_end s)

private theorem coord_left (s : Seg) {n : ℕ} (hn : n ≤ start s) : coord s n = 0 := by
  rw [coord, Nat.sub_eq_zero_of_le hn, min_eq_left (Nat.zero_le _), localT_zero]

private theorem coord_right (s : Seg) {n : ℕ} (hn : start s + count s ≤ n) :
    coord s n = 1 := by
  rw [coord, min_eq_right (show count s ≤ n - start s by omega), localT_end]

private theorem coord_inside (s : Seg) {i : ℕ} (hi : i ≤ count s) :
    coord s (start s+i) = localT s i := by
  rw [coord, Nat.add_sub_cancel_left, min_eq_left hi]

private def portion (d : Mass) (s : Seg) (n : ℕ) : ℝ :=
  2*d.l s*coord s n + (d.u s - d.l s)*(coord s n)^2

private theorem portion_mono (d : Mass) (hd : d.nn) (s : Seg) :
    Monotone (portion d s) := by
  intro i j hij
  have hc := coord_mono s hij
  have hi : 0 ≤ coord s i := (coord_left s (Nat.zero_le _)).symm.le.trans
    (coord_mono s (Nat.zero_le i))
  have hm : 0 ≤ d.l s * (2 - coord s j - coord s i) + d.u s * (coord s j + coord s i) :=
    add_nonneg (mul_nonneg (hd s).1 (by linarith only [coord_le s i, coord_le s j]))
      (mul_nonneg (hd s).2 (add_nonneg (hi.trans hc) hi))
  rw [← sub_nonneg]
  have eq : portion d s j - portion d s i = (coord s j - coord s i) *
      (d.l s * (2 - coord s j - coord s i) + d.u s * (coord s j + coord s i)) := by
    unfold portion
    ring
  rw [eq]
  exact mul_nonneg (sub_nonneg.mpr hc) hm

private def cumulative (d : Mass) (n : ℕ) : ℝ := ∑ s : Seg, portion d s n

private theorem first (d : Mass) : cumulative d 0 = 0 := by
  apply sum_eq_zero
  intro s _
  rw [portion, coord_left s (Nat.zero_le _)]
  ring

private theorem last (d : Mass) : cumulative d Endgame.windows = d.total := by
  apply sum_congr rfl
  intro s _
  rw [portion, coord_right s (geometry s).2.2.2.1]
  ring

private theorem cumulative_at (d : Mass) (s : Seg) {i : ℕ} (hi : i ≤ count s) :
    cumulative d (start s+i) = d.cum s i := by
  have other (t : Seg) (_ : t ∈ (univ : Finset Seg)) (ht : t ≠ s) :
      portion d t (start s+i) - (if t.val < s.val then d.l t + d.u t else 0) = 0 := by
    rcases lt_or_gt_of_ne (mt Fin.ext ht : t.val ≠ s.val) with hlt | hgt
    · rw [portion, coord_right t ((ordered t s hlt).trans (Nat.le_add_right _ i)), if_pos hlt]
      ring
    · rw [portion, coord_left t ((Nat.add_le_add_left hi (start s)).trans (ordered s t hgt)),
          if_neg (not_lt.mpr hgt.le)]
      ring
  have diff : cumulative d (start s+i) - d.prior s = portion d s (start s+i) := by
    rw [cumulative, Mass.prior, ← sum_sub_distrib, sum_eq_single_of_mem s (mem_univ _) other]
    simp
  rw [eq_add_of_sub_eq diff, portion, coord_inside s hi, Mass.cum]
  ring

/-- Cumulative differences give the exact weights on the fine grid, with
the correct prefix at *both* endpoints of every fine cell. -/
theorem mass_exists (d : Mass) (hd : d.nn) :
    ∃ ω : ℕ → ℝ, (∀ i ∈ Finset.range Endgame.windows, 0 ≤ ω i) ∧
      Endgame.mass Endgame.windows ω = d.total ∧
      ∀ s : Seg, ∀ i ≤ count s, Matching.G ω (start s+i) = d.cum s i := by
  let ω := fun i => cumulative d (i+1) - cumulative d i
  have pref (n : ℕ) : Matching.G ω n = cumulative d n := by
    rw [Matching.G, sum_range_sub (cumulative d), first, sub_zero]
  refine ⟨ω, ?_, (pref _).trans (last d), ?_⟩
  · intro i _
    exact sub_nonneg.mpr (sum_le_sum fun s _ => portion_mono d hd s (Nat.le_succ i))
  · intro s i hi
    exact (pref _).trans (cumulative_at d s hi)

#print axioms sum_partition
#print axioms cutoff
#print axioms mass_exists

end
end Stitch.Partition

