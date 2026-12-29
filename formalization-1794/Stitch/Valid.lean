import Stitch.Envelope

/-!
# Kernel bounds for the normalized coarse densities

The mean of the three S controls is the endpoint difference of tG.
Consequently the sum over both slots is exactly the joint mass. The
other bounds use the position of the mixing cutoff relative to each
segment, including equality at the common endpoint.
-/

namespace Stitch.Envelope
noncomputable section
open Partition Static Finset

private def atKnot (n : ℕ) : ℝ := (knot n : ℝ) / 3060

private theorem atKnot_zero : atKnot 0 = 0 := by
  rw [atKnot, show knot 0 = 0 by decide]
  norm_num

private theorem atKnot_last : atKnot 11 = 1 := by
  rw [atKnot, show knot 11 = 3060 by decide]
  norm_num

private theorem telescope (f : ℕ → ℝ) :
    (∑ i : Seg, (f (i.val + 1) - f i.val)) = f 11 - f 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun n => f (n+1) - f n), sum_range_sub]

theorem h_lower (s : Seg) : 115 ≤ 3060 * h s := by
  have lengths : ∀ i : Seg, 115 + knot i.val ≤ knot (i.val+1) := by decide
  have le : (115 : ℝ) + knot s.val ≤ knot (s.val+1) := by exact_mod_cast lengths s
  unfold h
  linarith only [le]

theorem h_total : ∑ s, h s = 1 := by
  have he (s : Seg) : h s = atKnot (s.val + 1) - atKnot s.val := sub_div _ _ _
  simp_rw [he]
  rw [telescope, atKnot_last, atKnot_zero, sub_zero]

private theorem slow (s : Seg) (hs : fast s = false) : 7/12 ≤ x s := by
  have knots : ∀ i : Seg, fast i = false → 1785 ≤ knot i.val := by decide
  have le : (1785 : ℝ) ≤ knot s.val := by exact_mod_cast knots s hs
  unfold x
  linarith only [le]

private structure Good (k : Kernel) : Prop extends ValidKernel k where
  us : k.U ≤ k.S
  fj : k.F ≤ k.J

private theorem mk_good (f : Bool) {J W x w p D : ℝ}
    (hj : 0 ≤ J) (hw : 0 ≤ W) (hx : 0 ≤ x) (hh : 0 ≤ w)
    (hp : 0 ≤ p) (hd : 0 ≤ D) (hcut : f = false → 7/12 ≤ x) :
    Good (mkKernel f J W (x*W + w*(p+D))) := by
  have ha := mul_nonneg hh (add_nonneg hp hd)
  have hs := add_nonneg (mul_nonneg hx hw) ha
  cases f
  · have hu := mul_le_mul_of_nonneg_right (hcut rfl) hw
    exact ⟨⟨mul_nonneg (by norm_num : (0:ℝ) ≤ 7/12) hw, hs, hj, le_rfl⟩,
      hu.trans (le_add_of_nonneg_right ha), hj⟩
  · exact ⟨⟨hs, hs, hj, hj⟩, le_rfl, le_rfl⟩

private theorem good {d : Mass} (hd : d.nn) {ι : ℝ} (hι : 0 ≤ ι) (s : Seg) (k : Fin 3) :
    Good (kernels d ι s k) := by
  have hh : 0 ≤ h s := by linarith only [h_lower s]
  obtain ⟨hl, hu⟩ := hd s
  apply mk_good
  · exact mul_nonneg hh hι
  · split_ifs <;> positivity
  · unfold x
    positivity
  · exact hh
  · apply sum_nonneg
    intro i _
    split
    · exact add_nonneg (hd i).1 (hd i).2
    · exact le_rfl
  · split_ifs <;> positivity
  · exact slow s

private def prefixMass (d : Mass) (n : ℕ) : ℝ :=
  ∑ j : Seg, if j.val < n then d.l j + d.u j else 0

private theorem prefix_step (d : Mass) (s : Seg) :
    prefixMass d (s.val+1) = prefixMass d s.val + (d.l s + d.u s) := by
  rw [← sub_eq_iff_eq_add', prefixMass, prefixMass, ← sum_sub_distrib]
  rw [sum_eq_single_of_mem s (mem_univ _)]
  · simp
  · intro i _ hi
    have ne : i.val ≠ s.val := mt Fin.ext hi
    have he : i.val < s.val+1 ↔ i.val < s.val := by omega
    simp only [he, sub_self]

private theorem prefix_last (d : Mass) : prefixMass d 11 = d.total := by
  exact sum_congr rfl fun i _ => if_pos i.isLt

private def tG (d : Mass) (n : ℕ) := atKnot n * prefixMass d n

private theorem sum_tG (d : Mass) :
    (∑ s : Seg, (tG d (s.val+1) - tG d s.val)) = d.total := by
  rw [telescope, tG, tG, atKnot_last, atKnot_zero, one_mul, zero_mul, sub_zero, prefix_last]

private theorem mean_S (d : Mass) (ι : ℝ) (s : Seg) :
    ((kernels d ι s 0).S + (kernels d ι s 1).S + (kernels d ι s 2).S)/3 =
      tG d (s.val+1) - tG d s.val := by
  rw [tG, tG, prefix_step]
  have prior : prefixMass d s.val = d.prior s := rfl
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp [kernels, controls, mkKernel, h20, h21, prior, atKnot, x, h]
  ring

private theorem total_S (j d : Mass) :
    (∑ s, pairMean (kernels j 1 s) (kernels d 0 s) Kernel.S) = j.total + d.total := by
  have he (s : Seg) :
      pairMean (kernels j 1 s) (kernels d 0 s) Kernel.S =
        (tG j (s.val+1) - tG j s.val) + (tG d (s.val+1) - tG d s.val) := by
    rw [← mean_S j 1, ← mean_S d 0, pairMean]
    ring
  simp_rw [he]
  rw [sum_add_distrib, sum_tG, sum_tG]

private theorem total_J (j d : Mass) :
    (∑ s, pairMean (kernels j 1 s) (kernels d 0 s) Kernel.J) = 1 := by
  refine Eq.trans (sum_congr rfl ?_) h_total
  intro s _
  simp only [pairMean, kernels, controls, mkKernel]
  ring

private theorem compare_means {j d : Mass} (hj : j.nn) (hd : d.nn)
    {f g : Kernel → ℝ} (hle : ∀ k : Kernel, Good k → f k ≤ g k) :
    (∑ s, pairMean (kernels j 1 s) (kernels d 0 s) f) ≤
    ∑ s, pairMean (kernels j 1 s) (kernels d 0 s) g := by
  apply sum_le_sum
  intro s _
  have step (k : Fin 3) : f (kernels j 1 s k) + f (kernels d 0 s k) ≤
      g (kernels j 1 s k) + g (kernels d 0 s k) :=
    add_le_add (hle _ (good hj zero_le_one s k)) (hle _ (good hd le_rfl s k))
  exact div_le_div_of_nonneg_right (add_le_add (add_le_add (step 0) (step 1)) (step 2))
    (by norm_num : (0:ℝ) ≤ 3)

/-- The pointwise sign and total sensitivity assumptions used in the
rounding argument hold for every normalized pair of densities. -/
theorem valid_kernels {j d : Mass} (hn : normalized j d) :
    (∀ i k, ValidKernel (kernels j 1 i k)) ∧
    (∀ i k, ValidKernel (kernels d 0 i k)) ∧
    (∑ i, pairMean (kernels j 1 i) (kernels d 0 i) Kernel.S ≤ 1) ∧
    (∑ i, pairMean (kernels j 1 i) (kernels d 0 i) Kernel.U ≤
      ∑ i, pairMean (kernels j 1 i) (kernels d 0 i) Kernel.S) ∧
    (∑ i, pairMean (kernels j 1 i) (kernels d 0 i) Kernel.J ≤ 1) ∧
    (∑ i, pairMean (kernels j 1 i) (kernels d 0 i) Kernel.F ≤ 1) := by
  obtain ⟨hj, hd, hm⟩ := hn
  refine ⟨fun i k => (good hj zero_le_one i k).toValidKernel,
    fun i k => (good hd le_rfl i k).toValidKernel, ((total_S j d).trans hm).le,
    compare_means hj hd (fun _ hk => hk.us), (total_J j d).le, ?_⟩
  exact (compare_means hj hd (f := Kernel.F) (g := Kernel.J) (fun _ hk => hk.fj)).trans_eq
    (total_J j d)

#print axioms h_lower
#print axioms h_total
#print axioms valid_kernels

end
end Stitch.Envelope

