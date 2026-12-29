import Stitch.Envelope
import Stitch.Subgrid
import Stitch.Primitive

/-! The change from 11 × 3 control positions to the full window grid is
proved symbolically, including the jump exactly at 7/12. -/
namespace Stitch.Fine
noncomputable section
open Static Partition Endgame Envelope Matching

theorem prefix_mask (a b : ℝ) (i : ℕ) :
    Matching.H windows (mixAt windows a b) i =
      Freeze.theta a b * min (time windows i) (7/12) := by
  have hk : (0:ℝ) < windows := Nat.cast_pos.mpr constants.2.1
  induction i with
  | zero =>
    simp [H, time, min_eq_left (by norm_num : (0:ℝ) ≤ 7/12)]
  | succ i ih =>
    have he : H windows (mixAt windows a b) (i+1) =
        H windows (mixAt windows a b) i + mixAt windows a b i / windows := by
      rw [H, H, Finset.sum_range_succ, add_div]
    have d : time windows i.succ = (i:ℝ)/windows + 1/windows := by
      rw [time, Nat.cast_succ, add_div]
    have mono : time windows i ≤ time windows i.succ :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ i)) hk.le
    rw [he, ih, mixAt, Freeze.masked, ← Nat.cast_succ]
    change _ + (if time windows i.succ ≤ 7/12 then Freeze.theta a b else 0) / windows = Freeze.theta a b * min (time windows i.succ) (7/12)
    by_cases h : time windows i.succ ≤ 7/12
    · rw [if_pos h, min_eq_left h, min_eq_left (mono.trans h), d, time]
      ring
    · have hi : 7/12 ≤ time windows i := by
        have hc : (7:ℝ)/12 = ((5355000000000000:ℕ):ℝ)/windows := by norm_num [windows]
        rw [hc, time, div_le_div_iff_of_pos_right hk, Nat.cast_le] at h ⊢
        omega
      rw [if_neg h, min_eq_right hi, min_eq_right (hi.trans mono), zero_div, add_zero]


def compatible (d : Partition.Mass) (ω : ℕ → ℝ) :=
  ∀ s : Seg, ∀ i ≤ count s, G ω (start s+i) = d.cum s i

def wt (s : Seg) (i : ℕ) (k : Fin 3) :=
  Primitive.weight k (localT s i) (localT s (i+1))

theorem wt_nn (s : Seg) {i : ℕ} (hi : i < count s) (k : Fin 3) :
    0 ≤ wt s i k := by
  refine Primitive.nonneg k ?_ (localT_mono s (Nat.le_succ i)) ?_
  · rw [← localT_zero s]
    exact localT_mono s (Nat.zero_le _)
  · rw [← localT_end s]
    exact localT_mono s hi

theorem wt_total (s : Seg) (k : Fin 3) :
    (∑ i ∈ Finset.range (count s), wt s i k) = 1/3 := by
  simp only [wt, Primitive.weight]
  rw [Finset.sum_range_sub (fun t => Primitive.ant k (localT s t)), localT_zero, localT_end]
  exact Primitive.unit k

theorem one_cell (a b ι : ℝ) {d : Partition.Mass} {ω : ℕ → ℝ} (hd : compatible d ω)
    (X Y X' Y' : ℕ → ℝ) (s : Seg) {i : ℕ} (hi : i < count s) :
    cell windows a (mixMass a b) ι ω (mixAt windows a b) X Y (X'-X) (Y'-Y) (start s+i) =
    ∑ k : Fin 3, wt s i k * objective (exactParam a b) (kernels d ι s k)
      (X (start s+i)) (Y (start s+i)) (X' (start s+i)) (Y' (start s+i)) := by
  rw [cell, Nat.add_assoc, prefix_mask, prefix_mask, hd s i hi.le, hd s (i+1) hi,
    local_time, local_time]
  exact Primitive.difference (fast s) (x s) (h s) (d.prior s) (d.l s) (d.u s)
    (localT s i) (localT s (i+1)) a (mixMass a b) (Freeze.theta a b)
    ι _ _ _ _ (cutoff s hi.le) (cutoff s hi)


/-- Distinct cells need not have the same payoff. Maximize separately
for each of the 33 time controls over its own finite set of cells. -/
theorem majorant {a b z : ℝ} {j d : Partition.Mass} {p : ℕ → V8}
    (hp : ∀ i ∈ Finset.range windows, InCube (p i) ∧
      Feasible (pointRows b z) ρ (p i)) :
    ∃ y : Seg → Fin 3 → V8,
      (∀ s k, InCube (y s k) ∧ Feasible (pointRows b z) ρ (y s k)) ∧
      ∀ s k, (∑ i ∈ Finset.range (count s),
          wt s i k * dot (control j d (exactParam a b) s k) (p (start s+i))) ≤
        dot (control j d (exactParam a b) s k) (y s k) / 3 := by
  let obj := fun s k i => dot (control j d (exactParam a b) s k) (p (start s+i))
  have hx (s : Seg) (k : Fin 3) := Finset.exists_max_image
    (Finset.range (count s)) (obj s k) (Finset.nonempty_range_iff.mpr (count_pos s).ne')
  choose r hr hmax using hx
  refine ⟨fun s k => p (start s+r s k), fun s k =>
    hp _ (Finset.mem_range.mpr (inside s (Finset.mem_range.mp (hr s k)))), ?_⟩
  intro s k
  have hu := Finset.sum_le_sum (s := Finset.range (count s))
    (fun i hi => mul_le_mul_of_nonneg_left (hmax s k i hi) (wt_nn s (Finset.mem_range.mp hi) k))
  rw [← Finset.sum_mul, wt_total] at hu
  exact hu.trans_eq (by dsimp only [obj]; ring)


theorem two_slots (a b : ℝ) {j d : Partition.Mass} {u v : ℕ → ℝ}
    (hj : compatible j u) (hd : compatible d v) (p : ℕ → V8) :
    contribution windows a b 1 u (fun i => (p i).xj) (fun i => (p i).yj)
      (fun i => (p i).xj') (fun i => (p i).yj') +
    contribution windows a b 0 v (fun i => (p i).xd) (fun i => (p i).yd)
      (fun i => (p i).xd') (fun i => (p i).yd') =
    ∑ s, ∑ k, ∑ i ∈ Finset.range (count s),
      wt s i k * dot (control j d (exactParam a b) s k) (p (start s+i)) := by
  unfold contribution
  rw [← Finset.sum_add_distrib, sum_partition]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range (count s))]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [one_cell a b 1 hj _ _ _ _ s (Finset.mem_range.mp hi),
      one_cell a b 0 hd _ _ _ _ s (Finset.mem_range.mp hi)]
  simp only [Envelope.control, coeff_identity, mul_add, Finset.sum_add_distrib]


theorem static_of_points (hc : pointwise) : StaticHyp windows := by
  intro a b z ha hb hz
  obtain ⟨j,d,⟨h1,h2,h3⟩,ht⟩ := hc a b z ha hb hz
  obtain ⟨u,hu,ju,cu⟩ := mass_exists j h1
  obtain ⟨v,hv,dv,cv⟩ := mass_exists d h2
  refine ⟨u,v,hu,hv,by rw [ju,dv,h3],?_⟩
  intro p hp
  obtain ⟨y,hy,hm⟩ := majorant (a := a) (j := j) (d := d) hp
  rw [add_assoc, two_slots a b cu cv p, dv]
  have hh := Finset.sum_le_sum (s := Finset.univ)
    (fun s _ => Finset.sum_le_sum (s := Finset.univ) (fun k _ => hm s k))
  refine le_trans ?_ (ht y hy)
  have e1 : a-(exactParam a b).am = a*g a b := by simp only [exactParam,mixMass]; ring
  have e2 : 2-(exactParam a b).m = 1+g a b := by simp only [exactParam,mixMass]; ring
  unfold score
  rw [e1,e2]
  exact sub_le_sub (add_le_add le_rfl hh) le_rfl

#print axioms prefix_mask
#print axioms two_slots
#print axioms static_of_points
end
end Stitch.Fine

