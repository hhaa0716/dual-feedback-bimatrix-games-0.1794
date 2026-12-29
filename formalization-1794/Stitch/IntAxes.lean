import Mathlib.Tactic.FieldSimp
import Numeric.Check
import Stitch.IntBridge
import Stitch.Axes
import Stitch.Cover

/-!
# Parameter tests and interpolation in the integer checker

The raw clipping argument uses only exact arithmetic on the P-grid.
Each division in the table lookup and in mulP incurs at most one ulp.
-/
namespace Stitch.IntCert
noncomputable section
open Stitch.Cover (Box)

def ofP (n : ℤ) : ℝ := (n : ℝ) / P

def clipOf : Axes.Branch → Clip
  | .linear => .affine
  | .low => .low
  | .high => .high

private theorem ofP_le {a b : ℤ} : ofP a ≤ ofP b ↔ a ≤ b := by
  rw [ofP, ofP, div_le_div_iff_of_pos_right (show (0 : ℝ) < P by norm_num [P]), Int.cast_le]

theorem raw_real (a b : ℤ) : ofP (raw a b) = Axes.raw (endpoint a) (endpoint b) := by
  have h : (min b (18*Q/10) : ℤ) / (Q:ℝ) = min (endpoint b) (18/10) := by
    rw [Int.cast_min, ← min_div_div_right (show (0:ℝ) ≤ Q by norm_num [Q])]
    norm_num [Q, endpoint]
  unfold ofP raw Axes.raw
  rw [← h]
  norm_num [P, Q, endpoint]
  ring

theorem endpoint_nat (n : ℕ) : endpoint n = Cover.value n := by
  norm_num [endpoint, Cover.value, Q]

theorem active_iff (u : Box) (d : Axes.Branch) :
    active u (clipOf d) = true ↔ Axes.Active d u.a₀ u.a₁ u.b₀ u.b₁ := by
  have e₁ : ofP (160*(P/1000)) = 16/100 := by norm_num [ofP, P]
  have e₂ : ofP (405*(P/1000)) = 405/1000 := by norm_num [ofP, P]
  cases d <;>
    simp only [active, clipOf, Bool.and_eq_true, decide_eq_true_eq, ← ofP_le, raw_real,
      endpoint_nat, e₁, e₂, Axes.Active, Cover.Box.a₀, Cover.Box.a₁, Cover.Box.b₀, Cover.Box.b₁]

/-- Every one of the twelve controls of a required branch is enumerated. -/
theorem branch_control_mem {u : Box} {d : Axes.Branch}
    (h : Axes.Active d u.a₀ u.a₁ u.b₀ u.b₁) (i : Fin 4) (j : Fin 3) :
    ⟨clipOf d, i, j⟩ ∈ controls u := by
  have hi : (i:ℕ) ∈ [0,3,1,2] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  have hj : (j:ℕ) ∈ [0,2,1] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  refine List.mem_flatMap.mpr ⟨clipOf d, List.mem_filter.mpr ⟨?_, (active_iff u d).mpr h⟩,
    List.mem_flatMap.mpr ⟨i, hi, List.mem_map.mpr ⟨j, hj, rfl⟩⟩⟩
  cases d <;> simp [clipOf]

theorem ediv_rounded (n : ℤ) {k : ℤ} (hk : 0 < k) :
    Static.Rounded (((n:ℝ) / k) / P) (ofP (n / k)) := by
  have hp : (0 : ℝ) < P := by norm_num [P]
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h₁ : ((n / k : ℤ):ℝ) ≤ (n:ℝ) / k :=
    (le_div_iff₀ hk').mpr (by exact_mod_cast Int.ediv_mul_le n hk.ne')
  have h₂ : (n:ℝ) / k ≤ ((n / k : ℤ):ℝ) + 1 :=
    (div_le_iff₀ hk').mpr (by exact_mod_cast (Int.lt_ediv_add_one_mul_self n hk).le)
  unfold Static.Rounded ofP
  rw [← sub_div]
  exact ⟨div_nonneg (sub_nonneg.mpr h₁) hp.le,
    (div_le_div_of_nonneg_right (show (n:ℝ) / k - ((n / k : ℤ):ℝ) ≤ 1 by
      linarith only [h₂]) hp.le).trans (by norm_num [Static.ulp, P])⟩

theorem mulP_rounded (a b : ℤ) :
    Static.Rounded (ofP a * ofP b) (ofP (mulP a b)) := by
  have h := ediv_rounded (a*b) (show 0 < P by norm_num [P])
  rw [Int.cast_mul, ← div_mul_eq_div_div, ← div_mul_div_comm] at h
  exact h

#print axioms active_iff
#print axioms branch_control_mem
#print axioms mulP_rounded

/-- The loop in `base` with arbitrary initial state and remaining knots. -/
private def scan (b x v : ℤ) (ks : List (ℤ × ℤ)) : ℤ := Id.run do
  let mut lo := x
  let mut y := v
  for (x', y') in ks do
    let hi := x'*(Q/1000)
    if b ≤ hi then return (P/1000)*((hi-b)*y + (b-lo)*y') / (hi-lo)
    lo := hi
    y := y'
  return 0

private theorem base_scan (b : ℤ) :
    base b = if b ≤ 220*(Q/1000) then 260*(P/1000)
      else scan b (220*(Q/1000)) 260 (knots.drop 1) := by
  by_cases h : b ≤ 220*(Q/1000) <;> simp only [base, h, if_true, if_false] <;> rfl

private theorem scan_cons (b x v x' y' : ℤ) (ks : List (ℤ × ℤ)) :
    scan b x v ((x',y') :: ks) =
      let hi := x'*(Q/1000)
      if b ≤ hi then (P/1000)*((hi-b)*v + (b-x)*y') / (hi-x)
      else scan b hi y' ks := by
  by_cases h : b ≤ x'*(Q/1000) <;>
    simp only [scan, List.forIn_cons, h, if_true, if_false, pure_bind]
  rfl

private lemma endpoint_le {a b : ℤ} : endpoint a ≤ endpoint b ↔ a ≤ b := by
  rw [endpoint, endpoint, div_le_div_iff_of_pos_right (show (0:ℝ) < Q by norm_num [Q]),
    Int.cast_le]

/-- Integer interpolation at b has denominator h-l and a common factor
P/1000. Before the division it agrees exactly with the slope formula. -/
private theorem piece (b l h v w : ℤ) (hl : l < h) :
    Static.Rounded
      ((w:ℝ)/1000 + ((v:ℝ)/1000 - (w:ℝ)/1000) / (endpoint h - endpoint l) *
        (endpoint h - endpoint b))
      (ofP ((P/1000)*((h-b)*v+(b-l)*w)/(h-l))) := by
  refine Eq.mpr ?_ (ediv_rounded ((P/1000)*((h-b)*v+(b-l)*w)) (sub_pos.mpr hl))
  congr 1
  have hn : (h:ℝ) - (l:ℝ) ≠ 0 := (sub_pos.mpr (by exact_mod_cast hl)).ne'
  unfold endpoint
  rw [← sub_div (h:ℝ) (l:ℝ), ← sub_div (h:ℝ) (b:ℝ)]
  norm_num [P, Q]
  field_simp
  ring

/-- The current integer knot corresponds to the head of the real table.
Only arguments strictly to its right can still reach this scanning state. -/
private structure Tail {x y : ℝ} (T : Freeze.Table x y) (l v : ℤ)
    (ks : List (ℤ × ℤ)) : Prop where
  abscissa : x = endpoint l
  ordinate : y = (v:ℝ)/1000
  rounded : ∀ b : ℤ, l < b → endpoint b ≤ 46/10 →
    Static.Rounded (T.val (endpoint b)) (ofP (scan b l v ks))

private theorem prepend {x y x' y' : ℝ}
    {seg : x < x' ∧ 0 ≤ (y-y')/(x'-x) ∧ (y-y')/(x'-x) ≤ 325/1000}
    {T : Freeze.Table x' y'} {l v n w : ℤ} {ks : List (ℤ × ℤ)}
    (hx : x = endpoint l) (hy : y = (v:ℝ)/1000)
    (tail : Tail T (n*(Q/1000)) w ks) :
    Tail (Freeze.Table.prepend x y seg T) l v ((n,w)::ks) := by
  refine ⟨hx, hy, ?_⟩
  intro b hl hb
  rw [scan_cons]
  by_cases h : b ≤ n*(Q/1000)
  · have he := (endpoint_le.mpr h).trans_eq tail.abscissa.symm
    simp only [if_pos h, Freeze.Table.prepend, max_eq_right he, min_eq_left he, T.knot]
    rw [hx, hy, tail.abscissa, tail.ordinate]
    exact piece b l _ v w (hl.trans_le h)
  · have he := tail.abscissa.trans_le (endpoint_le.mpr (le_of_not_ge h))
    simp only [if_neg h, Freeze.Table.prepend, max_eq_left he, min_eq_right he, sub_self,
      mul_zero, add_zero]
    exact tail.rounded b (lt_of_not_ge h) hb

set_option maxHeartbeats 900000 in
private theorem table : Tail Freeze.thetaTable (220*(Q/1000)) 260 (knots.drop 1) := by
  unfold Freeze.thetaTable
  simp only [knots, List.drop_succ_cons, List.drop_zero]
  repeat' refine prepend (by norm_num [endpoint, Q]) (by norm_num) ?_
  refine ⟨by norm_num [endpoint, Q], by norm_num, ?_⟩
  intro b hl hb
  have hi : endpoint b ≤ endpoint (4600*(Q/1000)) := hb.trans (by norm_num [endpoint, Q])
  exact (not_le_of_gt hl (endpoint_le.mp hi)).elim

/-- The early return covers the initial plateau. The bound at 4.6
ensures that the default return after scanning all knots is unreachable. -/
theorem base_rounded {b : ℤ} (hb : endpoint b ≤ 46/10) :
    Static.Rounded (Freeze.baseTheta (endpoint b)) (ofP (base b)) := by
  rw [base_scan, Freeze.baseTheta]
  split
  · rename_i h
    have he := (endpoint_le.mpr h).trans_eq table.abscissa.symm
    rw [max_eq_right he, Freeze.thetaTable.knot]
    norm_num [Static.Rounded, Static.ulp, ofP, P]
  · rename_i h
    have he := table.abscissa.trans_le (endpoint_le.mpr (le_of_not_ge h))
    rw [max_eq_left he]
    exact table.rounded b (lt_of_not_ge h) hb

#print axioms base_rounded

end
end Stitch.IntCert
