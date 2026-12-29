import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite bimatrix games for §1 of dynamic.md.
The minimax alternative for real finite matrices is an explicit hypothesis.
The strategy space, repair operation, and dual normalization are finite sums.
-/
noncomputable section
namespace Stitch.Game

open Finset

def r : ℝ := 897 / 5000
def R : ℝ := 1 - r
def q : ℝ := r / R
def L : ℝ := R / r

theorem r_pos : 0 < r := by unfold r; norm_num
theorem r_le_R : r ≤ R := by unfold R r; norm_num
theorem R_pos : 0 < R := r_pos.trans_le r_le_R
theorem q_pos : 0 < q := div_pos r_pos R_pos
theorem L_eq : L = 1 / q ∧ L < 5 := by unfold L q R r; norm_num

variable {I J : Type} [Fintype I] [Fintype J]

structure Dist (I : Type) [Fintype I] where
  w : I → ℝ
  nn : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1

def avg (p : Dist I) (f : I → ℝ) : ℝ := ∑ i, p.w i * f i

theorem avg_const (p : Dist I) (c : ℝ) : avg p (fun _ => c) = c := by
  rw [avg, ← sum_mul, p.total, one_mul]

theorem avg_le {p : Dist I} {f g : I → ℝ} (h : ∀ i, f i ≤ g i) :
    avg p f ≤ avg p g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (p.nn i)

theorem avg_upper (p : Dist I) {f : I → ℝ} {c : ℝ} (h : ∀ i, f i ≤ c) :
    avg p f ≤ c :=
  (avg_le (p := p) (g := fun _ => c) h).trans_eq (avg_const p c)

theorem avg_lower (p : Dist I) {f : I → ℝ} {c : ℝ} (h : ∀ i, c ≤ f i) :
    c ≤ avg p f :=
  (avg_const p c).symm.trans_le (avg_le (f := fun _ => c) h)

theorem avg_strict (p : Dist I) {f : I → ℝ} {c : ℝ} (h : ∀ i, c < f i) :
    c < avg p f := by
  have hp : ∃ i, 0 < p.w i := by
    by_contra! hn
    have hz := sum_le_sum (s := univ) (f := p.w) (g := fun _ => (0:ℝ)) (fun i _ => hn i)
    norm_num [p.total] at hz
  obtain ⟨i, hi⟩ := hp
  refine (avg_const p c).symm.trans_lt (sum_lt_sum ?_ ?_)
  · exact fun j _ => mul_le_mul_of_nonneg_left (h j).le (p.nn j)
  · exact ⟨i, mem_univ _, mul_lt_mul_of_pos_left (h i) hi⟩

theorem avg_add (p : Dist I) (f g : I → ℝ) :
    avg p (fun i => f i + g i) = avg p f + avg p g := by
  simp only [avg, mul_add, sum_add_distrib]

theorem avg_sub (p : Dist I) (f g : I → ℝ) :
    avg p (fun i => f i - g i) = avg p f - avg p g := by
  simp only [avg, mul_sub, sum_sub_distrib]

theorem avg_scale (p : Dist I) (c : ℝ) (f : I → ℝ) :
    avg p (fun i => c * f i) = c * avg p f := by
  rw [avg, avg, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

def point (i : I) : Dist I := by
  classical
  exact ⟨fun j => if j = i then 1 else 0, fun j => by split <;> simp, by simp⟩

@[simp] theorem avg_point (i : I) (f : I → ℝ) : avg (point i) f = f i := by
  classical
  simp [avg, point]

def mix (p s : Dist I) (t : ℝ) (ht : 0 ≤ t) (h1 : t ≤ 1) : Dist I where
  w i := t * p.w i + (1-t) * s.w i
  nn i := add_nonneg (mul_nonneg ht (p.nn i)) (mul_nonneg (sub_nonneg.mpr h1) (s.nn i))
  total := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, p.total, s.total]; ring

theorem avg_mix (p s : Dist I) (t : ℝ) (ht h1) (f : I → ℝ) :
    avg (mix p s t ht h1) f = t * avg p f + (1-t) * avg s f := by
  simp only [avg, mix, add_mul, sum_add_distrib, mul_assoc, mul_sum]

def flipM (A : I → J → ℝ) : J → I → ℝ := fun j i => A i j

def pay (A : I → J → ℝ) (p : Dist I) (y : Dist J) :=
  avg p fun i => avg y (A i)

theorem pay_flip (A : I → J → ℝ) (p : Dist I) (y : Dist J) :
    pay (flipM A) y p = pay A p y := by
  unfold pay avg flipM
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem pay_cols (A : I → J → ℝ) (p : Dist I) (y : Dist J) :
    avg y (fun j => avg p (fun i => A i j)) = pay A p y := pay_flip A p y

def Box (A : I → J → ℝ) : Prop := ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1

omit [Fintype I] [Fintype J] in
theorem box_flip {A : I → J → ℝ} (h : Box A) : Box (flipM A) := fun j i => h i j

theorem pay_box {A : I → J → ℝ} (h : Box A) (p : Dist I) (y : Dist J) :
    0 ≤ pay A p y ∧ pay A p y ≤ 1 :=
  ⟨avg_lower p fun i => avg_lower y fun j => (h i j).1,
   avg_upper p fun i => avg_upper y fun j => (h i j).2⟩

variable [Nonempty I] [Nonempty J]

def br (A : I → J → ℝ) (y : Dist J) : I :=
  (exists_max_image univ (fun i => avg y (A i)) univ_nonempty).choose

def best (A : I → J → ℝ) (y : Dist J) := avg y (A (br A y))

omit [Nonempty J] in
theorem le_best (A : I → J → ℝ) (y : Dist J) (i : I) :
    avg y (A i) ≤ best A y :=
  (exists_max_image univ (fun k => avg y (A k)) univ_nonempty).choose_spec.2 i (mem_univ i)

omit [Nonempty J] in
theorem best_le {A : I → J → ℝ} (h : Box A) (y : Dist J) : best A y ≤ 1 :=
  avg_upper y fun j => (h _ j).2

def reg (A : I → J → ℝ) (p : Dist I) (y : Dist J) := best A y - pay A p y

omit [Nonempty J] in
theorem reg_nn (A : I → J → ℝ) (p : Dist I) (y : Dist J) :
    0 ≤ reg A p y :=
  sub_nonneg.mpr (avg_upper p (le_best A y))

def K (x y : ℝ) := R * max x y + r * min x y

theorem K_symm (x y : ℝ) : K x y = K y x := by rw [K, K, max_comm, min_comm]

theorem K_forms (x y : ℝ) : K x y = max (R*x + r*y) (r*x + R*y) := by
  rcases le_total y x with h|h
  · rw [K, max_eq_left h, min_eq_right h, max_eq_left]
    nlinarith only [mul_nonneg (sub_nonneg.mpr r_le_R) (sub_nonneg.mpr h)]
  · rw [K, max_eq_right h, min_eq_left h, max_eq_right]
    · ring
    · nlinarith only [mul_nonneg (sub_nonneg.mpr r_le_R) (sub_nonneg.mpr h)]

def Nash (A B : I → J → ℝ) (p : Dist I) (y : Dist J) : Prop :=
  reg A p y ≤ r ∧ reg (flipM B) y p ≤ r

omit [Nonempty I] in
/-- The column player's regret under a convex mixture of two row strategies. -/
theorem col_mix {B : I → J → ℝ} (hB : Box B) (p s : Dist I) (y : Dist J)
    (t : ℝ) (ht : 0 ≤ t) (h1 : t ≤ 1) :
    reg (flipM B) y (mix p s t ht h1) ≤ t * reg (flipM B) y p + (1-t) := by
  let j := br (flipM B) (mix p s t ht h1)
  have hb : avg s (flipM B j) - pay B s y ≤ 1 :=
    sub_le_self _ (pay_box hB s y).1 |>.trans (avg_upper s fun i => (hB i j).2)
  have ha := le_best (flipM B) p j
  unfold reg
  rw [pay_flip, pay_flip]
  change avg (mix p s t ht h1) (flipM B j) - avg (mix p s t ht h1) (fun i => avg y (B i)) ≤ _
  rw [avg_mix, avg_mix]
  unfold pay at hb ⊢
  linarith only [mul_le_mul_of_nonneg_left ha ht,
    mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr h1)]

theorem repair_high {A B : I → J → ℝ} (hB : Box B) (p : Dist I) (y : Dist J)
    (hK : K (reg A p y) (reg (flipM B) y p) ≤ r) (hh : r < reg A p y) :
    ∃ p' : Dist I, reg A p' y = r ∧ reg (flipM B) y p' ≤ r := by
  let x := reg A p y
  let t := r / x
  have hx : 0 < x := r_pos.trans hh
  have ht : 0 ≤ t := (div_pos r_pos hx).le
  have h1 : t ≤ 1 := (div_le_one hx).mpr hh.le
  have ht' : t * x = r := div_mul_cancel₀ _ hx.ne'
  have hk : R * x + r * reg (flipM B) y p ≤ r := by
    rw [K_forms] at hK
    exact (le_max_left _ _).trans hK
  refine ⟨mix p (point (br A y)) t ht h1, ?_, (col_mix hB _ _ _ _ _ _).trans ?_⟩
  · rw [reg, pay, avg_mix, avg_point]
    unfold x reg pay best at ht'
    unfold best
    linarith only [ht']
  · apply le_of_mul_le_mul_left _ hx
    unfold R at hk
    linarith only [hk, ht', congrArg (fun z => z * reg (flipM B) y p) ht']

/-- Passing the weighted regret test yields a pair of strategies at tolerance r. -/
theorem repair {A B : I → J → ℝ} (hA : Box A) (hB : Box B) (p : Dist I) (y : Dist J)
    (h : K (reg A p y) (reg (flipM B) y p) ≤ r) :
    ∃ p' y', Nash A B p' y' := by
  rcases le_or_gt (reg A p y) r with hx|hx
  · rcases le_or_gt (reg (flipM B) y p) r with hy|hy
    · exact ⟨p, y, hx, hy⟩
    · rw [K_symm] at h
      obtain ⟨y', heq, hle⟩ := repair_high (box_flip hA) y p h hy
      exact ⟨p, y', hle, heq.le⟩
  · obtain ⟨p', heq, hle⟩ := repair_high hB p y h hx
    exact ⟨p', y, heq.le, hle⟩

#print axioms repair

/-- This form of finite minimax is the sole external game-theoretic hypothesis.
It needs the maximizing strategy's strict inequalities only on pure columns. -/
def Minimax (I J : Type) [Fintype I] [Fintype J] : Prop :=
  ∀ F : I → J → ℝ,
    (∃ y : Dist J, ∀ i, avg y (F i) ≤ r) ∨
    (∃ π : Dist I, ∀ j, r < avg π (fun i => F i j))

/-- The Boolean chooses the coefficient 1−τ. -/
def weight (b : Bool) : ℝ := if b then R else r

theorem weight_range (b : Bool) : r ≤ weight b ∧ weight b ≤ R := by
  cases b
  · exact ⟨le_rfl, r_le_R⟩
  · exact ⟨r_le_R, le_rfl⟩

def D (A B : I → J → ℝ) (p : Dist I) (k : I × Bool) (j : J) :=
  weight k.2 * (A k.1 j - avg p (fun i => A i j)) +
  (1-weight k.2) * (best (flipM B) p - avg p (fun i => B i j))

omit [Nonempty I] in
theorem D_avg (A B : I → J → ℝ) (p : Dist I) (k : I × Bool) (y : Dist J) :
    avg y (D A B p k) = weight k.2 * (avg y (A k.1) - pay A p y) +
      (1-weight k.2) * reg (flipM B) y p := by
  unfold D reg
  rw [avg_add, avg_scale, avg_sub, avg_scale, avg_sub, avg_const, pay_cols, pay_cols, pay_flip]

theorem fixed_iff (A B : I → J → ℝ) (p : Dist I) (y : Dist J) :
    (∀ k, avg y (D A B p k) ≤ r) ↔ K (reg A p y) (reg (flipM B) y p) ≤ r := by
  rw [K_forms, max_le_iff]
  have hR : 1 - R = r := by unfold R; ring
  constructor
  · intro h
    constructor
    · have hh := h (br A y, true)
      rw [D_avg, show weight (br A y, true).2 = R from rfl, hR] at hh
      exact hh
    · have hh := h (br A y, false)
      rw [D_avg, show weight (br A y, false).2 = r from rfl] at hh
      exact hh
  · rintro ⟨h1,h2⟩ ⟨i,b⟩
    rw [D_avg]
    have hi : avg y (A i) - pay A p y ≤ reg A p y := sub_le_sub (le_best A y i) le_rfl
    cases b
    · exact (add_le_add (mul_le_mul_of_nonneg_left hi r_pos.le) le_rfl).trans h2
    · rw [show weight (i, true).2 = R from rfl, hR]
      exact (add_le_add (mul_le_mul_of_nonneg_left hi R_pos.le) le_rfl).trans h1

section Dual
omit [Nonempty I] [Nonempty J]

def mass (π : Dist (I × Bool)) := avg π (fun k => weight k.2)

theorem mass_range (π : Dist (I × Bool)) : r ≤ mass π ∧ mass π ≤ R :=
  ⟨avg_lower π fun k => (weight_range k.2).1,
   avg_upper π fun k => (weight_range k.2).2⟩

theorem mass_pos (π : Dist (I × Bool)) : 0 < mass π := r_pos.trans_le (mass_range π).1

def raw (π : Dist (I × Bool)) (i : I) := ∑ b, π.w (i,b) * weight b

theorem raw_total (π : Dist (I × Bool)) : ∑ i, raw π i = mass π := by
  rw [mass, avg, Fintype.sum_prod_type]
  rfl

def normalize (π : Dist (I × Bool)) : Dist I where
  w i := raw π i / mass π
  nn i := div_nonneg (sum_nonneg fun b _ => mul_nonneg (π.nn (i,b))
    (r_pos.le.trans (weight_range b).1)) (mass_pos π).le
  total := by
    simp only [div_eq_mul_inv, ← sum_mul, raw_total]
    exact mul_inv_cancel₀ (mass_pos π).ne'

def slope (π : Dist (I × Bool)) := (1 - mass π) / mass π

theorem slope_id (π : Dist (I × Bool)) :
    slope π = 1 / mass π - 1 ∧ mass π * slope π = 1 - mass π := by
  unfold slope
  constructor
  · rw [sub_div, div_self (mass_pos π).ne']
  · exact mul_div_cancel₀ _ (mass_pos π).ne'

theorem slope_range (π : Dist (I × Bool)) : q ≤ slope π ∧ slope π ≤ L := by
  obtain ⟨h1,h2⟩ := mass_range π
  rw [slope, q, L, div_le_div_iff₀ R_pos (mass_pos π), div_le_div_iff₀ (mass_pos π) r_pos]
  unfold R at h2 ⊢
  constructor <;> linarith only [h1, h2]

theorem weighted_avg (π : Dist (I × Bool)) (f : I → ℝ) :
    avg π (fun k => weight k.2 * f k.1) = mass π * avg (normalize π) f := by
  rw [avg, Fintype.sum_prod_type, avg, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, show (normalize π).w i = raw π i / mass π from rfl,
    mul_div_cancel₀ _ (mass_pos π).ne', raw, sum_mul]
  exact sum_congr rfl fun b _ => (mul_assoc _ _ _).symm

theorem weighted_const (π : Dist (I × Bool)) (c : ℝ) :
    avg π (fun k => (1-weight k.2)*c) = (1-mass π)*c := by
  simp only [avg, ← mul_assoc, ← sum_mul]
  rw [← avg, avg_sub, avg_const]
  rfl
end Dual

omit [Nonempty I] in
/-- Exact decomposition, before comparing the zero-sum value with r. -/
theorem dual_identity (A B : I → J → ℝ) (p : Dist I) (π : Dist (I × Bool)) (e : Dist J) :
    pay (D A B p) π e =
      mass π * (pay A (normalize π) e - pay A p e + slope π * reg (flipM B) e p) := by
  rw [pay]
  have he : (fun k => avg e (D A B p k)) =
      (fun k => weight k.2 * (avg e (A k.1) - pay A p e) +
        (1-weight k.2) * reg (flipM B) e p) := funext (fun k => D_avg A B p k e)
  rw [he, avg_add, weighted_avg π (fun i => avg e (A i) - pay A p e), avg_sub, avg_const,
    weighted_const, mul_add, ← mul_assoc (mass π) (slope π), (slope_id π).2]
  rfl

def Feedback (A B : I → J → ℝ) (p u : Dist I) (a : ℝ) : Prop :=
  q ≤ a ∧ a ≤ L ∧ ∀ e : Dist J,
    r*(1+a) < pay A u e - pay A p e + a * (best (flipM B) p - pay B p e)

omit [Nonempty I] in
/-- Equation (1) for every mixed column, derived from strict pure-column inequalities. -/
theorem feedback_of_dual (A B : I → J → ℝ) (p : Dist I) (π : Dist (I × Bool))
    (h : ∀ j, r < avg π (fun i => D A B p i j)) :
    Feedback A B p (normalize π) (slope π) := by
  refine ⟨(slope_range π).1, (slope_range π).2, fun e => ?_⟩
  have hp : r < pay (D A B p) π e := (avg_strict e h).trans_eq (pay_cols _ _ _)
  rw [dual_identity, reg, pay_flip] at hp
  apply lt_of_mul_lt_mul_left _ (mass_pos π).le
  have hm : mass π * (r * (1+slope π)) = r := by
    linarith only [congrArg (fun z => r * z) (slope_id π).2]
  rw [hm]
  exact hp

/-- Fixed-row test, assuming only a finite minimax alternative at the given dimensions. -/
theorem fixed_test (mm : Minimax (I × Bool) J) (A B : I → J → ℝ) (p : Dist I) :
    (∃ y : Dist J, K (reg A p y) (reg (flipM B) y p) ≤ r) ∨
    (∃ u a, Feedback A B p u a) := by
  rcases mm (D A B p) with ⟨y,hy⟩ | ⟨π,hπ⟩
  · exact Or.inl ⟨y, (fixed_iff A B p y).mp hy⟩
  · exact Or.inr ⟨_, _, feedback_of_dual A B p π hπ⟩

theorem fixed_repair_or_feedback (mm : Minimax (I × Bool) J) {A B : I → J → ℝ}
    (hA : Box A) (hB : Box B) (p : Dist I) :
    (∃ p' y', Nash A B p' y') ∨ (∃ u a, Feedback A B p u a) := by
  rcases fixed_test mm A B p with ⟨y,hy⟩ | hf
  · exact Or.inl (repair hA hB p y hy)
  · exact Or.inr hf

#print axioms fixed_repair_or_feedback

def Fails (A B : I → J → ℝ) (p : Dist I) : Prop :=
  ∀ y, r < K (reg A p y) (reg (flipM B) y p)

theorem feedback_of_fails (mm : Minimax (I × Bool) J)
    {A B : I → J → ℝ} {p : Dist I} (hf : Fails A B p) :
    ∃ u a, Feedback A B p u a := by
  rcases fixed_test mm A B p with ⟨y,hy⟩ | h
  · exact False.elim ((hf y).not_ge hy)
  · exact h

theorem cell_cap {A B : I → J → ℝ} (hA : Box A) (hB : Box B)
    (i : I) (j : J) (hf : Fails A B (point i)) : A i j + B i j < 2 - q := by
  have hk := hf (point j)
  let x := reg A (point i) (point j)
  let y := reg (flipM B) (point j) (point i)
  have hx : x ≤ 1 - A i j := by
    unfold x reg pay
    rw [avg_point, avg_point]
    exact sub_le_sub (best_le hA _) le_rfl
  have hy : y ≤ 1 - B i j := by
    unfold y reg
    rw [pay_flip, pay, avg_point, avg_point]
    exact sub_le_sub (best_le (box_flip hB) _) le_rfl
  have hu : K x y ≤ R * (x+y) := by
    rw [K_forms, mul_add]
    exact max_le (add_le_add le_rfl (mul_le_mul_of_nonneg_right r_le_R (reg_nn _ _ _)))
      (add_le_add (mul_le_mul_of_nonneg_right r_le_R (reg_nn _ _ _)) le_rfl)
  have hq : q < x+y := (div_lt_iff₀ R_pos).mpr (by rw [mul_comm]; exact hk.trans_le hu)
  linarith only [hx,hy,hq]

theorem mixed_cap {A B : I → J → ℝ} (hA : Box A) (hB : Box B)
    (hf : ∀ i, Fails A B (point i)) (p : Dist I) (y : Dist J) :
    pay A p y + pay B p y ≤ 2 - q := by
  unfold pay
  rw [← avg_add]
  apply avg_upper
  intro i
  rw [← avg_add]
  exact avg_upper y fun j => (cell_cap hA hB i j (hf i)).le

#print axioms mixed_cap

def Safe (A : I → J → ℝ) (s : Dist I) : Prop :=
  ∀ e : Dist J, r ≤ pay A s e

omit [Nonempty I] [Nonempty J] in
theorem safe_of_dual (A : I → J → ℝ) (p : Dist I)
    (h : ∀ j, r < avg p (fun i => A i j)) : Safe A p :=
  fun e => ((avg_strict e h).trans_eq (pay_cols _ _ _)).le

theorem safety_test (mm : Minimax I J) (mm' : Minimax J I) {A B : I → J → ℝ}
    (hA : Box A) (hB : Box B) :
    (∃ p y, Nash A B p y) ∨ (∃ s, Safe A s) ∨ (∃ t, Safe (flipM B) t) := by
  rcases mm A with ⟨y,hy⟩ | ⟨s,hs⟩
  · rcases mm' (flipM B) with ⟨p,hp⟩ | ⟨t,ht⟩
    · refine Or.inl ⟨p, y, ?_, ?_⟩
      · exact (sub_le_self _ (pay_box hA p y).1).trans (hy (br A y))
      · exact (sub_le_self _ (pay_box (box_flip hB) y p).1).trans (hp (br (flipM B) p))
    · exact Or.inr (Or.inr ⟨t, safe_of_dual _ _ ht⟩)
  · exact Or.inr (Or.inl ⟨s, safe_of_dual _ _ hs⟩)

/-- The first inequality in (2) applies simultaneously to every mixed row u.
The second inequality uses the safety bound at the anchor s. -/
def ColFeedback (A B : I → J → ℝ) (s : Dist I) (j : J) (d : Dist J) (z : ℝ) : Prop :=
  q ≤ z ∧ z ≤ L ∧
  (∀ u : Dist I, pay B u (point j) - pay B u d + z * pay A u (point j) ≤ R*z - r) ∧
  pay B s (point j) - pay B s d ≤ min 1 (z*(1-2*r)-r)

omit [Nonempty J] in
theorem transpose_feedback {A B : I → J → ℝ}
    (hA : Box A) (hB : Box B) {s : Dist I} (hs : Safe A s)
    {j : J} {d : Dist J} {z : ℝ} (hf : Feedback (flipM B) (flipM A) (point j) d z) :
    ColFeedback A B s j d z := by
  obtain ⟨hz, hL, hf⟩ := hf
  have hz' := q_pos.le.trans hz
  have hu : ∀ u : Dist I, pay B u (point j) - pay B u d + z * pay A u (point j) ≤ R*z - r := by
    intro u
    have h := hf u
    rw [pay_flip, pay_flip, pay_flip] at h
    change r * (1+z) < pay B u d - pay B u (point j) +
      z * (best A (point j) - pay A u (point j)) at h
    unfold R
    linarith only [h, mul_le_mul_of_nonneg_left (best_le hA (point j)) hz']
  refine ⟨hz, hL, hu, le_min ?_ ?_⟩
  · exact (sub_le_self _ (pay_box hB s d).1).trans (pay_box hB s (point j)).2
  · have ha := hu s
    unfold R at ha
    linarith only [ha, mul_le_mul_of_nonneg_left (hs (point j)) hz']

theorem transpose_test (mm : Minimax (J × Bool) I)
    {A B : I → J → ℝ} (hA : Box A) (hB : Box B) {s : Dist I} (hs : Safe A s)
    (j : J) (hf : Fails (flipM B) (flipM A) (point j)) :
    ∃ d z, ColFeedback A B s j d z := by
  obtain ⟨d,z,h⟩ := feedback_of_fails mm hf
  exact ⟨d,z,transpose_feedback hA hB hs h⟩

#print axioms transpose_test

/-- The structural conclusions at the end of §1, including one common
column reply and one slope per pure column. -/
def Initial (A B : I → J → ℝ) : Prop :=
  ∃ s : Dist I, Safe A s ∧
    (∀ p y, pay A p y + pay B p y ≤ 2 - q) ∧
    (∀ j, ∃ d z, ColFeedback A B s j d z)

theorem initial_of_fails (mm : Minimax (J × Bool) I)
    {A B : I → J → ℝ} (hA : Box A) (hB : Box B)
    (hf : ∀ i, Fails A B (point i)) (hg : ∀ j, Fails (flipM B) (flipM A) (point j))
    (hs : ∃ s, Safe A s) : Initial A B := by
  obtain ⟨s,hs⟩ := hs
  exact ⟨s,hs,mixed_cap hA hB hf,fun j => transpose_test mm hA hB hs j (hg j)⟩

theorem pure_tests {A B : I → J → ℝ} (hA : Box A) (hB : Box B) :
    (∃ p y, Nash A B p y) ∨ (∀ i, Fails A B (point i)) := by
  by_cases h : ∀ i, Fails A B (point i)
  · exact Or.inr h
  · unfold Fails at h
    push Not at h
    obtain ⟨i, y, hy⟩ := h
    exact Or.inl (repair hA hB (point i) y hy)

/-- Combined initial test for either ordering of the players. -/
theorem initial_test (mm : Minimax I J) (mm' : Minimax J I)
    (mr : Minimax (I × Bool) J) (mc : Minimax (J × Bool) I)
    {A B : I → J → ℝ} (hA : Box A) (hB : Box B) :
    (∃ p y, Nash A B p y) ∨ Initial A B ∨ Initial (flipM B) (flipM A) := by
  rcases pure_tests hA hB with h|hf
  · exact Or.inl h
  rcases pure_tests (box_flip hB) (box_flip hA) with ⟨y,p,h1,h2⟩|hg
  · exact Or.inl ⟨p,y,h2,h1⟩
  rcases safety_test mm mm' hA hB with h|h|h
  · exact Or.inl h
  · exact Or.inr (Or.inl (initial_of_fails mc hA hB hf hg h))
  · exact Or.inr (Or.inr (initial_of_fails mr (box_flip hB) (box_flip hA) hg hf h))

#print axioms initial_of_fails
#print axioms initial_test

end Stitch.Game
end

