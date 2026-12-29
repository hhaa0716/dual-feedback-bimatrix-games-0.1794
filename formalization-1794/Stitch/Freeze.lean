import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Freezing a local feedback event (dynamic.md §5). All payoff variables are
evaluated at one arbitrary comparison column e. The value M is always taken
at the original prediction. Distances in label space enter through the
coordinate bounds and the separate Lipschitz hypotheses on γ and θ.
-/
namespace Stitch.Freeze

noncomputable section

def InUnit (x : ℝ) : Prop := 0 ≤ x ∧ x ≤ 1

lemma unit_dist {x y : ℝ} (hx : InUnit x) (hy : InUnit y) : |x - y| ≤ 1 := by
  exact abs_sub_le_iff.mpr ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩

lemma change_slope {a A x y d : ℝ} (h : |A-a| ≤ d) (hx : InUnit x)
    (hy : InUnit y) : |(A-a)*(x-y)| ≤ d := by
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (unit_dist hx hy)).trans h

/-- First change the slope with the *original* column gap M - C in [0,1],
then use the frozen prediction at the new slope A. -/
theorem first_loss {r a A L X R C Rf Cf M d t ε₀ : ℝ}
    (hr : InUnit r) (hA : 0 ≤ A) (hL : A ≤ L)
    (hg : InUnit (M-C)) (ha : |A-a| ≤ d)
    (htR : |R-Rf| ≤ t) (htC : |C-Cf| ≤ t)
    (h8 : r*(1+a)-ε₀ ≤ (X-R)+a*(M-C)) :
    -(ε₀+(1+L)*t+d) ≤ (X-Rf)+A*(M-Cf)-r*(1+A) := by
  have h₁ := (abs_le.mp (change_slope ha hg hr)).1
  have h₂ := (abs_le.mp htR).1
  have h₃ := mul_le_mul_of_nonneg_left (abs_le.mp htC).1 hA
  have h₄ := mul_le_mul_of_nonneg_right hL ((abs_nonneg _).trans htC)
  linarith only [h8, h₁, h₂, h₃, h₄]

/-- Replace M(u) by 1 before changing the second slope. -/
theorem second_loss {r b bv X Y X' M' d ε₀ : ℝ}
    (hr : InUnit r) (hY : InUnit Y) (hbv : 0 ≤ bv) (hM' : M' ≤ 1)
    (hb : |b-bv| ≤ d)
    (h8 : r*(1+bv)-ε₀ ≤ (X'-X)+bv*(M'-Y)) :
    X+b*Y-X' ≤ b*(1-r)-r+(ε₀+d) := by
  have hg : InUnit (1-Y) := ⟨by linarith [hY.2], by linarith [hY.1]⟩
  have h₁ := (abs_le.mp (change_slope hb hg hr)).1
  have h₂ := mul_le_mul_of_nonneg_left hM' hbv
  linarith only [h8, h₁, h₂]

/-- Bound the two losses simultaneously, keeping D symbolic. -/
theorem loss_budget {δ D L ε₀ : ℝ}
    (hD : 0 ≤ D) (hδ : 0 ≤ δ) (hmesh : δ*(D+1) ≤ 1/10^18)
    (hL : L ≤ 5) (hint : ε₀ ≤ 3/10^17) :
    ε₀+(1+L)*((2+4*D)*δ)+2*D*δ < 1/10^14 ∧
    ε₀+2*D*δ < 1/10^14 := by
  have h₁ := mul_le_mul_of_nonneg_right hL
    (mul_nonneg (show 0 ≤ 2+4*D by linarith) hδ)
  constructor <;> linarith only [hδ, hmesh, hint, h₁]

/-- Both parts of (11) for one real event. R,C are the payoffs of the
original prediction and Rf,Cf are the payoffs of the frozen prediction. -/
theorem real_event {r a A b bv L X Y X' R C Rf Cf M M' D δ ε₀ : ℝ}
    (hr : InUnit r) (hA : 0 ≤ A) (hAL : A ≤ L) (hL : L ≤ 5)
    (hg : InUnit (M-C)) (hY : InUnit Y) (hbv : 0 ≤ bv) (hM' : M' ≤ 1)
    (hD : 0 ≤ D) (hδ : 0 ≤ δ) (hmesh : δ*(D+1) ≤ 1/10^18)
    (hint : ε₀ ≤ 3/10^17)
    (ha : |A-a| ≤ 2*D*δ) (hb : |b-bv| ≤ 2*D*δ)
    (htR : |R-Rf| ≤ (2+4*D)*δ) (htC : |C-Cf| ≤ (2+4*D)*δ)
    (h8a : r*(1+a)-ε₀ ≤ (X-R)+a*(M-C))
    (h8b : r*(1+bv)-ε₀ ≤ (X'-X)+bv*(M'-Y)) :
    -(1/10^14) ≤ (X-Rf)+A*(M-Cf)-r*(1+A) ∧
    X+b*Y-X' ≤ b*(1-r)-r+1/10^14 := by
  obtain ⟨h₁, h₂⟩ := loss_budget hD hδ hmesh hL hint
  exact ⟨(neg_le_neg h₁.le).trans (first_loss hr hA hAL hg ha htR htC h8a),
    (second_loss hr hY hbv hM' hb h8b).trans (add_le_add_right h₂.le _)⟩

/-- At event zero the three row strategies are all the anchor. -/
theorem root_event {r L A b X Y M : ℝ}
    (hr : 0 ≤ r) (hL : r*(1+L) = 1)
    (hA : 0 ≤ A) (hAL : A ≤ L) (hb : 0 ≤ b) (hbL : b ≤ L)
    (hg : Y ≤ M) (hY : Y ≤ 1) :
    -1 ≤ (X-X)+A*(M-Y)-r*(1+A) ∧
    X+b*Y-X ≤ b*(1-r)-r+1 := by
  constructor
  · linarith only [hL, mul_le_mul_of_nonneg_left hAL hr, mul_le_mul_of_nonneg_left hg hA]
  · linarith only [hL, mul_le_mul_of_nonneg_left hbL hr, mul_le_mul_of_nonneg_left hY hb]

theorem parameters :
    InUnit (1794/10000) ∧
    (1794/10000 : ℝ)*(1+8206/1794) = 1 ∧ (8206/1794 : ℝ) ≤ 5 ∧
    (2*(1+2*(8206/1794))/10^18 : ℝ) ≤ 3/10^17 := by
  norm_num [InUnit]

section Prediction

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

def Prob (μ : I → ℝ) : Prop := (∀ i, 0 ≤ μ i) ∧ ∑ i, μ i = 1

def avg (μ f : I → ℝ) := ∑ i, μ i * f i

lemma avg_unit {μ f : I → ℝ} (h : Prob μ) (hf : ∀ i, InUnit (f i)) :
    InUnit (avg μ f) := by
  constructor
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (h.1 i) (hf i).1
  · exact (Finset.sum_le_sum fun i _ =>
      mul_le_of_le_one_right (h.1 i) (hf i).2).trans h.2.le

lemma avg_dist {μ f g : I → ℝ} {d : ℝ} (h : Prob μ)
    (hf : ∀ i, 0 < μ i → |f i - g i| ≤ d) :
    |avg μ f - avg μ g| ≤ d := by
  unfold avg
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, μ i * d := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg (h.1 i)]
      rcases (h.1 i).eq_or_lt with he | hp
      · simp [← he]
      exact mul_le_mul_of_nonneg_left (hf i hp) hp.le
    _ = d := by rw [← Finset.sum_mul, h.2, one_mul]

def blend (t a b : ℝ) := t*a+(1-t)*b

lemma blend_unit {t a b : ℝ} (ht : InUnit t) (ha : InUnit a) (hb : InUnit b) :
    InUnit (blend t a b) := by
  unfold blend
  constructor
  · exact add_nonneg (mul_nonneg ht.1 ha.1) (mul_nonneg (sub_nonneg.mpr ht.2) hb.1)
  · linarith only [mul_le_of_le_one_right ht.1 ha.2,
      mul_le_of_le_one_right (sub_nonneg.mpr ht.2) hb.2]

lemma blend_dist {t t' a b d : ℝ} (ha : InUnit a) (hb : InUnit b)
    (ht : |t-t'| ≤ d) : |blend t a b - blend t' a b| ≤ d := by
  rw [show blend t a b - blend t' a b = (t-t')*(a-b) by unfold blend; ring]
  exact change_slope ht ha hb

/-- I can index joint draws of a window, offset and past event. The cutoff
at 7/12 is included in the mixing coefficient τ i. -/
def pred (μ : I → ℝ) (a : ℝ) (u v : I → ℝ) (γ : ℝ) (τ : I → ℝ) :=
  blend γ a (avg μ fun i => blend (τ i) (v i) (u i))

lemma pred_dist {μ u v τ τ' : I → ℝ} {a γ γ' d : ℝ}
    (h : Prob μ) (ha : InUnit a) (hu : ∀ i, InUnit (u i)) (hv : ∀ i, InUnit (v i))
    (hτ : ∀ i, InUnit (τ i)) (hγ' : InUnit γ')
    (hg : |γ-γ'| ≤ d) (ht : ∀ i, |τ i-τ' i| ≤ d) :
    |pred μ a u v γ τ - pred μ a u v γ' τ'| ≤ 2*d := by
  refine (abs_sub_le _ (pred μ a u v γ' τ) _).trans ?_
  rw [two_mul]
  refine add_le_add (blend_dist ha (avg_unit h fun i =>
    blend_unit (hτ i) (hv i) (hu i)) hg) ?_
  unfold pred blend
  rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr hγ'.2)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hγ'.1)).trans ?_
  exact avg_dist h fun i _ => blend_dist (hv i) (hu i) (ht i)

def mix (p : J → ℝ) (μ : J → I → ℝ) : I → ℝ := fun i => avg p fun j => μ j i

lemma avg_mix (p : J → ℝ) (μ : J → I → ℝ) (f : I → ℝ) :
    avg (mix p μ) f = avg p (fun j => avg (μ j) f) := by
  unfold mix avg
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

lemma prob_mix {p : J → ℝ} {μ : J → I → ℝ} (hp : Prob p) (hμ : ∀ j, Prob (μ j)) :
    Prob (mix p μ) := by
  constructor
  · exact fun i => Finset.sum_nonneg fun j _ => mul_nonneg (hp.1 j) ((hμ j).1 i)
  · have he := avg_mix p μ (fun _ => 1)
    simpa only [avg, mul_one, fun j => (hμ j).2, hp.2] using he

lemma avg_blend {p : J → ℝ} (hp : Prob p) (f : J → ℝ) (t a : ℝ) :
    blend t a (avg p f) = avg p (fun j => blend t a (f j)) := by
  unfold avg blend
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp.2, one_mul]
  rw [Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl (fun j _ => mul_left_comm (1-t) (p j) (f j))

lemma pred_mix {p : J → ℝ} (hp : Prob p)
    (μ : J → I → ℝ) (a : ℝ) (u v : I → ℝ) (γ : ℝ) (τ : I → ℝ) :
    pred (mix p μ) a u v γ τ = avg p (fun j => pred (μ j) a u v γ τ) := by
  unfold pred
  rw [avg_mix]
  exact avg_blend hp _ _ _

/-- The two bounds of (9),(10) for an arbitrary payoff test in [0,1].
p gives the barycentric coordinates. μ j is the history law at vertex j.
The index 0 on γ₀,τ₀ refers to the event's own label. -/
theorem prediction_bounds {p : J → ℝ} {μ : J → I → ℝ} {a γ₀ γf δ D : ℝ}
    {u v τ₀ τf : I → ℝ} {γ : J → ℝ} {τ : J → I → ℝ}
    (hp : Prob p) (hμ : ∀ j, Prob (μ j))
    (ha : InUnit a) (hu : ∀ i, InUnit (u i)) (hv : ∀ i, InUnit (v i))
    (hγ₀ : InUnit γ₀) (hγf : InUnit γf) (hτ₀ : ∀ i, InUnit (τ₀ i))
    (hτ : ∀ j i, InUnit (τ j i))
    (hg : ∀ j, 0 < p j → |γ j-γ₀| ≤ δ)
    (ht : ∀ j, 0 < p j → ∀ i, |τ j i-τ₀ i| ≤ δ)
    (hg' : |γ₀-γf| ≤ 2*D*δ) (ht' : ∀ i, |τ₀ i-τf i| ≤ 2*D*δ) :
    let actual := avg p (fun j => pred (μ j) a u v (γ j) (τ j))
    |actual - pred (mix p μ) a u v γ₀ τ₀| ≤ 2*δ ∧
    |actual - pred (mix p μ) a u v γf τf| ≤ (2+4*D)*δ := by
  intro actual
  have h₉ : |actual - pred (mix p μ) a u v γ₀ τ₀| ≤ 2*δ := by
    rw [pred_mix hp]
    exact avg_dist hp fun j hj =>
      pred_dist (hμ j) ha hu hv (hτ j) hγ₀ (hg j hj) (ht j hj)
  refine ⟨h₉, (abs_sub_le _ (pred (mix p μ) a u v γ₀ τ₀) _).trans ?_⟩
  have hf := pred_dist (prob_mix hp hμ) ha hu hv hτ₀ hγf hg' ht'
  linarith only [h₉, hf]


/-- Total variation as half the ℓ¹ distance. -/
def TV (x y : K → ℝ) := (∑ k, |x k-y k|)/2

lemma tv_of_tests {x y : K → ℝ} {d : ℝ}
    (h : ∀ f, (∀ k, InUnit (f k)) → |avg x f - avg y f| ≤ d) :
    TV x y ≤ d := by
  let f (k : K) : ℝ := if y k ≤ x k then 1 else 0
  let g (k : K) : ℝ := if y k ≤ x k then 0 else 1
  have hf := (abs_sub_le_iff.mp (h f (by
    intro k; unfold f; split <;> norm_num [InUnit]))).1
  have hg := (abs_sub_le_iff.mp (h g (by
    intro k; unfold g; split <;> norm_num [InUnit]))).2
  have hsum : (∑ k, |x k-y k|) = (avg x f - avg y f) + (avg y g - avg x g) := by
    unfold avg
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hxy : y k ≤ x k
    · simp [f, g, hxy, abs_of_nonneg (sub_nonneg.mpr hxy)]
    · simp [f, g, hxy, abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hxy))]
  unfold TV
  linarith only [hsum, hf, hg]

def blendRow (t : ℝ) (x y : K → ℝ) (k : K) := blend t (x k) (y k)

lemma test_blend (t : ℝ) (x y f : K → ℝ) :
    avg (blendRow t x y) f = blend t (avg x f) (avg y f) := by
  unfold avg blendRow blend
  simp only [add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]

def predRow (μ : I → ℝ) (a : K → ℝ) (u v : I → K → ℝ) (γ : ℝ) (τ : I → ℝ) :=
  blendRow γ a (mix μ fun i => blendRow (τ i) (v i) (u i))

lemma test_pred (μ : I → ℝ) (a : K → ℝ) (u v : I → K → ℝ)
    (γ : ℝ) (τ : I → ℝ) (f : K → ℝ) :
    avg (predRow μ a u v γ τ) f =
      pred μ (avg a f) (fun i => avg (u i) f) (fun i => avg (v i) f) γ τ := by
  simp only [predRow, test_blend, avg_mix, pred]

/-- The original TV formulations of (9) and the second part of (10). -/
theorem tv_bounds {p : J → ℝ} {μ : J → I → ℝ} {γ₀ γf δ D : ℝ}
    {a : K → ℝ} {u v : I → K → ℝ} {τ₀ τf : I → ℝ} {γ : J → ℝ} {τ : J → I → ℝ}
    (hp : Prob p) (hμ : ∀ j, Prob (μ j))
    (ha : Prob a) (hu : ∀ i, Prob (u i)) (hv : ∀ i, Prob (v i))
    (hγ₀ : InUnit γ₀) (hγf : InUnit γf) (hτ₀ : ∀ i, InUnit (τ₀ i))
    (hτ : ∀ j i, InUnit (τ j i))
    (hg : ∀ j, 0 < p j → |γ j-γ₀| ≤ δ)
    (ht : ∀ j, 0 < p j → ∀ i, |τ j i-τ₀ i| ≤ δ)
    (hg' : |γ₀-γf| ≤ 2*D*δ) (ht' : ∀ i, |τ₀ i-τf i| ≤ 2*D*δ) :
    let actual := mix p (fun j => predRow (μ j) a u v (γ j) (τ j))
    TV actual (predRow (mix p μ) a u v γ₀ τ₀) ≤ 2*δ ∧
    TV actual (predRow (mix p μ) a u v γf τf) ≤ (2+4*D)*δ := by
  intro actual
  have htest := fun (f : K → ℝ) (hf : ∀ k, InUnit (f k)) =>
    prediction_bounds hp hμ (avg_unit ha hf) (fun i => avg_unit (hu i) hf)
      (fun i => avg_unit (hv i) hf) hγ₀ hγf hτ₀ hτ hg ht hg' ht'
  constructor
  · apply tv_of_tests
    intro f hf
    simp only [actual, avg_mix, test_pred]
    exact (htest f hf).1
  · apply tv_of_tests
    intro f hf
    simp only [actual, avg_mix, test_pred]
    exact (htest f hf).2

end Prediction

section Coefficients

/-- A decreasing piecewise linear tail, with first knot (x,y). The invariant
includes the one-sided Lipschitz bound with constant 0.325. -/
structure Table (x y : ℝ) where
  val : ℝ → ℝ
  knot : val x = y
  nonneg : ∀ t, x ≤ t → 0 ≤ val t
  drop : ∀ s t, x ≤ s → s ≤ t →
    0 ≤ val s - val t ∧ val s - val t ≤ 325/1000*(t-s)

def Table.flat (x y : ℝ) (h : 0 ≤ y) : Table x y where
  val _ := y
  knot := rfl
  nonneg _ _ := h
  drop _ _ _ hst := by constructor <;> linarith

lemma minmax_split (z x : ℝ) : max z x + min z x = z+x := by
  rcases le_total z x with h|h
  · rw [max_eq_right h, min_eq_left h, add_comm]
  · rw [max_eq_left h, min_eq_right h]

/-- Prepend the segment from (x,y) to (x',y'). On the new interval
the tail contributes its endpoint value. To the right the added term is 0. -/
def Table.prepend (x y : ℝ) {x' y' : ℝ}
    (h : x < x' ∧ 0 ≤ (y-y')/(x'-x) ∧ (y-y')/(x'-x) ≤ 325/1000)
    (tail : Table x' y') : Table x y where
  val t := tail.val (max t x') + (y-y')/(x'-x)*(x'-min t x')
  knot := by
    rw [max_eq_right h.1.le, min_eq_left h.1.le, tail.knot,
      div_mul_cancel₀ _ (sub_pos.mpr h.1).ne']
    ring
  nonneg t _ := add_nonneg (tail.nonneg _ (le_max_right _ _))
    (mul_nonneg h.2.1 (sub_nonneg.mpr (min_le_right _ _)))
  drop s t _ hst := by
    obtain ⟨h₁, h₂⟩ := tail.drop (max s x') (max t x') (le_max_right _ _)
      (max_le_max hst le_rfl)
    have hd := sub_nonneg.mpr (min_le_min hst (le_refl x'))
    have ha := mul_nonneg h.2.1 hd
    have hb := mul_le_mul_of_nonneg_right h.2.2 hd
    constructor
    · linarith only [h₁, ha]
    · linarith only [h₂, hb, minmax_split s x', minmax_split t x']

def thetaTable : Table (22/100) (260/1000) := by
  refine Table.prepend _ _ (x' := 45/100) (y' := 205/1000) (by norm_num) ?_
  refine Table.prepend _ _ (x' := 65/100) (y' := 140/1000) (by norm_num) ?_
  refine Table.prepend _ _ (x' := 80/100) (y' := 115/1000) (by norm_num) ?_
  refine Table.prepend _ _ (x' := 90/100) (y' := 95/1000) (by norm_num) ?_
  refine Table.prepend _ _ (x' := 100/100) (y' := 86/1000) (by norm_num) ?_
  refine Table.prepend _ _ (x' := 115/100) (y' := 78/1000) (by norm_num) ?_
  refine Table.prepend _ _ (x' := 140/100) (y' := 68/1000) (by norm_num) ?_
  refine Table.prepend _ _ (x' := 170/100) (y' := 61/1000) (by norm_num) ?_
  refine Table.prepend _ _ (x' := 200/100) (y' := 55/1000) (by norm_num) ?_
  refine Table.prepend _ _ (x' := 250/100) (y' := 50/1000) (by norm_num) ?_
  refine Table.prepend _ _ (x' := 350/100) (y' := 41/1000) (by norm_num) ?_
  refine Table.prepend _ _ (x' := 460/100) (y' := 31/1000) (by norm_num) ?_
  exact Table.flat _ _ (by norm_num)

def baseTheta (b : ℝ) := thetaTable.val (max b (22/100))

theorem baseTheta_range (b : ℝ) : 0 ≤ baseTheta b ∧ baseTheta b ≤ 260/1000 := by
  constructor
  · exact thetaTable.nonneg _ (le_max_right _ _)
  · have h := (thetaTable.drop _ (max b (22/100)) le_rfl (le_max_right _ _)).1
    rw [thetaTable.knot] at h
    exact sub_nonneg.mp h

lemma baseTheta_drop {s t : ℝ} (h : s ≤ t) :
    |baseTheta s - baseTheta t| ≤ 325/1000*|s-t| := by
  obtain ⟨h₁,h₂⟩ := thetaTable.drop (max s (22/100)) (max t (22/100))
    (le_max_right _ _) (max_le_max h le_rfl)
  unfold baseTheta
  rw [abs_of_nonneg h₁]
  have h₃ := (abs_sub_le_iff.mp (abs_max_sub_max_le_abs s t (22/100))).2
  linarith only [h₂, h₃]

theorem baseTheta_lipschitz (s t : ℝ) :
    |baseTheta s - baseTheta t| ≤ 325/1000*|s-t| := by
  rcases le_total s t with h|h
  · exact baseTheta_drop h
  · rw [abs_sub_comm, abs_sub_comm s t]
    exact baseTheta_drop h

def clip (lo hi t : ℝ) := max lo (min hi t)

lemma min_cap (c s t : ℝ) : |min s c-min t c| ≤ |s-t| := by
  simpa only [sub_self, abs_zero, max_eq_left (abs_nonneg (s-t))]
    using abs_min_sub_min_le_max s c t c

lemma clip_dist (lo hi s t : ℝ) : |clip lo hi s-clip lo hi t| ≤ |s-t| := by
  unfold clip
  rw [max_comm lo, max_comm lo, min_comm hi, min_comm hi]
  exact (abs_max_sub_max_le_abs _ _ _).trans (min_cap _ _ _)

lemma clip_range {lo hi : ℝ} (t : ℝ) (hle : lo ≤ hi) :
    lo ≤ clip lo hi t ∧ clip lo hi t ≤ hi :=
  ⟨le_max_left _ _, max_le hle (min_le_left _ _)⟩

def gamma (A b : ℝ) :=
  clip (16/100) (405/1000) (25/100+162/1000*(A-1)+21/1000*(min b (18/10)-1))

def factor (A : ℝ) := clip (2/10) (13/10) (1+A-95/100)

def theta (A b : ℝ) := baseTheta b * factor A

theorem gamma_unit (A b : ℝ) : InUnit (gamma A b) := by
  unfold gamma
  obtain ⟨h₁, h₂⟩ := clip_range (25/100+162/1000*(A-1)+21/1000*(min b (18/10)-1))
    (show (16/100 : ℝ) ≤ 405/1000 by norm_num)
  constructor <;> linarith only [h₁, h₂]

theorem gamma_lipschitz {A A' b b' d : ℝ} (ha : |A-A'| ≤ d) (hb : |b-b'| ≤ d) :
    |gamma A b - gamma A' b'| ≤ d := by
  refine (clip_dist _ _ _ _).trans ?_
  have hm := (min_cap (18/10) b b').trans hb
  have hd := (abs_nonneg _).trans ha
  rw [abs_le] at ha hm ⊢
  constructor <;> linarith

lemma factor_range (A : ℝ) : 0 ≤ factor A ∧ factor A ≤ 13/10 := by
  obtain ⟨h₁, h₂⟩ := clip_range (1+A-95/100) (show (2/10 : ℝ) ≤ 13/10 by norm_num)
  exact ⟨(by norm_num : (0 : ℝ) ≤ 2/10).trans h₁, h₂⟩

theorem theta_unit (A b : ℝ) : InUnit (theta A b) := by
  obtain ⟨h₁, h₂⟩ := baseTheta_range b
  obtain ⟨h₃, h₄⟩ := factor_range A
  exact ⟨mul_nonneg h₁ h₃, (mul_le_mul h₂ h₄ h₃ (by norm_num)).trans (by norm_num)⟩

theorem theta_lipschitz {A A' b b' d : ℝ} (ha : |A-A'| ≤ d) (hb : |b-b'| ≤ d) :
    |theta A b - theta A' b'| ≤ d := by
  have hd := (abs_nonneg _).trans ha
  have hf : |factor A - factor A'| ≤ d := by
    refine (clip_dist _ _ _ _).trans ?_
    rwa [sub_sub_sub_cancel_right, add_sub_add_left_eq_sub]
  have hg := (baseTheta_lipschitz b b').trans
    (mul_le_mul_of_nonneg_left hb (by norm_num))
  obtain ⟨h₁, h₂⟩ := baseTheta_range b
  obtain ⟨h₃, h₄⟩ := factor_range A'
  unfold theta
  refine (abs_sub_le _ (baseTheta b * factor A') _).trans ?_
  rw [← mul_sub, ← sub_mul, abs_mul, abs_mul, abs_of_nonneg h₁, abs_of_nonneg h₃]
  refine (add_le_add (mul_le_mul h₂ hf (abs_nonneg _) (by norm_num))
    (mul_le_mul hg h₄ h₃ (by linarith only [hd]))).trans ?_
  linarith only [hd]

def masked (A b t : ℝ) := if t ≤ 7/12 then theta A b else 0

theorem masked_unit (A b t : ℝ) : InUnit (masked A b t) := by
  unfold masked
  split
  · exact theta_unit A b
  · norm_num [InUnit]

theorem masked_lipschitz {A A' b b' d : ℝ} (ha : |A-A'| ≤ d)
    (hb : |b-b'| ≤ d) (t : ℝ) :
    |masked A b t-masked A' b' t| ≤ d := by
  unfold masked
  split
  · exact theta_lipschitz ha hb
  · simpa using (abs_nonneg _).trans ha

end Coefficients

section Local

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

/-- One event before the substitution of the frozen label. The distribution
μ j contains the joint law induced by the window, its offset, and the
history conditional on vertex j. The scale is the window index divided by
the number of windows. -/
structure Local (I J K : Type*) [Fintype I] [Fintype J] [Fintype K] where
  p : J → ℝ
  μ : J → I → ℝ
  X : J → ℝ
  Y : J → ℝ
  scale : I → ℝ
  anchor : K → ℝ
  u : I → K → ℝ
  v : I → K → ℝ
  hp : Prob p
  hμ : ∀ j, Prob (μ j)
  ha : Prob anchor
  hu : ∀ i, Prob (u i)
  hv : ∀ i, Prob (v i)

variable (w : Local I J K)
def Local.actual :=
  mix w.p (fun j => predRow (w.μ j) w.anchor w.u w.v (gamma (w.X j) (w.Y j))
    (fun i => masked (w.X j) (w.Y j) (w.scale i)))

def Local.frozen (A b : ℝ) :=
  predRow (mix w.p w.μ) w.anchor w.u w.v (gamma A b) (fun i => masked A b (w.scale i))

def Local.Near (a c δ : ℝ) := ∀ j, 0 < w.p j → |a-w.X j| ≤ δ ∧ |c-w.Y j| ≤ δ

lemma prob_blendRow {x y : K → ℝ} {t : ℝ} (ht : InUnit t) (hx : Prob x)
    (hy : Prob y) : Prob (blendRow t x y) := by
  constructor
  · exact fun i => add_nonneg (mul_nonneg ht.1 (hx.1 i))
      (mul_nonneg (sub_nonneg.mpr ht.2) (hy.1 i))
  · unfold blendRow blend
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx.2, hy.2]
    ring

lemma Local.prob_actual : Prob w.actual := by
  exact prob_mix w.hp fun j => prob_blendRow (gamma_unit _ _) w.ha
    (prob_mix (w.hμ j) fun i => prob_blendRow (masked_unit _ _ _) (w.hv i) (w.hu i))

/-- (9) and (10) with the concrete parameters and the same scale
test on both sides. -/
theorem Local.payoff_bounds {a c A b δ D : ℝ}
    (hnear : w.Near a c δ) (h₁ : |A-a| ≤ 2*D*δ) (h₂ : |b-c| ≤ 2*D*δ)
    {f : K → ℝ} (hf : ∀ i, InUnit (f i)) :
    |avg w.actual f - avg (w.frozen a c) f| ≤ 2*δ ∧
    |avg w.actual f - avg (w.frozen A b) f| ≤ (2+4*D)*δ := by
  rw [abs_sub_comm] at h₁ h₂
  simp only [actual, frozen, avg_mix, test_pred]
  refine prediction_bounds w.hp w.hμ (avg_unit w.ha hf)
    (fun i => avg_unit (w.hu i) hf) (fun i => avg_unit (w.hv i) hf)
    (gamma_unit a c) (gamma_unit A b) (fun i => masked_unit a c (w.scale i))
    (fun j i => masked_unit (w.X j) (w.Y j) (w.scale i)) ?_ ?_
    (gamma_lipschitz h₁ h₂) (fun i => masked_lipschitz h₁ h₂ (w.scale i))
  · intro j hj
    rw [abs_sub_comm]
    exact gamma_lipschitz (hnear j hj).1 (hnear j hj).2
  · intro j hj i
    rw [abs_sub_comm]
    exact masked_lipschitz (hnear j hj).1 (hnear j hj).2 _

theorem Local.tv {a c A b δ D : ℝ}
    (hnear : w.Near a c δ) (h₁ : |A-a| ≤ 2*D*δ) (h₂ : |b-c| ≤ 2*D*δ) :
    TV w.actual (w.frozen a c) ≤ 2*δ ∧
    TV w.actual (w.frozen A b) ≤ (2+4*D)*δ := by
  exact ⟨tv_of_tests (fun _ hf => (w.payoff_bounds hnear h₁ h₂ hf).1),
    tv_of_tests (fun _ hf => (w.payoff_bounds hnear h₁ h₂ hf).2)⟩

/-- One application of the local argument, through (11), using (8)
for the event's own two feedback slopes a,c and the coordinate drift
from the current label A,b. The functions R and C evaluate the two
payoffs against the same comparison column. -/
theorem Local.freeze_event {a c A b δ D ε₀ X Y X' M M' : ℝ} {R C : K → ℝ}
    (hnear : w.Near a c δ) (h₁ : |A-a| ≤ 2*D*δ) (h₂ : |b-c| ≤ 2*D*δ)
    (hD : 0 ≤ D) (hδ : 0 ≤ δ) (hmesh : δ*(D+1) ≤ 1/10^18)
    (hint : ε₀ ≤ 3/10^17) (hA : 0 ≤ A) (hAL : A ≤ 8206/1794) (hc : 0 ≤ c)
    (hR : ∀ i, InUnit (R i)) (hC : ∀ i, InUnit (C i))
    (hM : avg w.actual C ≤ M) (hMu : M ≤ 1) (hM' : M' ≤ 1) (hY : InUnit Y)
    (h8a : (1794/10000)*(1+a)-ε₀ ≤ (X-avg w.actual R)+a*(M-avg w.actual C))
    (h8b : (1794/10000)*(1+c)-ε₀ ≤ (X'-X)+c*(M'-Y)) :
    let q := w.frozen A b;
    -(1/10^14) ≤ (X-avg q R)+A*(M-avg q C)-(1794/10000)*(1+A) ∧
    X+b*Y-X' ≤ b*(1-1794/10000)-1794/10000+1/10^14 := by
  have hg : InUnit (M-avg w.actual C) :=
    ⟨sub_nonneg.mpr hM, (sub_le_self _ (avg_unit w.prob_actual hC).1).trans hMu⟩
  exact real_event parameters.1 hA hAL parameters.2.2.1 hg hY hc hM' hD hδ hmesh hint
    h₁ h₂ (w.payoff_bounds hnear h₁ h₂ hR).2 (w.payoff_bounds hnear h₁ h₂ hC).2 h8a h8b

end Local

section Initialization

/-- The lower inequality for the ceiling defining P suffices. -/
theorem mesh_bound {P D : ℝ} (hD : 0 ≤ D)
    (hP : (8206/1794-1794/8206)*(D+1)*10^18 ≤ P) :
    let δ := (8206/1794-1794/8206)/P
    0 ≤ δ ∧ δ*(D+1) ≤ 1/10^18 := by
  have hpos : 0 < P := by linarith only [hD, hP]
  constructor
  · exact div_nonneg (by norm_num) hpos.le
  · rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
    linarith only [hP]

/-- A law concentrated on histories with anchor feedback reproduces the
anchor exactly, independently of the label. -/
lemma anchor_prediction {I K : Type*} [Fintype I]
    {μ : I → ℝ} {a : K → ℝ} {u v : I → K → ℝ} (γ : ℝ) (τ : I → ℝ)
    (hμ : Prob μ) (h₀ : ∀ i, 0 < μ i → u i = a ∧ v i = a) :
    predRow μ a u v γ τ = a := by
  funext k
  have hi : mix μ (fun i => blendRow (τ i) (v i) (u i)) k = a k := by
    calc
      _ = ∑ i, μ i * a k := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rcases (hμ.1 i).eq_or_lt with he|hp
        · simp [← he]
        · obtain ⟨hu, hv⟩ := h₀ i hp
          simp only [blendRow, blend, hu, hv]
          ring
      _ = a k := by rw [← Finset.sum_mul, hμ.2, one_mul]
  change blend γ (a k) (mix μ (fun i => blendRow (τ i) (v i) (u i)) k) = _
  rw [hi]
  unfold blend
  ring

theorem root_exact {A b X Y M : ℝ}
    (hA : 0 ≤ A) (hAL : A ≤ 8206/1794) (hb : 0 ≤ b) (hbL : b ≤ 8206/1794)
    (hg : Y ≤ M) (hY : Y ≤ 1) :
    -1 ≤ (X-X)+A*(M-Y)-(1794/10000)*(1+A) ∧
    X+b*Y-X ≤ b*(1-1794/10000)-1794/10000+1 :=
  root_event parameters.1.1 parameters.2.1 hA hAL hb hbL hg hY

end Initialization

end

#print axioms real_event
#print axioms root_event
#print axioms parameters
#print axioms prediction_bounds
#print axioms tv_bounds
#print axioms gamma_unit
#print axioms gamma_lipschitz
#print axioms theta_unit
#print axioms theta_lipschitz
#print axioms Local.tv
#print axioms Local.freeze_event
#print axioms mesh_bound
#print axioms anchor_prediction
#print axioms root_exact

end Stitch.Freeze

