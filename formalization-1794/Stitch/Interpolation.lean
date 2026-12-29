import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Finset
namespace Stitch.Interpolation

/-!
Section 4 of dynamic.md. The proof is local to a nested triple of triangles.
The hypotheses are a fixed point and the grid levels occupied by its
triangles' vertices. The proof derives total variation estimates and
both mixed-column inequalities (8) from these local data.
-/

noncomputable section

/-- A finite probability vector, also used for the three barycentric weights. -/
structure Prob (I : Type*) [Fintype I] where
  w : I → ℝ
  nonneg : ∀ i, 0 ≤ w i
  mass : ∑ i, w i = 1

variable {I J V : Type*} [Fintype I] [Fintype J] [Fintype V]

def mean (p : Prob I) (f : I → ℝ) : ℝ := ∑ i, p.w i * f i

theorem mean_mono (p : Prob I) {f g : I → ℝ} (h : ∀ i, f i ≤ g i) :
    mean p f ≤ mean p g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (p.nonneg i)

theorem mean_const (p : Prob I) (c : ℝ) : mean p (fun _ => c) = c := by
  unfold mean
  rw [← sum_mul, p.mass, one_mul]

theorem mean_bounds (p : Prob I) {f : I → ℝ} {a b : ℝ}
    (h : ∀ i, a ≤ f i ∧ f i ≤ b) : a ≤ mean p f ∧ mean p f ≤ b := by
  constructor
  · exact (mean_const p a).symm.le.trans (mean_mono p fun i => (h i).1)
  · exact (mean_mono p (g := fun _ => b) fun i => (h i).2).trans (mean_const p b).le

def mix (p : Prob V) (u : V → Prob I) : Prob I where
  w i := mean p fun v => (u v).w i
  nonneg i := sum_nonneg fun v _ => mul_nonneg (p.nonneg v) ((u v).nonneg i)
  mass := by
    unfold mean
    rw [sum_comm]
    simp only [← mul_sum, Prob.mass, mul_one]

theorem mean_mix (p : Prob V) (u : V → Prob I) (f : I → ℝ) :
    mean (mix p u) f = mean p (fun v => mean (u v) f) := by
  change ∑ i, (∑ v, p.w v * (u v).w i) * f i = _
  simp only [mean, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

def tv (p q : Prob I) : ℝ := (∑ i, |p.w i - q.w i|) / 2

/-- Centering the observable at 1/2 gives the factor 1/2 in TV. -/
theorem mean_tv (p q : Prob I) {f : I → ℝ} (h : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    |mean p f - mean q f| ≤ tv p q := by
  have center : mean p f - mean q f =
      ∑ i, (p.w i - q.w i) * (f i - 1/2) := by
    simp only [mean, sub_mul, mul_sub, sum_sub_distrib, ← sum_mul, Prob.mass]
    ring
  rw [center]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, |p.w i - q.w i| * (1/2) := by
      apply sum_le_sum
      intro i _
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      obtain ⟨hi, hj⟩ := h i
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    _ = tv p q := by rw [← sum_mul, tv]; ring

theorem tv_mix (p q : Prob V) (u : V → Prob I) : tv (mix p u) (mix q u) ≤ tv p q := by
  unfold tv
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc
    _ ≤ ∑ i, ∑ v, |p.w v - q.w v| * (u v).w i := by
      apply sum_le_sum
      intro i _
      change |(∑ v, p.w v * (u v).w i) - (∑ v, q.w v * (u v).w i)| ≤ _
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      apply sum_le_sum
      intro v _
      rw [← sub_mul, abs_mul, abs_of_nonneg ((u v).nonneg i)]
    _ = _ := by
      rw [sum_comm]
      simp only [← mul_sum, Prob.mass, mul_one]

/-- Coordinate closeness from the parallel subdivision suffices even for
arbitrary row predictions at the three vertices. -/
theorem tv_triangle (p q : Prob (Fin 3)) (u : Fin 3 → Prob I) {d : ℝ}
    (hd : 0 ≤ d) (h : ∀ k, |p.w k - q.w k| ≤ d) :
    tv (mix p u) (mix q u) ≤ 2*d := by
  refine (tv_mix p q u).trans ?_
  have H : (∑ k, |p.w k - q.w k|) ≤ ∑ _ : Fin 3, d :=
    sum_le_sum fun k _ => h k
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at H
  norm_num at H
  unfold tv
  linarith

/-- Expected payoff against a mixed comparison column. -/
def pay (A : I → J → ℝ) (p : Prob I) (e : Prob J) : ℝ :=
  mean p fun i => mean e (A i)

def UnitBox (A : I → J → ℝ) : Prop := ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1

theorem pay_tv {A : I → J → ℝ} (h : UnitBox A) (p q : Prob I) (e : Prob J) :
    |pay A p e - pay A q e| ≤ tv p q :=
  mean_tv p q fun i => mean_bounds e (h i)

variable [Nonempty J]

/-- The actual maximum over pure columns, M(p). -/
def best (C : I → J → ℝ) (p : Prob I) : ℝ :=
  univ.sup' univ_nonempty fun j => mean p fun i => C i j

theorem best_tv_le {C : I → J → ℝ} (h : UnitBox C) (p q : Prob I) :
    best C p ≤ best C q + tv p q := by
  apply sup'_le
  intro j hj
  have h₁ := (abs_le.mp (mean_tv p q (fun i => h i j))).2
  have h₂ : (mean q fun i => C i j) ≤ best C q :=
    le_sup' (fun k => mean q fun i => C i k) hj
  linarith only [h₁, h₂]

theorem best_tv {C : I → J → ℝ} (h : UnitBox C) (p q : Prob I) :
    |best C p - best C q| ≤ tv p q := by
  have ht : tv p q = tv q p := by
    unfold tv
    congr 1
    exact sum_congr rfl fun _ _ => abs_sub_comm _ _
  apply abs_le.mpr
  constructor
  · linarith only [ht, best_tv_le h q p]
  · linarith only [best_tv_le h p q]

/-- Slack in (1), with the right-hand side subtracted. -/
def slack (R C : I → J → ℝ) (r : ℝ) (p u : Prob I) (a : ℝ) (e : Prob J) : ℝ :=
  pay R u e - pay R p e + a * (best C p - pay C p e) - r * (1+a)

variable {R C : I → J → ℝ}

/-- Replace a vertex input q by the common input p before averaging. -/
theorem replace_input (hR : UnitBox R) (hC : UnitBox C) (r : ℝ)
    (p q u : Prob I) (e : Prob J) {a L t : ℝ}
    (ha : 0 ≤ a) (hL : a ≤ L) (ht : 0 ≤ t) (hpq : tv p q ≤ t) :
    slack R C r q u a e - (1+2*L)*t ≤ slack R C r p u a e := by
  have hr := (abs_le.mp (pay_tv hR p q e)).2.trans hpq
  have hc := (abs_le.mp (pay_tv hC p q e)).2.trans hpq
  have hm := (abs_le.mp (best_tv hC p q)).1
  have hgap : (best C q - pay C q e) - (best C p - pay C p e) ≤ 2*t := by
    linarith only [hc, hm, hpq]
  unfold slack
  linarith only [hr, mul_le_mul_of_nonneg_left hgap ha, mul_le_mul_of_nonneg_right hL ht]

/-- At fixed input row p the slack is affine jointly in feedback row and slope. -/
theorem slack_mix (R C : I → J → ℝ) (r : ℝ) (p : Prob I) (e : Prob J)
    (l : Prob V) (u : V → Prob I) (a : V → ℝ) :
    slack R C r p (mix l u) (mean l a) e =
      mean l (fun v => slack R C r p (u v) (a v) e) := by
  have hm : pay R (mix l u) e = mean l (fun v => pay R (u v) e) :=
    mean_mix l u (fun i => mean e (R i))
  unfold slack
  rw [hm]
  let c := -pay R p e - r
  let b := best C p - pay C p e - r
  calc
    _ = mean l (fun v => pay R (u v) e) + mean l a * b + mean l (fun _ => c) := by
      rw [mean_const]
      unfold b c
      ring
    _ = _ := by
      simp only [mean, sum_mul, ← sum_add_distrib]
      apply sum_congr rfl
      intro v _
      unfold b c
      ring

/-- The LP's strict inequality (1) can be supplied on pure columns alone. -/
def pureSlack (R C : I → J → ℝ) (r : ℝ) (p u : Prob I) (a : ℝ) (j : J) : ℝ :=
  (mean u fun i => R i j) - (mean p fun i => R i j) +
    a * (best C p - (mean p fun i => C i j)) - r * (1+a)

omit [Nonempty J] in
theorem pay_columns (X : I → J → ℝ) (p : Prob I) (e : Prob J) :
    pay X p e = mean e (fun j => mean p fun i => X i j) := by
  simp only [pay, mean, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  ring

theorem mixed_dual {r a : ℝ} {p u : Prob I}
    (h : ∀ j, 0 < pureSlack R C r p u a j) (e : Prob J) : 0 < slack R C r p u a e := by
  have haff : slack R C r p u a e = mean e (pureSlack R C r p u a) := by
    unfold slack
    rw [pay_columns R u e, pay_columns R p e, pay_columns C p e]
    let c := a * best C p - r*(1+a)
    calc
      _ = (mean e fun j => mean u fun i => R i j) -
          (mean e fun j => mean p fun i => R i j) -
          (mean e fun j => mean p fun i => C i j) * a + mean e (fun _ => c) := by
        rw [mean_const]
        unfold c
        ring
      _ = _ := by
        simp only [mean, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
        apply sum_congr rfl
        intro j _
        unfold pureSlack mean c
        ring
  rw [haff]
  apply sum_pos' (fun j _ => mul_nonneg (e.nonneg j) (h j).le)
  obtain ⟨j, hj, hj'⟩ := exists_ne_zero_of_sum_ne_zero
    (show ∑ j, e.w j ≠ 0 by rw [e.mass]; norm_num)
  exact ⟨j, hj, mul_pos (lt_of_le_of_ne (e.nonneg j) (Ne.symm hj')) (h j)⟩

/-- A local property of either orientation in a uniform barycentric grid.
For each coordinate, the three vertex values lie at two consecutive grid levels.
There is no requirement to identify which vertex takes the larger value. -/
def GridCell (d : ℝ) (coord : Fin 3 → Prob (Fin 3)) : Prop :=
  ∃ low : Fin 3 → ℕ, ∀ v k, (coord v).w k = (low k : ℝ)*d ∨
    (coord v).w k = ((low k : ℝ)+1)*d

theorem grid_near {d : ℝ} {coord : Fin 3 → Prob (Fin 3)} (hd : 0 ≤ d)
    (h : GridCell d coord) (l : Prob (Fin 3)) (v k : Fin 3) :
    |(mix l coord).w k - (coord v).w k| ≤ d := by
  obtain ⟨low, hlow⟩ := h
  have hband : ∀ w, (low k : ℝ)*d ≤ (coord w).w k ∧
      (coord w).w k ≤ (low k : ℝ)*d + d := by
    intro w
    rcases hlow w k with heq | heq <;> rw [heq] <;> constructor <;> linarith
  have hm : (low k : ℝ)*d ≤ (mix l coord).w k ∧
      (mix l coord).w k ≤ (low k : ℝ)*d+d :=
    mean_bounds l (f := fun w => (coord w).w k) hband
  apply abs_le.mpr
  constructor <;> linarith only [hm.1, hm.2, (hband v).1, (hband v).2]

/-- One layer of the algorithm. The inputs may differ at all vertices.
Only the *output* and slope are averaged after replacing each input. -/
theorem interpolate (hR : UnitBox R) (hC : UnitBox C) (r : ℝ) {q L t : ℝ}
    (hq : 0 ≤ q) (ht : 0 ≤ t) (p : Prob I) (l : Prob V)
    (pv u : V → Prob I) (a : V → ℝ)
    (hs : ∀ v, q ≤ a v ∧ a v ≤ L)
    (hnear : ∀ v, tv p (pv v) ≤ t)
    (hdual : ∀ v e, 0 < slack R C r (pv v) (u v) (a v) e) :
    (q ≤ mean l a ∧ mean l a ≤ L) ∧
    ∀ e, -((1+2*L)*t) ≤ slack R C r p (mix l u) (mean l a) e := by
  refine ⟨mean_bounds l hs, ?_⟩
  intro e
  rw [slack_mix, ← mean_const l (-((1+2*L)*t))]
  apply mean_mono
  intro v
  have ht' := replace_input hR hC r p (pv v) (u v) e
    (hq.trans (hs v).1) (hs v).2 ht (hnear v)
  linarith only [ht', hdual v e]

/-- Error paid by each layer when each barycentric coordinate changes by
at most d. In the paper d = 1/N. -/
def err (L d : ℝ) : ℝ := (1+2*L)*(2*d)

/-- Equation (8). The three barycentric vectors of the same point are
l₀, l₁, l₂, on the original, first and second triangles respectively.
The first test at vertex v uses its original coordinates cv v.
The second test at w uses first-triangle coordinates cw w.
The fixed-point equalities identify the two actual interpolated slopes. -/
theorem two_layers (hR : UnitBox R) (hC : UnitBox C) (r : ℝ)
    {q L d A b : ℝ} (hq : 0 ≤ q) (hd : 0 ≤ d)
    (l₀ l₁ l₂ : Prob (Fin 3)) (cv cw : Fin 3 → Prob (Fin 3))
    (p u u' : Fin 3 → Prob I) (a₁ b₂ : Fin 3 → ℝ)
    (ha : ∀ v, q ≤ a₁ v ∧ a₁ v ≤ L) (hb : ∀ w, q ≤ b₂ w ∧ b₂ w ≤ L)
    (h₁ : ∀ v k, |l₀.w k - (cv v).w k| ≤ d)
    (h₂ : ∀ w k, |l₁.w k - (cw w).w k| ≤ d)
    (dual₁ : ∀ v e, 0 < slack R C r (mix (cv v) p) (u v) (a₁ v) e)
    (dual₂ : ∀ w e, 0 < slack R C r (mix (cw w) u) (u' w) (b₂ w) e)
    (fixA : mean l₁ a₁ = A) (fixB : mean l₂ b₂ = b) :
    let ps := mix l₀ p
    let us := mix l₁ u
    let us' := mix l₂ u'
    (q ≤ A ∧ A ≤ L) ∧ (q ≤ b ∧ b ≤ L) ∧
    ∀ e, (r*(1+A) - err L d ≤ pay R us e - pay R ps e + A*(best C ps - pay C ps e)) ∧
         (r*(1+b) - err L d ≤ pay R us' e - pay R us e + b*(best C us - pay C us e)) := by
  dsimp only
  have ht : 0 ≤ 2*d := by linarith
  obtain ⟨s₁, t₁⟩ := interpolate hR hC r hq ht (mix l₀ p) l₁
    (fun v => mix (cv v) p) u a₁ ha (fun v => tv_triangle l₀ (cv v) p hd (h₁ v)) dual₁
  obtain ⟨s₂, t₂⟩ := interpolate hR hC r hq ht (mix l₁ u) l₂
    (fun w => mix (cw w) u) u' b₂ hb (fun w => tv_triangle l₁ (cw w) u hd (h₂ w)) dual₂
  rw [fixA] at s₁ t₁
  rw [fixB] at s₂ t₂
  refine ⟨s₁, s₂, fun e => ?_⟩
  unfold slack at t₁ t₂
  unfold err
  constructor
  · linarith only [t₁ e]
  · linarith only [t₂ e]

/-- The manuscript's strict numerical upper bound at N = 10^18. -/
theorem err_at_grid :
    err ((1 - (1794:ℝ)/10000) / (1794/10000)) (1 / 10^18) < 3 / 10^17 := by
  norm_num [err]

/-- Local statement at the paper's constants. Only tests at pure columns
and membership of the vertices in two consecutive levels of each barycentric
grid coordinate are used. The outer coordinates are computed from l₂.
A₀ and b₀ give the original triangle's label coordinates. The two
equalities impose that the interpolated slopes equal the coordinates of
the very same point. -/
theorem grid_fixed_point (hR : UnitBox R) (hC : UnitBox C)
    (l₂ : Prob (Fin 3)) (cv cw : Fin 3 → Prob (Fin 3))
    (p u u' : Fin 3 → Prob I) (a₁ b₂ A₀ b₀ : Fin 3 → ℝ)
    (hcv : GridCell (1 / 10^18) cv) (hcw : GridCell (1 / 10^18) cw)
    (ha : ∀ v, 1794/8206 ≤ a₁ v ∧ a₁ v ≤ 8206/1794)
    (hb : ∀ w, 1794/8206 ≤ b₂ w ∧ b₂ w ≤ 8206/1794)
    (dual₁ : ∀ v j, 0 < pureSlack R C (1794/10000) (mix (cv v) p) (u v) (a₁ v) j)
    (dual₂ : ∀ w j, 0 < pureSlack R C (1794/10000) (mix (cw w) u) (u' w) (b₂ w) j)
    (fixA : mean (mix l₂ cw) a₁ = mean (mix (mix l₂ cw) cv) A₀)
    (fixB : mean l₂ b₂ = mean (mix (mix l₂ cw) cv) b₀) :
    let l₁ := mix l₂ cw
    let l₀ := mix l₁ cv
    let A := mean l₀ A₀
    let b := mean l₀ b₀
    let ps := mix l₀ p
    let us := mix l₁ u
    let us' := mix l₂ u'
    let ε₀ := err (8206/1794) (1 / 10^18)
    ε₀ < 3 / 10^17 ∧
    (1794/8206 ≤ A ∧ A ≤ 8206/1794) ∧ (1794/8206 ≤ b ∧ b ≤ 8206/1794) ∧
    ∀ e, ((1794/10000)*(1+A) - ε₀ ≤
            pay R us e - pay R ps e + A*(best C ps - pay C ps e)) ∧
         ((1794/10000)*(1+b) - ε₀ ≤
            pay R us' e - pay R us e + b*(best C us - pay C us e)) := by
  have hd : (0:ℝ) ≤ 1 / 10^18 := by norm_num
  refine ⟨by norm_num [err], ?_⟩
  exact two_layers hR hC (1794/10000) (q := 1794/8206) (L := 8206/1794)
    (by norm_num) hd (mix (mix l₂ cw) cv) (mix l₂ cw) l₂ cv cw p u u' a₁ b₂ ha hb
    (grid_near hd hcv (mix l₂ cw)) (grid_near hd hcw l₂)
    (fun v => mixed_dual (dual₁ v)) (fun w => mixed_dual (dual₂ w)) fixA fixB

end

#print axioms two_layers
#print axioms err_at_grid
#print axioms grid_fixed_point

end Stitch.Interpolation

