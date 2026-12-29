import Stitch.Freeze
import Stitch.Static

/-!
# Real parameter boxes for the static certificate

Section 3 of static.md. The three tests in `Active` retain just the
branches used by `verify.cpp`. A retained branch is evaluated over the
entire box. Only its value at the chosen point must agree with γ.
-/
namespace Stitch.Axes
noncomputable section

/-- Knots at either endpoint are permitted, including at a singleton. -/
def NoCross (l h c : ℝ) : Prop := h ≤ c ∨ c ≤ l

def ThetaKnots (l h : ℝ) : Prop :=
  ∀ c ∈ ([22/100, 45/100, 65/100, 80/100, 90/100, 100/100, 115/100,
    140/100, 170/100, 200/100, 250/100, 350/100, 460/100] : List ℝ), NoCross l h c

/-- The constructor order agrees with the values of `clip` in `blossom`. -/
inductive Branch where
  | linear
  | low
  | high
  deriving DecidableEq, Repr

def raw (A b : ℝ) :=
  25/100 + 162/1000*(A-1) + 21/1000*(min b (18/10)-1)

def branchGamma (d : Branch) (A b : ℝ) : ℝ :=
  match d with
  | .linear => raw A b
  | .low => 16/100
  | .high => 405/1000

def mass (d : Branch) (A b : ℝ) := 1 - branchGamma d A b

def Active (d : Branch) (a₀ a₁ b₀ b₁ : ℝ) : Prop :=
  match d with
  | .linear => raw a₀ b₀ ≤ 405/1000 ∧ 16/100 ≤ raw a₁ b₁
  | .low => raw a₀ b₀ ≤ 16/100
  | .high => 405/1000 ≤ raw a₁ b₁

lemma raw_mono {a A b B : ℝ} (ha : a ≤ A) (hb : b ≤ B) : raw a b ≤ raw A B := by
  unfold raw
  linarith only [ha, min_le_min hb (le_refl (18/10 : ℝ))]

/-- The corner tests retain a branch agreeing with the clipped function.
At a clipping threshold either adjacent formula gives the same value. -/
theorem branch_cover {a₀ a₁ b₀ b₁ A b : ℝ}
    (alo : a₀ ≤ A) (ahi : A ≤ a₁) (blo : b₀ ≤ b) (bhi : b ≤ b₁) :
    ∃ d, Active d a₀ a₁ b₀ b₁ ∧ branchGamma d A b = Freeze.gamma A b := by
  have hl := raw_mono alo blo
  have hh := raw_mono ahi bhi
  have clip_eq : Freeze.gamma A b = max (16/100) (min (405/1000) (raw A b)) := rfl
  rw [clip_eq]
  rcases le_total (raw A b) (16/100) with h | h
  · exact ⟨.low, hl.trans h, (max_eq_left ((min_le_right _ _).trans h)).symm⟩
  rcases le_total (raw A b) (405/1000) with k | k
  · refine ⟨.linear, ⟨hl.trans k, h.trans hh⟩, ?_⟩
    rw [min_eq_right k, max_eq_right h]
    rfl
  · refine ⟨.high, k.trans hh, ?_⟩
    rw [min_eq_left k, max_eq_right (by norm_num : (16/100 : ℝ) ≤ 405/1000)]
    rfl

/-- Even the extension of the linear branch outside its clipping interval
has mass in [0,1] throughout the verification domain. -/
theorem mass_unit (d : Branch) {A b : ℝ}
    (hlo : 218/1000 ≤ A) (hhi : A ≤ 46/10) (hb : 218/1000 ≤ b) :
    Static.I (mass d A b) := by
  cases d with
  | low | high => norm_num [Static.I, mass, branchGamma]
  | linear =>
    have hm : 218/1000 ≤ min b (18/10) := le_min hb (by norm_num)
    simp only [Static.I, mass, branchGamma, raw]
    constructor <;> linarith only [hlo, hhi, hm, min_le_right b (18/10)]

/-- This also works when both ends are equal. -/
theorem coordinate {l z h : ℝ} (hl : l ≤ z) (hh : z ≤ h) :
    ∃ t, Static.I t ∧ z = (1-t)*l + t*h := by
  rcases (hl.trans hh).eq_or_lt with he | hp
  · refine ⟨0, by norm_num [Static.I], ?_⟩
    linarith only [hl, hh, he]
  · have hd := sub_pos.mpr hp
    refine ⟨(z-l)/(h-l), ⟨div_nonneg (sub_nonneg.mpr hl) hd.le,
      (div_le_one hd).mpr (by linarith only [hh])⟩, ?_⟩
    calc
      z = l + (z-l)/(h-l)*(h-l) := by rw [div_mul_cancel₀ _ hd.ne']; ring
      _ = _ := by ring

private lemma min_interp {l z h t c : ℝ} (hl : l ≤ z) (hh : z ≤ h)
    (hz : z = (1-t)*l + t*h) (hc : NoCross l h c) :
    min z c = (1-t)*min l c + t*min h c := by
  rcases hc with hi | lo
  · rwa [min_eq_left (hh.trans hi), min_eq_left (hl.trans (hh.trans hi)), min_eq_left hi]
  · rw [min_eq_right (lo.trans hl), min_eq_right lo, min_eq_right (lo.trans (hl.trans hh))]
    ring

theorem mass_first (d : Branch) {a₀ a₁ A t : ℝ}
    (ha : A = (1-t)*a₀ + t*a₁) (s : ℝ) :
    mass d A s = (1-t)*mass d a₀ s + t*mass d a₁ s := by
  rw [ha]
  cases d <;> simp only [mass, branchGamma, raw] <;> ring

theorem mass_second (d : Branch) (A : ℝ) {b₀ b₁ b u : ℝ}
    (blo : b₀ ≤ b) (bhi : b ≤ b₁)
    (hb : b = (1-u)*b₀ + u*b₁) (hcap : NoCross b₀ b₁ (18/10)) :
    mass d A b = (1-u)*mass d A b₀ + u*mass d A b₁ := by
  cases d <;> simp only [mass, branchGamma, raw, min_interp blo bhi hb hcap] <;> ring

/-- On the domain the lower clip in the factor never takes effect. -/
theorem factor_eq {A : ℝ} (hlo : 218/1000 ≤ A) :
    Freeze.factor A = min (A+1/20) (13/10) := by
  unfold Freeze.factor Freeze.clip
  rw [show 1 + A - 95/100 = A+1/20 by ring,
    max_eq_right (le_min (by norm_num) (by linarith only [hlo])), min_comm]

theorem factor_interp {a₀ a₁ A t : ℝ} (alo : a₀ ≤ A) (ahi : A ≤ a₁)
    (ha : A = (1-t)*a₀ + t*a₁)
    (hmin : 218/1000 ≤ a₀) (hfact : NoCross a₀ a₁ (125/100)) :
    Freeze.factor A = (1-t)*Freeze.factor a₀ + t*Freeze.factor a₁ := by
  rw [factor_eq (hmin.trans alo), factor_eq hmin, factor_eq ((hmin.trans alo).trans ahi)]
  refine min_interp (by linarith only [alo]) (by linarith only [ahi]) ?_ ?_
  · rw [ha]
    ring
  · rcases hfact with hl | hh
    · left; linarith only [hl]
    · right; linarith only [hh]

/-- A tail of the interpolation table, with all remaining right endpoints.
The left endpoint is handled by the preceding segment's clamp. -/
private def TailInterp {x y : ℝ} (l h b u : ℝ) (T : Freeze.Table x y) (xs : List ℝ) : Prop :=
  (∀ c ∈ xs, NoCross l h c) →
    T.val b = (1-u)*T.val l + u*T.val h

private lemma tail_flat {x y l h b u : ℝ} (hy : 0 ≤ y) :
    TailInterp l h b u (Freeze.Table.flat x y hy) [] := by
  intro _
  simp only [Freeze.Table.flat]
  ring

/-- On the left of x' the tail is evaluated at a single knot. On the right
the extra linear term vanishes and the tail gives the interpolation. -/
private lemma tail_prepend {x y x' y' l h b u : ℝ} {xs : List ℝ}
    {seg : x < x' ∧ 0 ≤ (y-y')/(x'-x) ∧ (y-y')/(x'-x) ≤ 325/1000}
    {T : Freeze.Table x' y'}
    (hl : l ≤ b) (hh : b ≤ h) (hb : b = (1-u)*l + u*h)
    (ht : TailInterp l h b u T xs) :
    TailInterp l h b u (Freeze.Table.prepend x y seg T) (x' :: xs) := by
  intro hk
  rcases hk x' List.mem_cons_self with hi | lo
  · simp only [Freeze.Table.prepend, max_eq_right hi, min_eq_left hi,
      max_eq_right (hh.trans hi), min_eq_left (hh.trans hi),
      max_eq_right (hl.trans (hh.trans hi)), min_eq_left (hl.trans (hh.trans hi))]
    rw [hb]
    ring
  · simp only [Freeze.Table.prepend, max_eq_left lo, min_eq_right lo,
      max_eq_left (lo.trans hl), min_eq_right (lo.trans hl),
      max_eq_left (lo.trans (hl.trans hh)), min_eq_right (lo.trans (hl.trans hh)),
      sub_self, mul_zero, add_zero]
    exact ht (fun c hc => hk c (List.mem_cons_of_mem _ hc))

private lemma table_interp {l h b u : ℝ}
    (hl : l ≤ b) (hh : b ≤ h) (hb : b = (1-u)*l + u*h) :
    TailInterp l h b u Freeze.thetaTable
      [45/100, 65/100, 80/100, 90/100, 100/100, 115/100,
       140/100, 170/100, 200/100, 250/100, 350/100, 460/100] := by
  unfold Freeze.thetaTable
  repeat' apply tail_prepend hl hh hb
  apply tail_flat

/-- The first plateau is implemented by the outer maximum in baseTheta. -/
theorem baseTheta_interp {b₀ b₁ b u : ℝ} (blo : b₀ ≤ b) (bhi : b ≤ b₁)
    (hb : b = (1-u)*b₀ + u*b₁) (hk : ThetaKnots b₀ b₁) :
    Freeze.baseTheta b = (1-u)*Freeze.baseTheta b₀ + u*Freeze.baseTheta b₁ := by
  unfold Freeze.baseTheta
  rcases hk (22/100) List.mem_cons_self with hi | lo
  · rw [max_eq_right (bhi.trans hi), max_eq_right (blo.trans (bhi.trans hi)),
      max_eq_right hi]
    ring
  · rw [max_eq_left (lo.trans blo), max_eq_left lo, max_eq_left (lo.trans (blo.trans bhi))]
    exact table_interp blo bhi hb (fun c hc => hk c (List.mem_cons_of_mem _ hc))

/-- Select the branch and both barycentric coordinates. The remaining
conjuncts have exactly the types consumed by Static.blossom_certificate. -/
theorem cover {a₀ a₁ b₀ b₁ A b : ℝ}
    (alo : a₀ ≤ A) (ahi : A ≤ a₁) (blo : b₀ ≤ b) (bhi : b ≤ b₁)
    (hmin : 218/1000 ≤ a₀) (hfact : NoCross a₀ a₁ (125/100))
    (hcap : NoCross b₀ b₁ (18/10)) (hk : ThetaKnots b₀ b₁) :
    ∃ d, Active d a₀ a₁ b₀ b₁ ∧ mass d A b = 1 - Freeze.gamma A b ∧
      ∃ t u, Static.I t ∧ Static.I u ∧
        A = (1-t)*a₀ + t*a₁ ∧
        (∀ s, mass d A s = (1-t)*mass d a₀ s + t*mass d a₁ s) ∧
        mass d A b = (1-u)*mass d A b₀ + u*mass d A b₁ ∧
        Freeze.factor A = (1-t)*Freeze.factor a₀ + t*Freeze.factor a₁ ∧
        Freeze.baseTheta b = (1-u)*Freeze.baseTheta b₀ + u*Freeze.baseTheta b₁ := by
  obtain ⟨d, hd, he⟩ := branch_cover alo ahi blo bhi
  obtain ⟨t, ht, ha⟩ := coordinate alo ahi
  obtain ⟨u, hu, hb⟩ := coordinate blo bhi
  exact ⟨d, hd, congrArg (fun γ : ℝ => 1-γ) he, t, u, ht, hu, ha,
    mass_first d ha, mass_second d A blo bhi hb hcap,
    factor_interp alo ahi ha hmin hfact, baseTheta_interp blo bhi hb hk⟩

#print axioms branch_cover
#print axioms mass_unit
#print axioms factor_eq
#print axioms baseTheta_interp
#print axioms cover

end
end Stitch.Axes
