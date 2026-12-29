import Stitch.Windows
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Matching the discrete history expansion with (3) in dynamic.md, §6

All indices start at zero. Fix one comparison slot (ι = 1 for j, ι = 0
for d). The two slots use separate ω and payoff signals. The current
positive column term has already been assigned to slot j, using the
total normalization of the two densities. Only the non-anchor terms
after the maximum-index replacement are considered here.
-/

noncomputable section
namespace Stitch.Matching
open Finset Stitch.Windows

/-- Values of G, t and H at the left endpoint of cell i. -/
def G (ω : ℕ → ℝ) (i : ℕ) : ℝ := ∑ k ∈ range i, ω k
def time (K i : ℕ) : ℝ := (i : ℝ) / K
def H (K : ℕ) (θ : ℕ → ℝ) (i : ℕ) : ℝ := (∑ k ∈ range i, θ k) / K

/-- The two negative terms for one signal after collecting by the larger
index. Their common factor −m/K (and A for the column) is outside. -/
def grouped (ω θ X D : ℕ → ℝ) (i : ℕ) : ℝ :=
  (ω i * ((i : ℝ) + 1) + G ω i) * X i +
    (ω i * (∑ k ∈ range (i + 1), θ k) + θ i * G ω i) * D i

theorem regroup_signal (K : ℕ) (ω θ X D : ℕ → ℝ) :
    (∑ k ∈ range K, ∑ i ∈ range K,
      ω k * (X (max k i) + θ i * D (max k i))) =
      ∑ i ∈ range K, grouped ω θ X D i := by
  simp only [mul_add, ← mul_assoc, sum_add_distrib]
  rw [regroup_unmixed, regroup_max]
  simp only [grouped, G, sum_add_distrib]

/-- Non-anchor terms for a single slot. The coefficient θ uses the *inner*
index even when the larger of the two indices is the outer index. -/
def afterMax (K : ℕ) (A m ι : ℝ) (ω θ X Y D U : ℕ → ℝ) : ℝ :=
  (∑ k ∈ range K, ω k * X k) +
    A * m * ι / K * (∑ i ∈ range K, (Y i + θ i * U i)) -
    m / K * (∑ k ∈ range K, ∑ i ∈ range K,
      ω k * ((X (max k i) + θ i * D (max k i)) +
        A * (Y (max k i) + θ i * U (max k i))))

/-- Integral of (3) expressed using the endpoint differences of G, tG, HG. -/
def endpoints (A m ι X Y D U a b Ga Gb Ha Hb : ℝ) : ℝ :=
  ((Gb - Ga) - m * (b * Gb - a * Ga)) * X +
    A * m * (ι * (b - a) - (b * Gb - a * Ga)) * Y -
    m * (Hb * Gb - Ha * Ga) * D +
    A * m * (ι * (Hb - Ha) - (Hb * Gb - Ha * Ga)) * U

def cell (K : ℕ) (A m ι : ℝ) (ω θ X Y D U : ℕ → ℝ) (i : ℕ) : ℝ :=
  endpoints A m ι (X i) (Y i) (D i) (U i)
    (time K i) (time K (i+1)) (G ω i) (G ω (i+1)) (H K θ i) (H K θ (i+1))

theorem cell_identity (K : ℕ) (A m ι : ℝ) (ω θ X Y D U : ℕ → ℝ) (i : ℕ) :
    ω i * X i + A * m * ι / K * (Y i + θ i * U i) -
      m / K * (grouped ω θ X D i + A * grouped ω θ Y U i) =
      cell K A m ι ω θ X Y D U i := by
  simp only [cell, endpoints, grouped, G, H, time, sum_range_succ, Nat.cast_succ]
  ring

/-- Exact identity including the whole diagonal. No regularity or
nonnegativity assumption is necessary for the finite algebra. -/
theorem matching (K : ℕ) (A m ι : ℝ) (ω θ X Y D U : ℕ → ℝ) :
    afterMax K A m ι ω θ X Y D U =
      ∑ i ∈ range K, cell K A m ι ω θ X Y D U i := by
  have split (k i : ℕ) :
      ω k * ((X (max k i) + θ i * D (max k i)) +
        A * (Y (max k i) + θ i * U (max k i))) =
      ω k * (X (max k i) + θ i * D (max k i)) +
        A * (ω k * (Y (max k i) + θ i * U (max k i))) := by ring
  simp only [afterMax, split, sum_add_distrib, ← mul_sum (a := A)]
  rw [regroup_signal, regroup_signal]
  simp only [← cell_identity, sum_sub_distrib, sum_add_distrib, ← mul_sum]

#print axioms cell_identity
#print axioms matching

section Signals
variable {S : Type*} [Fintype S] (Q : S → S → ℝ)

def blend (θ : ℝ) (f f' : S → ℝ) (s : S) : ℝ := f s + θ * (f' s - f s)

theorem run_blend (θ : ℝ) (f f' : S → ℝ) (n : ℕ) (s : S) :
    run Q (blend θ f f') n s =
      run Q f n s + θ * (run Q f' n s - run Q f n s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [run, ih, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl (fun v _ => by ring)

theorem window_blend (θ : ℝ) (f f' : S → ℝ) (n : ℕ) (s : S) :
    window Q n (blend θ f f') s =
      window Q n f s + θ * (window Q n f' s - window Q n f s) := by
  simp only [window, avg, run_blend, sum_add_distrib, ← mul_sum, sum_sub_distrib]
  ring

def signal (B : ℕ) (s : S) (f : S → ℝ) (i : ℕ) : ℝ :=
  window Q (len B i) f s

/-- Applied directly to the unaveraged row and column payoff functions
x, x', y, y'. No assumption on the entries of Q is needed for linearity. -/
theorem window_matching (K B : ℕ) (s : S) (A m ι : ℝ) (ω θ : ℕ → ℝ)
    (x y x' y' : S → ℝ) :
    (∑ k ∈ range K, ω k * window Q (len B k) x s) +
      A * m * ι / K * (∑ i ∈ range K, window Q (len B i) (blend (θ i) y y') s) -
      m / K * (∑ k ∈ range K, ∑ i ∈ range K,
        ω k * (window Q (len B (max k i)) (blend (θ i) x x') s +
          A * window Q (len B (max k i)) (blend (θ i) y y') s)) =
    ∑ i ∈ range K, cell K A m ι ω θ (signal Q B s x) (signal Q B s y)
      (signal Q B s x' - signal Q B s x) (signal Q B s y' - signal Q B s y) i := by
  rw [← matching]
  simp only [afterMax, Pi.sub_apply, signal, window_blend]

#print axioms window_matching
end Signals

/-! ## The integral on one cell -/
open MeasureTheory

/-- Equation (3) at a point. Here p is G(t), h is H(t) and v is ϑ(t). -/
def F (A m ι X Y D U t g p v h : ℝ) : ℝ :=
  ((1 - m * t) * g - m * p) * X +
    A * m * (ι - p - t * g) * Y -
    m * (v * p + g * h) * D +
    A * m * (v * (ι - p) - g * h) * U

def primitive (A m ι X Y D U : ℝ) (p h : ℝ → ℝ) (t : ℝ) : ℝ :=
  (p t - m * (t * p t)) * X +
    A * m * (ι * t - t * p t) * Y -
    m * (h t * p t) * D +
    A * m * (ι * h t - h t * p t) * U

theorem primitive_deriv (A m ι X Y D U : ℝ) {p h : ℝ → ℝ} {t g v : ℝ}
    (hp : HasDerivAt p g t) (hh : HasDerivAt h v t) :
    HasDerivAt (primitive A m ι X Y D U p h) (F A m ι X Y D U t g (p t) v (h t)) t := by
  have ht : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id' _
  have htg := ht.mul hp
  have hhg := hh.mul hp
  have hx := (hp.sub (htg.const_mul m)).mul_const X
  have hy := (((ht.const_mul ι).sub htg).const_mul (A * m)).mul_const Y
  have hd := (hhg.const_mul m).mul_const D
  have hu := (((hh.const_mul ι).sub hhg).const_mul (A * m)).mul_const U
  convert ((hx.add hy).sub hd).add hu using 1 <;> try rfl
  unfold F
  ring

/-- The fundamental theorem uses only derivatives on the open interval.
This accommodates density jumps at cell boundaries. -/
theorem integral_endpoints (A m ι X Y D U : ℝ) {a b : ℝ} (hab : a ≤ b)
    {g p v h : ℝ → ℝ} (hp : ContinuousOn p (Set.Icc a b)) (hh : ContinuousOn h (Set.Icc a b))
    (hgp : ∀ t ∈ Set.Ioo a b, HasDerivAt p (g t) t)
    (hvh : ∀ t ∈ Set.Ioo a b, HasDerivAt h (v t) t)
    (hint : IntervalIntegrable (fun t => F A m ι X Y D U t (g t) (p t) (v t) (h t))
      volume a b) :
    (∫ t in a..b, F A m ι X Y D U t (g t) (p t) (v t) (h t)) =
      endpoints A m ι X Y D U a b (p a) (p b) (h a) (h b) := by
  have hc : ContinuousOn (primitive A m ι X Y D U p h) (Set.Icc a b) := by
    unfold primitive
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc
    (fun t ht => primitive_deriv _ _ _ _ _ _ _ (hgp t ht) (hvh t ht)) hint]
  unfold primitive endpoints
  ring

#print axioms integral_endpoints


/-! ## Linking actual integrals to the finite sum

For each i use a continuous extension of the density restricted to the
interior of that cell. Adjacent extensions can disagree at the boundary.
Affine pieces in particular admit such extensions. -/

def mass (K : ℕ) (g : ℕ → ℝ → ℝ) (i : ℕ) : ℝ :=
  ∫ t in time K i..time K (i+1), g i t

def localG (K : ℕ) (g : ℕ → ℝ → ℝ) (i : ℕ) (t : ℝ) : ℝ :=
  G (mass K g) i + ∫ s in time K i..t, g i s

def localH (K : ℕ) (θ : ℕ → ℝ) (i : ℕ) (t : ℝ) : ℝ :=
  H K θ i + θ i * (t - time K i)

def integrand (K : ℕ) (A m ι : ℝ) (g : ℕ → ℝ → ℝ)
    (θ X Y D U : ℕ → ℝ) (i : ℕ) (t : ℝ) : ℝ :=
  F A m ι (X i) (Y i) (D i) (U i) t (g i t) (localG K g i t) (θ i) (localH K θ i t)

theorem localG_deriv (K : ℕ) {g : ℕ → ℝ → ℝ} {i : ℕ} (hg : Continuous (g i)) (t : ℝ) :
    HasDerivAt (localG K g i) (g i t) t :=
  (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable (time K i) t)
    hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt).const_add _

theorem localH_deriv (K : ℕ) (θ : ℕ → ℝ) (i : ℕ) (t : ℝ) :
    HasDerivAt (localH K θ i) (θ i) t := by
  simpa only [mul_one] using!
    ((((hasDerivAt_id' t).sub_const (time K i)).const_mul (θ i)).const_add (H K θ i))

theorem localG_right (K : ℕ) (g : ℕ → ℝ → ℝ) (i : ℕ) :
    localG K g i (time K (i+1)) = G (mass K g) (i+1) := by
  rw [G, sum_range_succ]
  rfl

theorem localH_right (K : ℕ) (θ : ℕ → ℝ) (i : ℕ) :
    localH K θ i (time K (i+1)) = H K θ (i+1) := by
  simp only [localH, time, H, sum_range_succ, Nat.cast_succ]
  ring

theorem continuous_integrand (K : ℕ) (A m ι : ℝ) {g : ℕ → ℝ → ℝ}
    (θ X Y D U : ℕ → ℝ) {i : ℕ} (hg : Continuous (g i)) :
    Continuous (integrand K A m ι g θ X Y D U i) := by
  have hp : Continuous (localG K g i) :=
    continuous_iff_continuousAt.mpr (fun t => (localG_deriv K hg t).continuousAt)
  have hh : Continuous (localH K θ i) :=
    continuous_iff_continuousAt.mpr (fun t => (localH_deriv K θ i t).continuousAt)
  unfold integrand F
  fun_prop

theorem integral_cell (K : ℕ) (A m ι : ℝ) {g : ℕ → ℝ → ℝ}
    (θ X Y D U : ℕ → ℝ) {i : ℕ} (hg : Continuous (g i)) :
    (∫ t in time K i..time K (i+1), integrand K A m ι g θ X Y D U i t) =
    cell K A m ι (mass K g) θ X Y D U i := by
  have hp : Continuous (localG K g i) :=
    continuous_iff_continuousAt.mpr (fun t => (localG_deriv K hg t).continuousAt)
  have hh : Continuous (localH K θ i) :=
    continuous_iff_continuousAt.mpr (fun t => (localH_deriv K θ i t).continuousAt)
  have hc := continuous_integrand K A m ι θ X Y D U hg
  have hab : time K i ≤ time K (i+1) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ i)) (Nat.cast_nonneg _)
  unfold integrand cell
  rw [integral_endpoints _ _ _ _ _ _ _ hab hp.continuousOn hh.continuousOn
    (fun t _ => localG_deriv K hg t) (fun t _ => localH_deriv K θ i t)
    (hc.intervalIntegrable _ _), localG_right, localH_right]
  simp [localG, localH]

/-- Every cell can have its own density and four independent payoff values.
The equality is with actual interval integrals, including both differences
X'−X and Y'−Y. -/
theorem matching_integral (K : ℕ) (A m ι : ℝ) {g : ℕ → ℝ → ℝ}
    (θ X Y D U : ℕ → ℝ) (hg : ∀ i < K, Continuous (g i)) :
    afterMax K A m ι (mass K g) θ X Y D U =
    ∑ i ∈ range K, ∫ t in time K i..time K (i+1), integrand K A m ι g θ X Y D U i t := by
  rw [matching]
  exact sum_congr rfl fun i hi =>
    (integral_cell K A m ι θ X Y D U (hg i (mem_range.mp hi))).symm

#print axioms integral_cell
#print axioms matching_integral

