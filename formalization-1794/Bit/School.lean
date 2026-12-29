import Bit.Width

/-!
Scalar and scan charges in the rational formula model. An exponent `n`
bounds each unsigned magnitude by `2^n`, inclusively. The pair tariff
allows for signs, cross-products and reduction of the result. It is a
cost model for rational primitives. Machine implementation costs
are outside its scope.
-/

noncomputable section
namespace Stitch.Bit

open Finset

variable {n m : ℕ} {x y : ℝ}

/-- The least feasible exponent. The fallback is never needed on a
rational run, where a fitting representation is always available. -/
def width (x : ℝ) : ℕ := by
  classical
  exact if h : ∃ k, Fits k x then Nat.find h else 0

theorem Fits.width_le (h : Fits n x) : width x ≤ n := by
  classical
  unfold width
  rw [dif_pos (show ∃ k, Fits k x from ⟨n,h⟩)]
  exact Nat.find_min' _ h

theorem Fits.at_width (h : Fits n x) : Fits (width x) x := by
  classical
  unfold width
  rw [dif_pos (show ∃ k, Fits k x from ⟨n,h⟩)]
  exact Nat.find_spec (show ∃ k, Fits k x from ⟨n,h⟩)

def pairTicks (x y : ℝ) : ℕ := 100 * (width x + width y + 4)^3

theorem pairTicks_le (h : Fits n x) (g : Fits n y) :
    pairTicks x y ≤ 100*(2*n+4)^3 := by
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  have := h.width_le
  have := g.width_le
  omega

variable {I : Type} [Fintype I]

/-- The order is fixed for each index type, independently of all inputs. -/
def before (i : I) : Finset I :=
  univ.filter (fun j => Fintype.equivFin I j < Fintype.equivFin I i)

/-- Charge exactly one addition per term, starting from zero. -/
def sumTicks (f : I → ℝ) : ℕ :=
  ∑ i, pairTicks (∑ j ∈ before i, f j) (f i)

private theorem widthRoom (n m : ℕ) : n ≤ (m+1)*(n+2) := by
  rw [Nat.succ_mul]
  omega

private theorem sum_charges {charges : I → ℕ} {k : ℕ} (hc : Fintype.card I ≤ m)
    (h : ∀ i, charges i ≤ k) : ∑ i, charges i ≤ (m+1)*k := by
  refine (sum_le_sum (s := univ) (fun i _ => h i)).trans ?_
  rw [sum_const, card_univ, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (by omega)

theorem sumTicks_le {f : I → ℝ} (hc : Fintype.card I ≤ m) (h : ∀ i, Fits n (f i)) :
    sumTicks f ≤ (m+1)*(100*(2*((m+1)*(n+2))+4)^3) := by
  unfold sumTicks
  apply sum_charges hc
  intro i
  have hi : (before i).card ≤ m := (card_le_univ _).trans hc
  exact pairTicks_le ((fits_partial_sum (before i) h).up (Nat.mul_le_mul_right _ (by omega)))
    ((h i).up (widthRoom n m))

variable [Nonempty I]

/-- Initialize the running maximum with a fixed input, so the first
comparison has a defined left operand even for negative vectors. -/
def candidates (i : I) : Finset I := by
  classical
  exact insert (Classical.arbitrary I) (before i)

theorem has_leader (f : I → ℝ) (i : I) :
    ∃ j ∈ candidates i, ∀ k ∈ candidates i, f k ≤ f j := by
  classical
  apply exists_max_image
  exact ⟨Classical.arbitrary I, by simp [candidates]⟩

def maxTicks (f : I → ℝ) : ℕ :=
  ∑ i, pairTicks (f (has_leader f i).choose) (f i)

theorem maxTicks_le {f : I → ℝ} (hc : Fintype.card I ≤ m) (h : ∀ i, Fits n (f i)) :
    maxTicks f ≤ (m+1)*(100*(2*((m+1)*(n+2))+4)^3) := by
  unfold maxTicks
  apply sum_charges hc
  intro i
  exact pairTicks_le ((h _).up (widthRoom n m)) ((h i).up (widthRoom n m))

#print axioms sumTicks_le
#print axioms maxTicks_le
end Stitch.Bit
end
