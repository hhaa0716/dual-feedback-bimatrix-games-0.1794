import Stitch.Endgame

/-! Equation (5) for cellwise constant payoff paths implies the discrete
certificate required in Endgame. The two densities are chosen jointly
before the payoff path and may jump between consecutive cells. -/

noncomputable section
namespace Stitch.Density
open Finset Static Endgame

/-- A continuous extension of each piece, nonnegative on its own cell. -/
def Admissible (K : ℕ) (f : ℕ → ℝ → ℝ) : Prop :=
  ∀ i ∈ range K, Continuous (f i) ∧
    ∀ t ∈ Set.Icc (Matching.time K i) (Matching.time K (i+1)), 0 ≤ f i t

/-- The sum of the interval integrals of (3) for one comparison slot. -/
def integrated (K : ℕ) (a b ι : ℝ) (f : ℕ → ℝ → ℝ) (X Y X' Y' : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range K, ∫ t in Matching.time K i..Matching.time K (i+1),
    Matching.integrand K a (mixMass a b) ι f (mixAt K a b) X Y (X'-X) (Y'-Y) i t

/-- Only the joint mass is fixed. The slack and the feasibility rows
are those used for the averaged payoffs in Endgame. -/
def IntegralHyp (K : ℕ) : Prop :=
  ∀ a b z : ℝ, slope a → slope b → slope z → ∃ fj fd : ℕ → ℝ → ℝ,
    Admissible K fj ∧ Admissible K fd ∧
    mass K (Matching.mass K fj) + mass K (Matching.mass K fd) = 1 ∧
    ∀ p : ℕ → V8, (∀ i ∈ range K, InCube (p i) ∧ Feasible (pointRows b z) ρ (p i)) →
      a * g a b * cap z * mass K (Matching.mass K fd) +
      integrated K a b 1 fj (fun i => (p i).xj) (fun i => (p i).yj)
        (fun i => (p i).xj') (fun i => (p i).yj') +
      integrated K a b 0 fd (fun i => (p i).xd) (fun i => (p i).yd)
        (fun i => (p i).xd') (fun i => (p i).yd') -
      r * (1 + g a b + a) ≤ -(1/10^6) + 1000*ρ

theorem mass_nonneg {K : ℕ} {f : ℕ → ℝ → ℝ} (hf : Admissible K f) :
    ∀ i ∈ range K, 0 ≤ Matching.mass K f i := by
  intro i hi
  have hab : Matching.time K i ≤ Matching.time K (i+1) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ i)) (Nat.cast_nonneg _)
  exact intervalIntegral.integral_nonneg hab (hf i hi).2

theorem contribution_eq {K : ℕ} {f : ℕ → ℝ → ℝ} (hf : Admissible K f)
    (a b ι : ℝ) (X Y X' Y' : ℕ → ℝ) :
    contribution K a b ι (Matching.mass K f) X Y X' Y' =
      integrated K a b ι f X Y X' Y' := by
  unfold contribution integrated
  rw [← Matching.matching]
  exact Matching.matching_integral _ _ _ _ _ _ _ _ _ (fun i hi => (hf i (mem_range.mpr hi)).1)

theorem discrete {K : ℕ} (h : IntegralHyp K) : Endgame.StaticHyp K := by
  intro a b z ha hb hz
  obtain ⟨fj, fd, hj, hd, hn, hbound⟩ := h a b z ha hb hz
  refine ⟨Matching.mass K fj, Matching.mass K fd, mass_nonneg hj, mass_nonneg hd, hn, ?_⟩
  intro p hp
  rw [contribution_eq hj, contribution_eq hd]
  exact hbound p hp

#print axioms mass_nonneg
#print axioms contribution_eq
#print axioms discrete
end Stitch.Density
