import Bit.Budget

/-!
Aggregate every coordinate of both output vectors. A coordinate whose
least exponent is w has a representation with a numerator of at most
w+1 magnitude bits, one sign bit, and a denominator of at most w+1 bits.
We charge two fields of w+2 bits for writing this representation.
-/

noncomputable section
namespace Stitch.Bit

variable {X I J : Type} [Fintype I] [Fintype J]

def writeTicks (x : ℝ) : ℕ := 2 * width x + 4

def pairP (p : Polynomial ℕ) (d : ℕ) : Polynomial ℕ :=
  Polynomial.X * (3*P p d + 4)

theorem pairP_eval (p : Polynomial ℕ) (d n : ℕ) :
    (pairP p d).eval n = n*(3*(P p d).eval n+4) := by
  simp [pairP]

/-- Fix one family of formula evaluations before quantifying over input.
These are the same coordinates which appear in the payoff theorem. -/
def ChargedPair (M : Model X) (C : Contract M.S)
    (x : X → Game.Dist I) (y : X → Game.Dist J) (b : ℕ) : Prop :=
  ∃ (s : I → X → ℕ) (t : J → X → ℕ),
    (∀ i, Runs M C (fun z => (x z).w i) (s i)) ∧
    (∀ j, Runs M C (fun z => (y z).w j) (t j)) ∧
    ∀ z,
      (∀ i, Fits b ((x z).w i)) ∧ (∀ j, Fits b ((y z).w j)) ∧
      (∑ i, (s i z + writeTicks ((x z).w i))) +
        (∑ j, (t j z + writeTicks ((y z).w j))) ≤ b

private theorem write_bound {w : ℕ} {x : Game.Dist I} {t : I → ℕ}
    (h : ∀ i, Fits w (x.w i) ∧ t i ≤ w) :
    (∑ i, (t i + writeTicks (x.w i))) ≤ Fintype.card I * (3*w+4) := by
  calc
    _ ≤ ∑ _i : I, (3*w+4) := by
      apply Finset.sum_le_sum
      intro i _
      have ht := (h i).2
      have hw := (h i).1.width_le
      unfold writeTicks
      omega
    _ = _ := by simp

theorem pair_cost {M : Model X} (C : Contract M.S) {d : ℕ}
    {x : X → Game.Dist I} {y : X → Game.Dist J}
    (hi : ∀ i, i < M.n → ∀ z, Fits M.n (M.input i z))
    (hn : Fintype.card I + Fintype.card J ≤ M.n)
    (hx : Vec M d x) (hy : Vec M d y) :
    ChargedPair M C x y ((pairP C.time d).eval M.n) := by
  choose s hs hs' using fun i => cost C hi (hx i)
  choose t ht ht' using fun j => cost C hi (hy j)
  refine ⟨s,t,hs,ht,fun z => ?_⟩
  rw [pairP_eval]
  let w := (P C.time d).eval M.n
  have hw : w ≤ M.n*(3*w+4) :=
    (show w ≤ 3*w+4 by omega).trans (Nat.le_mul_of_pos_left _ (by have := M.big; omega))
  refine ⟨fun i => (hs' i z).1.up hw, fun j => (ht' j z).1.up hw, ?_⟩
  refine (Nat.add_le_add
    (write_bound (x := x z) (t := fun i => s i z) fun i => hs' i z)
    (write_bound (x := y z) (t := fun j => t j z) fun j => ht' j z)).trans ?_
  rw [← Nat.add_mul]
  exact Nat.mul_le_mul_right _ hn

theorem ChargedPair.up {M : Model X} {C : Contract M.S}
    {x : X → Game.Dist I} {y : X → Game.Dist J} {a b : ℕ}
    (h : ChargedPair M C x y a) (hab : a ≤ b) : ChargedPair M C x y b := by
  obtain ⟨s,t,hs,ht,hz⟩ := h
  exact ⟨s,t,hs,ht,fun z => ⟨fun i => ((hz z).1 i).up hab,
    fun j => ((hz z).2.1 j).up hab, (hz z).2.2.trans hab⟩⟩

#print axioms pair_cost
end Stitch.Bit
end
