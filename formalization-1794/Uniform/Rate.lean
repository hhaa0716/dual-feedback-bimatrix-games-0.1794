import Uniform.Depth
import Uniform.FanRate
import Uniform.GateRate

/-! Uniform bit and charge bound for rational code trees. We use the
same polynomial per layer as in Bit.Budget. Both the arity of every fan
and the width of every literal are bounded by the code's own bit size.
No particular construction of the syntax or numbering of its entries
is assumed. -/

namespace Stitch.Uniform
open Bit Fixed

variable {n u : ℕ} {p : Polynomial ℕ}

private theorem sum_bound {m : ℕ} {a : Fin m → ℕ}
    (hn : m ≤ n) (h : ∀ i, a i ≤ u) : ∑ i, a i ≤ n*u := by
  calc
    _ ≤ ∑ _i : Fin m, u := Finset.sum_le_sum fun i _ => h i
    _ = m * u := by simp
    _ ≤ n*u := Nat.mul_le_mul_right _ hn

private theorem term_bound {m : ℕ} (f : Fin m → ℕ) (i : Fin m) :
    f i ≤ ∑ j, f j :=
  Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

private theorem pair_upper {x y : ℝ} (ha : Fits u x) (hb : Fits u y) (n : ℕ) :
    pairTicks x y ≤ 100*(2*((n+1)*(u+2))+4)^3 := by
  have he : u ≤ (n+1)*(u+2) := by rw [Nat.succ_mul]; omega
  exact pairTicks_le (ha.up he) (hb.up he)

private theorem binary_upper {x y z : ℝ} {a b : ℕ}
    (ha : Fits u x ∧ a ≤ u) (hb : Fits u y ∧ b ≤ u)
    (hz : Fits (2*u+2) z) :
    Fits (layerNat p n u) z ∧ a + b + pairTicks x y ≤ layerNat p n u := by
  have h := pair_upper ha.1 hb.1 n
  dsimp only [layerNat]
  constructor
  · apply hz.up
    omega
  · omega

private theorem fan_upper {z : ℝ} {a b : ℕ} (hz : Fits ((n+1)*(u+2)) z)
    (ha : a ≤ n*u) (hb : b ≤ (n+1)*(100*(2*((n+1)*(u+2))+4)^3)) :
    Fits (layerNat p n u) z ∧ a+b ≤ layerNat p n u := by
  dsimp only [layerNat]
  constructor
  · apply hz.up
    omega
  · omega


private theorem select_upper {x y a b : ℝ} {tx ty ta tb : ℕ}
    (hx : Fits u x ∧ tx ≤ u) (hy : Fits u y ∧ ty ≤ u)
    (ha : Fits u a ∧ ta ≤ u) (hb : Fits u b ∧ tb ≤ u) :
    Fits (layerNat p n u) (if x ≤ y then a else b) ∧
      tx+ty+ta+tb+pairTicks x y+pairTicks a b ≤ layerNat p n u := by
  have h := pair_upper hx.1 hy.1 n
  have k := pair_upper ha.1 hb.1 n
  have hnk := Nat.le_mul_of_pos_left (100*(2*((n+1)*(u+2))+4)^3) (show 0 < n+1 by omega)
  dsimp only [layerNat]
  constructor
  · split
    · apply ha.1.up
      omega
    · apply hb.1.up
      omega
  · omega

private theorem lp_upper {m n l : ℕ} [NeZero m] [NeZero n]
    (s : Option (Fin m ⊕ Fin n)) (F : Fin m → Fin n → ℚ) (t : Fin m → Fin n → ℕ)
    (hm : m ≤ l) (hn : n ≤ l) (h : ∀ i j, Fits u (F i j : ℝ) ∧ t i j ≤ u) :
    Fits (layerNat (rawContract mwContract).time l u) (Code.gate s F : ℝ) ∧
      (∑ i, ∑ j, t i j) + Code.gateTicks F + rationalWidth (Code.gate s F) + 2 ≤
        layerNat (rawContract mwContract).time l u := by
  obtain ⟨ha,hc⟩ := gate_rate s F hm hn (fun i j => (h i j).1)
  have hw := ha.width_le
  rw [rational_width] at hw
  have ht : (∑ i, ∑ j, t i j) ≤ l*l*u := by
    rw [Nat.mul_assoc]
    exact sum_bound hm (fun i => sum_bound hn (fun j => (h i j).2))
  dsimp only [layerNat]
  constructor
  · apply ha.up
    omega
  · omega

private theorem literal_bound {q : ℚ} (h : (Code.lit q).size ≤ n) : Fits n (q : ℝ) := by
  rw [Code.size] at h
  exact ⟨q.num, q.den, q.den_pos,
    (Nat.size_le.mp (show q.num.natAbs.size ≤ n by omega)).le,
    (Nat.size_le.mp (show q.den.size ≤ n by omega)).le, Rat.cast_def q⟩

private theorem leaf_upper {d : ℕ} {q : ℚ} (h : Fits n (q : ℝ)) :
    Fits ((P p d).eval n) (q : ℝ) ∧ rationalWidth q + 2 ≤ (P p d).eval n := by
  have hr : n+2 ≤ (P p d).eval n := by
    induction d with
    | zero => rw [P_zero]
    | succ d ih =>
      rw [P_succ]
      dsimp only [layerNat]
      omega
  have hw := h.width_le
  rw [rational_width] at hw
  exact ⟨h.up (by omega), by omega⟩

private theorem branch_cast (x y a b : ℚ) :
    ((if x ≤ y then a else b : ℚ) : ℝ) =
      (if (x : ℝ) ≤ (y : ℝ) then (a : ℝ) else (b : ℝ)) := by
  simp only [apply_ite Rat.cast, Rat.cast_le]

/-- A single polynomial at each fixed depth works for all generated codes
of length at most `l` on any input table of width at most `l`. -/
theorem rate (d : ℕ) :
    ∃ p : Polynomial ℕ, ∀ (l : ℕ) (c : Code) (a : ℕ → ℚ), Shallow d c →
      c.size ≤ l → (∀ i, Fits l (a i : ℝ)) →
      Fits (p.eval l) (c.eval a : ℝ) ∧ c.ticks a ≤ p.eval l := by
  refine ⟨P (rawContract mwContract).time d, ?_⟩
  intro l c a hd hs h
  induction d generalizing c with
  | zero =>
    cases c with
    | atom i => rw [Code.eval, Code.ticks]; exact leaf_upper (h i)
    | lit q => rw [Code.eval, Code.ticks]; exact leaf_upper (literal_bound hs)
    | _ => simp only [Shallow] at hd
  | succ d ih =>
    cases c
    case atom i => rw [Code.eval, Code.ticks]; exact leaf_upper (h i)
    case lit q => rw [Code.eval, Code.ticks]; exact leaf_upper (literal_bound hs)
    all_goals
      rw [Code.size] at hs
      rw [Shallow] at hd
      rw [P_succ, Code.eval, Code.ticks]
    case add x y =>
      have hx := ih x hd.1 (by omega)
      have hy := ih y hd.2 (by omega)
      rw [Rat.cast_add, ratPairTicks_eq]
      exact binary_upper hx hy (hx.1.add hy.1)
    case sub x y =>
      have hx := ih x hd.1 (by omega)
      have hy := ih y hd.2 (by omega)
      rw [Rat.cast_sub, ratPairTicks_eq]
      exact binary_upper hx hy (hx.1.sub hy.1)
    case mul x y =>
      have hx := ih x hd.1 (by omega)
      have hy := ih y hd.2 (by omega)
      rw [Rat.cast_mul, ratPairTicks_eq]
      exact binary_upper hx hy (hx.1.mul hy.1)
    case div x y =>
      have hx := ih x hd.1 (by omega)
      have hy := ih y hd.2 (by omega)
      rw [Rat.cast_div, ratPairTicks_eq]
      exact binary_upper hx hy (hx.1.div hy.1)
    case branch x y z w =>
      rw [branch_cast, ratPairTicks_eq, ratPairTicks_eq]
      exact select_upper (ih x hd.1 (by omega)) (ih y hd.2.1 (by omega))
        (ih z hd.2.2.1 (by omega)) (ih w hd.2.2.2 (by omega))
    case total n f =>
      have hn : n ≤ l := by omega
      have hf (i : Fin n) := ih (f i) (hd i)
        ((term_bound (fun j => (f j).size) i).trans (by omega))
      obtain ⟨ha,hb⟩ := sum_rate (fun i => (f i).eval a) hn (fun i => (hf i).1)
      exact fan_upper ha (sum_bound hn (fun i => (hf i).2)) hb
    case best n _ k f =>
      have hn : n ≤ l := by omega
      have hf (i : Fin n) := ih (f i) (hd i)
        ((term_bound (fun j => (f j).size) i).trans (by omega))
      obtain ⟨ha,hb⟩ := best_rate k (fun i => (f i).eval a) hn (fun i => (hf i).1)
      exact fan_upper ha (sum_bound hn (fun i => (hf i).2)) hb
    case lp m n _ _ s f =>
      refine lp_upper s (fun i j => (f i j).eval a) (fun i j => (f i j).ticks a)
        (by omega) (by omega) fun i j => ih (f i j) (hd i j) ?_
      refine (term_bound (fun b => (f i b).size) j).trans ?_
      exact (term_bound (fun b => ∑ k, (f b k).size) i).trans (by omega)

#print axioms rate
end Stitch.Uniform
