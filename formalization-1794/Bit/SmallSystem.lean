import Bit.Vertex
import Bit.Cramer

/-! A feasible point with short coordinates that does not decrease one
designated coordinate. Allows a strictly positive common slack. -/
namespace Stitch.Bit
theorem small_system {U V : Type} [Fintype U] [Fintype V] {m n : ℕ}
    (A : Matrix U V ℝ) (b : U → ℝ) (k : V) (x : V → ℝ) (h : A.mulVec x ≤ b)
    (hb : ∃ c : ℝ, ∀ y : V → ℝ, A.mulVec y ≤ b → ∀ j, |y j| ≤ c)
    (hm : Fintype.card V ≤ m) (a : ∀ i j, Fits n (A i j)) (h' : ∀ j, Fits n (b j)) :
    ∃ y : V → ℝ, A.mulVec y ≤ b ∧ x k ≤ y k ∧ ∀ i, Fits ((m+n+2)^8) (y i) := by
  classical
  obtain ⟨y,f,hy,hk,hi,he⟩ := vertex A b k x h hb
  have w := cramer (A.submatrix f id) (b ∘ f) y hm (fun i j => a (f i) j)
    (fun i => h' (f i)) hi he
  exact ⟨y,hy,hk,fun i => (w i).up (Nat.pow_le_pow_right (by omega) (by decide))⟩

#print axioms small_system
end Stitch.Bit
