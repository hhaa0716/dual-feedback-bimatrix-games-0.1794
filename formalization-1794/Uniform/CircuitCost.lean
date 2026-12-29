import Uniform.Rate
import Fixed.Execute

/-! Cost of the full circuit. The input scan is shared by all coordinates.
Every scalar output word includes the sign and reserved bit, with one
additional framing bit for each bit of the word. -/
namespace Stitch.Uniform
open Fixed Bit

-- Keep the framing operation abstract to use its two defining equations
-- without exposing the private implementation of Bit.ratStream.
private theorem framed_size (f : List Bool → List Bool)
    (hz : f [] = []) (hs : ∀ x xs, f (x::xs) = x :: (!xs.isEmpty) :: f xs)
    (ws : List (List Bool)) :
    (ws.flatMap f).length = 2*(ws.map List.length).sum := by
  have h (w : List Bool) : (f w).length = 2*w.length := by
    induction w with
    | nil => rw [hz]; rfl
    | cons x xs ih =>
      rw [hs, List.length_cons, List.length_cons, List.length_cons, ih]
      omega
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [List.flatMap_cons, List.length_append, h, ih, List.map_cons,
      List.sum_cons, Nat.left_distrib]

private theorem stream_length {m n : ℕ} (p : Fin m → ℚ) (q : Fin n → ℚ) :
    (ratStream p q).length =
      2*((∑ i, (ratWire (p i)).length) + ∑ j, (ratWire (q j)).length) := by
  unfold ratStream
  refine (framed_size _ ?_ ?_ _).trans ?_
  · rfl
  · intro x xs
    rfl
  · simp only [List.map_append, List.sum_append, List.map_ofFn, List.sum_ofFn,
      Function.comp_apply]

private theorem vec_bounds {n l b : ℕ} {a : ℕ → ℚ} (v : Fin n → Code)
    (hs : (∑ i, (v i).size) ≤ l)
    (h : ∀ i, (v i).size ≤ l →
      Fits b ((v i).eval a : ℝ) ∧ (v i).ticks a ≤ b) :
    (∑ i, (v i).ticks a) ≤ n*b ∧
    (∑ i, (ratWire ((v i).eval a)).length) ≤ n*(2*b+4) := by
  have hi (i : Fin n) := h i ((Finset.single_le_sum (f := fun j => (v j).size)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hs)
  constructor
  · calc
      _ ≤ ∑ _i : Fin n, b := Finset.sum_le_sum (fun i _ => (hi i).2)
      _ = _ := by simp
  · calc
      _ ≤ ∑ _i : Fin n, (2*b+4) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← wire_rat, wire_length, writeTicks]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (hi i).1.width_le) _
      _ = _ := by simp

/-- One polynomial for the whole circuit at fixed depth, including
the decoding charge and the length of the framed output stream. -/
theorem circuit_cost (d : ℕ) :
    ∃ P : Polynomial ℕ, ∀ {m n : ℕ} (c : Circuit m n) (s : List Bool) (l : ℕ),
      c.size ≤ l → m+n ≤ l →
      (∀ i, Shallow d (c.left i)) → (∀ j, Shallow d (c.right j)) →
      (Bit.decode s).charge ≤ l →
      (∀ k, Fits l ((Bit.decode s).atSlot k : ℝ)) → c.charge s ≤ P.eval l := by
  obtain ⟨p,hp⟩ := rate d
  let X : Polynomial ℕ := Polynomial.X
  refine ⟨X + X*p + 2*(X*(2*p+4)), ?_⟩
  intro m n c s l hs hd hl hr hc ha
  rw [Circuit.size] at hs
  let a := (Bit.decode s).atSlot
  obtain ⟨ltick,lwire⟩ := vec_bounds (a := a) (b := p.eval l) c.left
    (show (∑ i, (c.left i).size) ≤ l by omega) (fun i hi => hp l _ a (hl i) hi ha)
  obtain ⟨rtick,rwire⟩ := vec_bounds (a := a) (b := p.eval l) c.right
    (show (∑ j, (c.right j).size) ≤ l by omega) (fun j hj => hp l _ a (hr j) hj ha)
  have ht := Nat.add_le_add ltick rtick
  have hw := Nat.add_le_add lwire rwire
  rw [← Nat.add_mul] at ht hw
  simp only [Circuit.charge, Circuit.execute, stream_length, X, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
  rw [Nat.add_assoc (Bit.decode s).charge]
  exact Nat.add_le_add (Nat.add_le_add hc (ht.trans (Nat.mul_le_mul_right _ hd)))
    (Nat.mul_le_mul_left _ (hw.trans (Nat.mul_le_mul_right _ hd)))

#print axioms circuit_cost
end Stitch.Uniform
