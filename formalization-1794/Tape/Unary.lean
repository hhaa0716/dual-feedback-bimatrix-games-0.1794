import Tape.WordOps

/-! Arithmetic on unary registers. Multiplication iterates addition with
an accumulator bounded by the product of the two operand size bounds. -/

namespace Stitch.Tape
variable {X : Type} {E : X → W} {m n : X → ℕ}

theorem U.add (h : U E m) (k : U E n) : U E (fun x => m x + n x) := by
  refine P.congr (P.append h k) (fun x => ?_)
  simp [ones]

theorem U.sub (h : U E m) (k : U E n) : U E (fun x => m x - n x) := by
  refine P.congr (P.drop h k) (fun x => ?_)
  simp [ones]

theorem U.mul (h : U E m) (k : U E n) : U E (fun x => m x * n x) := by
  let s : X → ℕ → W := fun x i => ones (m x * i)
  refine P.iter (s := s) k ?_ ?_ ?_
  · refine P.congr (P.const []) (fun x => ?_)
    simp [s, ones]
  · obtain ⟨q,hq⟩ := h.bound.mul k.bound
    refine ⟨q,fun x i hi => ?_⟩
    simpa [s, ones] using (Nat.mul_le_mul_left (m x) hi).trans (hq x)
  · have hm := P.comp (P.env E n s) (P.along h (fun y : Step n => y.1))
    refine P.congr (P.append (P.prev E n s) hm) (fun y => ?_)
    simp [s, ones, Nat.mul_succ]

theorem U.le (h : U E m) (k : U E n) : D E (fun x => m x ≤ n x) := by
  refine D.congr (P.empty (U.sub h k)) (fun x => ?_)
  simp [ones, Nat.sub_eq_zero_iff_le]

theorem U.lt (h : U E m) (k : U E n) : D E (fun x => m x < n x) :=
  D.congr (D.not (U.le k h)) (fun _ => not_le)

theorem U.eq (h : U E m) (k : U E n) : D E (fun x => m x = n x) :=
  D.congr (D.and (U.le h k) (U.le k h)) (fun _ => le_antisymm_iff.symm)

end Stitch.Tape
