import Tape.Nat

/-! Signed binary operations. Each integer uses a binary magnitude and
a strict negativity bit. Addition combines the two positive parts and
the two negative parts before computing one signed difference. -/

namespace Stitch.Tape

variable {X : Type} {E : X → W} {m n : X → ℕ} {i j : X → ℤ}

/-- A difference has just one nonzero truncated part, or two zero parts. -/
private theorem difference (a : B E m) (b : B E n) :
    Z E (fun x => (m x : ℤ) - (n x : ℤ)) :=
  ⟨B.congr ((a.sub b).add (b.sub a)) (fun _ => by dsimp only; omega),
   D.congr (a.lt b) (fun _ => by dsimp only; omega)⟩

theorem B.toZ (h : B E n) : Z E (fun x => (n x : ℤ)) :=
  ⟨B.congr h (fun _ => by dsimp only; omega), D.congr (D.const False) (fun _ => by simp)⟩

theorem Z.toNat (a : Z E i) : B E (fun x => (i x).toNat) :=
  B.congr (B.ite a.2 (B.const 0) a.1) (fun _ => by split <;> omega)

theorem Z.neg (a : Z E i) : Z E (fun x => -i x) :=
  ⟨B.congr a.1 (fun _ => by dsimp only; omega),
   D.congr ((B.const 0).lt a.toNat) (fun _ => by dsimp only; omega)⟩

theorem Z.add (a : Z E i) (b : Z E j) : Z E (fun x => i x + j x) :=
  (difference (a.toNat.add b.toNat) (a.neg.toNat.add b.neg.toNat)).congr
    (fun _ => by omega)

theorem Z.sub (a : Z E i) (b : Z E j) : Z E (fun x => i x - j x) :=
  (a.add b.neg).congr (fun _ => by omega)

theorem Z.lt (a : Z E i) (b : Z E j) : D E (fun x => i x < j x) :=
  D.congr (a.sub b).2 (fun _ => by dsimp only; omega)

theorem Z.le (a : Z E i) (b : Z E j) : D E (fun x => i x ≤ j x) :=
  D.congr (D.not (b.lt a)) (fun _ => by omega)

theorem Z.eq (a : Z E i) (b : Z E j) : D E (fun x => i x = j x) :=
  D.congr (D.and (a.le b) (b.le a)) (fun _ => by omega)

theorem Z.mul (a : Z E i) (b : Z E j) : Z E (fun x => i x * j x) := by
  refine ⟨B.congr (a.1.mul b.1) (fun _ => (Int.natAbs_mul _ _).symm), ?_⟩
  have h := D.or (D.and a.2 ((Z.const 0).lt b)) (D.and ((Z.const 0).lt a) b.2)
  exact D.congr h (fun _ => by rw [mul_neg_iff]; tauto)

#print axioms Z.add
#print axioms Z.mul

end Stitch.Tape
