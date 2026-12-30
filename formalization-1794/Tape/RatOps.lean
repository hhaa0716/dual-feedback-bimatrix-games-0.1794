import Tape.RatFrac
import Mathlib.Algebra.Order.Ring.Unbundled.Rat

/-! Exact rational operations on tapes. Arithmetic reduces each new
fraction. Comparisons use integer cross products. Inversion returns zero
on a zero input, as required by rational division in Lean. -/

namespace Stitch.Tape

variable {X : Type} {E : X → W} {p q : X → ℚ}

theorem Q.neg (a : Q E p) : Q E (fun x => -p x) := ⟨a.1.neg,a.2⟩

theorem Q.add (a : Q E p) (b : Q E q) : Q E (fun x => p x + q x) :=
  (Q.frac ((a.1.mul b.2.toZ).add (b.1.mul a.2.toZ)) (a.2.mul b.2)).congr
    fun x => by rw [Rat.add_def',Rat.mkRat_eq_div]

theorem Q.sub (a : Q E p) (b : Q E q) : Q E (fun x => p x - q x) :=
  (Q.frac ((a.1.mul b.2.toZ).sub (b.1.mul a.2.toZ)) (a.2.mul b.2)).congr
    fun x => by rw [Rat.sub_def',Rat.mkRat_eq_div]

theorem Q.mul (a : Q E p) (b : Q E q) : Q E (fun x => p x * q x) :=
  (Q.frac (a.1.mul b.1) (a.2.mul b.2)).congr
    fun x => by rw [Rat.mul_def',Rat.mkRat_eq_div]

private theorem sign_int {i : X → ℤ} (h : Z E i) : Z E (fun x => (i x).sign) := by
  refine (Z.ite h.2 (Z.const (-1))
    (Z.ite (h.eq (Z.const 0)) (Z.const 0) (Z.const 1))).congr fun x => ?_
  split
  · exact (Int.sign_eq_neg_one_of_neg ‹_›).symm
  · split
    · exact (Int.sign_eq_zero_iff_zero.mpr ‹_›).symm
    · exact (Int.sign_eq_one_of_pos (by omega)).symm

theorem Q.inv (a : Q E p) : Q E (fun x => (p x)⁻¹) :=
  ⟨((sign_int a.1).mul a.2.toZ).congr fun x => (Rat.num_inv (p x)).symm,
   (B.ite (a.1.eq (Z.const 0)) (B.const 1) a.1.1).congr fun x => (Rat.den_inv (p x)).symm⟩

theorem Q.div (a : Q E p) (b : Q E q) : Q E (fun x => p x / q x) :=
  a.mul b.inv

theorem Q.le (a : Q E p) (b : Q E q) : D E (fun x => p x ≤ q x) :=
  D.congr ((a.1.mul b.2.toZ).le (b.1.mul a.2.toZ)) fun x => (Rat.le_iff (p x) (q x)).symm

theorem Q.lt (a : Q E p) (b : Q E q) : D E (fun x => p x < q x) :=
  D.congr ((a.1.mul b.2.toZ).lt (b.1.mul a.2.toZ)) fun x => (Rat.lt_iff (p x) (q x)).symm

theorem Q.eq (a : Q E p) (b : Q E q) : D E (fun x => p x = q x) :=
  D.congr ((a.le b).and (b.le a)) fun _ => Rat.le_antisymm_iff.symm

theorem Q.max (a : Q E p) (b : Q E q) : Q E (fun x => max (p x) (q x)) :=
  (Q.ite (a.le b) b a).congr fun _ => (max_def _ _).symm

theorem Q.min (a : Q E p) (b : Q E q) : Q E (fun x => min (p x) (q x)) :=
  (Q.ite (a.le b) a b).congr fun _ => (min_def _ _).symm

#print axioms Q.add
#print axioms Q.div
#print axioms Q.max

end Stitch.Tape
