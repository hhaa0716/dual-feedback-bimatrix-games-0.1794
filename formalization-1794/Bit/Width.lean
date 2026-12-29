import Bit.Base

/-! Rational arithmetic with an unsigned positive denominator.
The addition lemma uses the sum of the two input exponents. This keeps
the exponent of a finite sum linear in its number of terms. -/

namespace Stitch.Bit

variable {n m : ℕ} {x y : ℝ}

theorem Fits.up (h : Fits n x) (hl : n ≤ m) : Fits m x := by
  obtain ⟨a,b,hb,ha,hb',hx⟩ := h
  have hp : (2 : ℕ)^n ≤ 2^m := Nat.pow_le_pow_right (by decide) hl
  exact ⟨a,b,hb,ha.trans hp,hb'.trans hp,hx⟩

theorem Fits.q (h : Fits n x) : Rational.Q x := by
  obtain ⟨a,b,_,_,_,rfl⟩ := h
  exact ⟨(a : ℚ) / b, by simp⟩

theorem fits_rat (h : Rational.Q x) : ∃ n, Fits n x := by
  obtain ⟨a,rfl⟩ := h
  let k := max a.num.natAbs a.den
  have hk : k ≤ 2^k := (Nat.lt_two_pow_self (n := k)).le
  exact ⟨k,a.num,a.den,a.den_pos,(le_max_left _ _).trans hk,
    (le_max_right _ _).trans hk,Rat.cast_def a⟩

theorem fits_zero (n : ℕ) : Fits n 0 :=
  ⟨0,1,by decide,by simp,Nat.one_le_two_pow,by simp⟩

theorem Fits.neg (h : Fits n x) : Fits n (-x) := by
  obtain ⟨a,b,hb,ha,hb',rfl⟩ := h
  exact ⟨-a,b,hb,by simpa using ha,hb',by simp [neg_div]⟩

theorem Fits.inv (h : Fits n x) : Fits n (x⁻¹) := by
  obtain ⟨a,b,hb,ha,hb',rfl⟩ := h
  rcases lt_trichotomy a 0 with hn | he | hp
  · refine ⟨-(b : ℤ),a.natAbs,by omega,by simpa using hb',ha,?_⟩
    have he : (a.natAbs : ℤ) = -a := by omega
    have he' : (a.natAbs : ℝ) = -(a : ℝ) := by
      simpa only [Int.cast_natCast, Int.cast_neg] using congrArg (fun z : ℤ => (z : ℝ)) he
    rw [he', inv_div]
    simp
  · rw [he, Int.cast_zero, zero_div, inv_zero]
    exact fits_zero _
  · refine ⟨b,a.natAbs,by omega,by simpa using hb',ha,?_⟩
    have he : (a.natAbs : ℤ) = a := by omega
    have he' : (a.natAbs : ℝ) = (a : ℝ) := by
      simpa only [Int.cast_natCast, Int.cast_neg] using congrArg (fun z : ℤ => (z : ℝ)) he
    rw [he', inv_div]
    simp

theorem Fits.add_mixed (h : Fits n x) (g : Fits m y) : Fits (n+m+2) (x+y) := by
  obtain ⟨a,b,hb,ha,hb',rfl⟩ := h
  obtain ⟨c,d,hd,hc,hd',rfl⟩ := g
  have h1 : (a*d).natAbs ≤ 2^n * 2^m := by
    simpa [Int.natAbs_mul] using Nat.mul_le_mul ha hd'
  have h2 : (c*b).natAbs ≤ 2^n * 2^m := by
    rw [Int.natAbs_mul]
    simpa [Nat.mul_comm] using Nat.mul_le_mul hc hb'
  have h3 := Nat.mul_le_mul hb' hd'
  refine ⟨a*d+c*b,b*d,Nat.mul_pos hb hd,?_,?_,?_⟩
  · apply (Int.natAbs_add_le _ _).trans
    rw [pow_add, pow_add]
    omega
  · rw [pow_add, pow_add]
    omega
  · have hb0 : (b : ℝ) ≠ 0 := by positivity
    have hd0 : (d : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp

theorem Fits.add (a : Fits n x) (b : Fits n y) : Fits (2*n+2) (x+y) := by
  rw [two_mul]
  exact a.add_mixed b

theorem Fits.sub (a : Fits n x) (b : Fits n y) : Fits (2*n+2) (x-y) := by
  rw [sub_eq_add_neg]
  exact a.add b.neg

theorem Fits.mul (h : Fits n x) (g : Fits n y) : Fits (2*n+2) (x*y) := by
  obtain ⟨a,b,hb,ha,hb',rfl⟩ := h
  obtain ⟨c,d,hd,hc,hd',rfl⟩ := g
  have h1 : (2 : ℕ)^n * 2^n ≤ 2^(2*n+2) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨a*c,b*d,Nat.mul_pos hb hd,?_,(Nat.mul_le_mul hb' hd').trans h1,?_⟩
  · rw [Int.natAbs_mul]
    exact (Nat.mul_le_mul ha hc).trans h1
  · push_cast
    rw [div_mul_div_comm]

theorem Fits.div (a : Fits n x) (b : Fits n y) : Fits (2*n+2) (x/y) := by
  rw [div_eq_mul_inv]
  exact a.mul b.inv

theorem fits_partial_sum {I : Type} {f : I → ℝ} (s : Finset I) (h : ∀ i, Fits n (f i)) :
    Fits (s.card * (n+2)) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact fits_zero _
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, Finset.sum_insert hi]
    exact ((h i).add_mixed ih).up (by rw [Nat.succ_mul]; omega)

theorem fits_sum {I : Type} [Fintype I] {f : I → ℝ}
    (hc : Fintype.card I ≤ m) (h : ∀ i, Fits n (f i)) :
    Fits ((m+1)*(n+2)) (∑ i, f i) :=
  (fits_partial_sum Finset.univ h).up
    (Nat.mul_le_mul_right _ (by rw [Finset.card_univ]; omega))

#print axioms fits_sum
#print axioms Fits.div
#print axioms fits_rat

end Stitch.Bit
