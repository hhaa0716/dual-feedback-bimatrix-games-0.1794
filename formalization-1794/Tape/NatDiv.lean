import Tape.NatCmp

/-!
# Binary long division

Read the dividend from its most significant bit. After each step the two
registers hold the quotient and remainder of the prefix just read. Both are
bounded by the dividend, including when the divisor is zero.
-/

namespace Stitch.Tape

private theorem qr_bit (a d : ℕ) (b : Bool) :
    (if d = 0 ∨ Nat.bit b (a % d) < d then Nat.bit false (a / d)
     else Nat.bit true (a / d)) = Nat.bit b a / d ∧
    (if d = 0 ∨ Nat.bit b (a % d) < d then Nat.bit b (a % d)
     else Nat.bit b (a % d) - d) = Nat.bit b a % d := by
  by_cases h : d = 0
  · simp [h]
  have hd := Nat.pos_of_ne_zero h
  have ha := Nat.mod_add_div a d
  have rem := Nat.bit_lt_bit b false (Nat.mod_lt a hd)
  have key : Nat.bit b (a % d) + d * (2 * (a / d)) = Nat.bit b a := by
    rw [Nat.bit_val, Nat.bit_val, Nat.mul_left_comm d 2]
    omega
  split
  next hlo =>
    obtain ⟨q, r⟩ := (Nat.div_mod_unique hd).mpr ⟨key, hlo.resolve_left h⟩
    exact ⟨q.symm, r.symm⟩
  next hhi =>
    have hi : d ≤ Nat.bit b (a % d) := by omega
    have key' : Nat.bit b (a % d) - d + d * (2 * (a / d) + 1) = Nat.bit b a := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [Nat.bit_false_apply] at rem
    obtain ⟨q, r⟩ := (Nat.div_mod_unique hd).mpr ⟨key', by omega⟩
    exact ⟨q.symm, r.symm⟩

private def high (a i : ℕ) := a >>> (a.size - i)

private theorem high_zero (a : ℕ) : high a 0 = 0 := by
  rw [high, Nat.sub_zero, Nat.shiftRight_eq_div_pow]
  exact Nat.div_eq_of_lt (Nat.lt_size_self _)

private theorem high_bit (a i : ℕ) (h : i < a.size) :
    Nat.bit (high a (i+1)).bodd (high a i) = high a (i+1) := by
  have eq : high a i = (high a (i+1)).div2 := by
    rw [high, high, show a.size - i = a.size - (i+1) + 1 by omega, Nat.shiftRight_add]
    rfl
  rw [eq, Nat.bit_bodd_div2]


variable {X : Type} {E : X → W} {m n : X → ℕ}

private theorem division (hm : B E m) (hn : B E n) :
    B E (fun x => m x / n x) ∧ B E (fun x => m x % n x) := by
  let s : X → ℕ → ℕ := fun x i => high (m x) i / n x
  let t : X → ℕ → ℕ := fun x i => high (m x) i % n x
  have sz := B.size hm
  suffices B E (fun x => s x (m x).size) ∧ B E (fun x => t x (m x).size) by
    simpa only [s, t, high, Nat.sub_self, Nat.shiftRight_zero] using this
  refine B.iter₂ (s := s) (t := t) sz ?_ ?_ sz.bound ?_ ?_
  · exact B.congr (B.const 0) (fun x => by simp [s, high_zero])
  · exact B.congr (B.const 0) (fun x => by simp [t, high_zero])
  · intro x i _
    have h : high (m x) i ≤ m x := Nat.shiftRight_le _ _
    exact ⟨Nat.size_le_size ((Nat.div_le_self _ _).trans h),
      Nat.size_le_size ((Nat.mod_le _ _).trans h)⟩
  · intro F env idx q r
    have dividend := B.comp (B.along hm _) env
    have divisor := B.comp (B.along hn _) env
    have next := U.sub (B.size dividend) (U.add idx (U.const 1))
    have b := B.bodd (B.shiftRight dividend next)
    have rem := B.bit b r
    have lo := D.or (B.eq divisor (B.const 0)) (B.lt rem divisor)
    have q' := B.ite lo (B.bit (BP.const false) q) (B.bit (BP.const true) q)
    have r' := B.ite lo rem (B.sub rem divisor)
    constructor
    · refine B.congr q' (fun y => ?_)
      have e := (qr_bit (high (m y.1) y.2.val) (n y.1)
        (high (m y.1) (y.2.val+1)).bodd).1
      rw [high_bit _ _ y.2.isLt] at e
      exact e
    · refine B.congr r' (fun y => ?_)
      have e := (qr_bit (high (m y.1) y.2.val) (n y.1)
        (high (m y.1) (y.2.val+1)).bodd).2
      rw [high_bit _ _ y.2.isLt] at e
      exact e

theorem B.div (hm : B E m) (hn : B E n) : B E (fun x => m x / n x) :=
  (division hm hn).1

theorem B.mod (hm : B E m) (hn : B E n) : B E (fun x => m x % n x) :=
  (division hm hn).2

end Stitch.Tape
