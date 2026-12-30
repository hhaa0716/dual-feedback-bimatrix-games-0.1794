import Tape.Int
import Mathlib.Data.Rat.Lemmas

/-! Exact construction of a rational from a signed binary numerator and
an unsigned binary denominator. A zero denominator returns zero. For a
positive denominator we divide both magnitudes by the binary gcd and
retain the sign of the numerator. -/

namespace Stitch.Tape
variable {X : Type} {E : X → W} {i : X → ℤ} {n : X → ℕ}

theorem Z.toQ (a : Z E i) : Q E (fun x => (i x : ℚ)) :=
  ⟨a, B.const 1⟩

private theorem frac_eq (z : ℤ) (k : ℕ) (hk : k ≠ 0) :
    (z : ℚ) / k = Rat.normalize z k hk := by
  rw [Rat.normalize_eq_mkRat, ← Rat.divInt_ofNat, Rat.divInt_eq_div, Rat.intCast_natCast]

private theorem frac_mag (z : ℤ) (k : ℕ) (hk : k ≠ 0) :
    z.natAbs / Nat.gcd z.natAbs k = ((z : ℚ) / k).num.natAbs := by
  rw [frac_eq z k hk, Rat.num_normalize, Int.natAbs_ediv_of_dvd
    (Rat.normalize.dvd_num (den := k) rfl), Int.natAbs_natCast]

private theorem frac_sign (z : ℤ) (k : ℕ) (hk : k ≠ 0) :
    z < 0 ↔ ((z : ℚ) / k).num < 0 := by
  have hp : 0 < (k : ℤ) := by omega
  rw [← not_le, ← not_le, Rat.num_nonneg, ← Rat.intCast_natCast,
    ← Rat.divInt_eq_div, Rat.divInt_nonneg_iff_of_pos_right hp]

private theorem frac_pos (a : Z E i) (b : B E n) (h : ∀ x, n x ≠ 0) :
    Q E (fun x => (i x : ℚ) / n x) := by
  have g := a.1.gcd b
  refine ⟨⟨(a.1.div g).congr (fun x => frac_mag _ _ (h x)),
    a.2.congr (fun x => frac_sign _ _ (h x))⟩, (b.div g).congr ?_⟩
  intro x
  dsimp only
  rw [frac_eq _ _ (h x), Rat.den_normalize]

theorem Q.frac (a : Z E i) (b : B E n) : Q E (fun x => (i x : ℚ) / n x) := by
  refine Q.cases (b.eq (B.const 0)) ?_ ?_
  · exact (Q.const 0).congr (fun y => by simp [y.2])
  · exact frac_pos (a.along Subtype.val) (b.along Subtype.val) (fun y => y.2)

#print axioms Q.frac
end Stitch.Tape
