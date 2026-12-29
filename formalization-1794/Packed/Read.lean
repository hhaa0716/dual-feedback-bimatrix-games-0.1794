import Packed.Base
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
namespace Stitch.Packed
open Finset

def packN : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => f 0 + B * packN n (fun i => f (i+1))

theorem N_eq : N = packN 33 (fun _ => 1) := by decide +kernel

theorem sum33 (f : Nat → Int) :
    (∑ i : Fin 11, ∑ k : Fin 3, f (3*i.val+k.val)) = ∑ j ∈ range 33, f j := by
  have h (n : Nat) : (∑ i ∈ range n, ∑ k ∈ range 3, f (3*i+k)) =
      ∑ j ∈ range (3*n), f j := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih, Nat.mul_succ, sum_range_add]
  simpa only [← Fin.sum_univ_eq_sum_range] using h 11

theorem packN_int (n : Nat) (f : Nat → Nat) :
    (packN n f : Int) = ∑ j ∈ range n, (f j : Int) * (B : Int)^j := by
  induction n generalizing f with
  | zero => simp [packN]
  | succ n ih =>
    rw [packN, Int.natCast_add, Int.natCast_mul, ih, sum_range_succ', add_comm, pow_zero, mul_one]
    rw [Finset.mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => by ring

theorem enc_eq_packN (v : Vec) (f : Nat → Nat)
    (hf : ∀ i k, v i k = (f (3*i.val+k.val) : Int)) :
    enc v = (packN 33 f : Int) := by
  rw [enc, packN_int, ← sum33]
  simp only [hf]

private theorem repack (n x : Nat) (hx : x < B^n) :
    packN n (fun j => x / B^j % B) = x := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero] at hx
    rw [packN]
    omega
  | succ n ih =>
    have h : x / B < B ^ n := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < B)]
      rwa [← Nat.pow_succ]
    have e (i : Nat) : x / B^(i+1) = x / B / B^i := by rw [Nat.div_div_eq_div_mul, pow_succ']
    simp only [packN, pow_zero, Nat.div_one, e, ih _ h, Nat.mod_add_div]

private theorem small_digit : ∀ i : Fin 11, ∀ k : Fin 3,
    small / B^(3*i.val+k.val) % B = 2^45-1 := by decide +kernel

theorem ok_read (x : Nat) (h : ok x = true) :
    enc (read x) = (x : Int) ∧ ∀ i k, 0 ≤ read x i k ∧ read x i k < 2^45 := by
  have he : x &&& small = x := beq_iff_eq.mp h
  constructor
  · have hx : x < B^33 := by
      rw [← he]
      exact lt_of_le_of_lt Nat.and_le_right (by decide +kernel)
    rw [enc_eq_packN _ (fun j => x / B^j % B) (by intros; rfl), repack 33 x hx]
  intro i k
  have hi := congrArg (fun y : Nat => y / B^(3*i.val+k.val) % B) he
  rw [B, ← pow_mul, Nat.and_div_two_pow, Nat.and_mod_two_pow] at hi
  have hd := small_digit i k
  rw [B, ← pow_mul] at hd
  rw [hd] at hi
  unfold read B
  rw [← pow_mul, ← hi]
  exact ⟨Int.natCast_nonneg _, by exact_mod_cast Nat.and_lt_two_pow _ (by decide : 2^45-1 < 2^45)⟩

private theorem sum_mod {ι : Type} (s : Finset ι) {f g : ι → Int} {m : Int}
    (hf : ∀ i, f i ≡ g i [ZMOD m]) :
    (∑ i ∈ s, f i) ≡ (∑ i ∈ s, g i) [ZMOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Int.ModEq]
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (hf i).add ih

theorem total_eq (x : Vec) (h : ∀ i k, x i k ≤ (2:Int)^120) :
    (∑ i : Fin 11, ∑ k : Fin 3, x i k) ≤ total (enc x) := by
  let a := ∑ i : Fin 11, ∑ k : Fin 3, x i k
  have he : enc x ≡ a [ZMOD (B:Int)-1] := by
    unfold enc a
    refine sum_mod _ (fun i => sum_mod _ (fun k => ?_))
    have hb : (B:Int) ≡ 1 [ZMOD (B:Int)-1] := by
      rw [Int.modEq_comm, Int.modEq_iff_dvd]
    simpa using (hb.pow (3*i.val+k.val)).mul_left (x i k)
  have ha : a < (B:Int)-1 := by
    refine lt_of_le_of_lt (b := ∑ _ : Fin 11, ∑ _ : Fin 3, (2:Int)^120)
      (sum_le_sum (fun i _ => sum_le_sum (fun k _ => h i k))) ?_
    norm_num [B]
  rw [total, he.eq]
  change a ≤ _
  rcases le_total a 0 with h0 | h0
  · exact h0.trans (Int.emod_nonneg _ (by decide : (B:Int)-1 ≠ 0))
  · rw [Int.emod_eq_of_lt h0 ha]

#print axioms ok_read
#print axioms total_eq

end Stitch.Packed
