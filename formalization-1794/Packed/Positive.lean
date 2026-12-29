import Packed.Read
/-! Extract lane-wise positive parts with 128-bit lanes. -/
namespace Stitch.Packed
private theorem hB : B = H + H := by decide +kernel
private theorem hH : 0 < H := by decide +kernel

private theorem lane_and {a b c d t : Nat}
    (ha : a < 2^t) (hc : c < 2^t) :
    ((a + 2^t * b) &&& (c + 2^t * d)) = (a &&& c) + 2^t * (b &&& d) := by
  have h : 0 < 2^t := Nat.pow_pos (by decide)
  have hh := Nat.mod_add_div ((a + 2^t * b) &&& (c + 2^t * d)) (2^t)
  rw [Nat.and_mod_two_pow, Nat.and_div_two_pow, Nat.add_mul_mod_self_left,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc,
    Nat.add_mul_div_left _ _ h, Nat.add_mul_div_left _ _ h,
    Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hc, zero_add, zero_add] at hh
  exact hh.symm

private theorem and_B {a b c d : Nat} (ha : a < B) (hc : c < B) :
    ((a + B * b) &&& (c + B * d)) = (a &&& c) + B * (b &&& d) :=
  lane_and (t := 128) ha hc

private def gate (z m : Nat) : Nat := z &&& (((z &&& m) >>> 127) * (H-1))

private theorem carry {a : Nat} (ha : a < B) :
    a &&& H = if a < H then 0 else H := by
  have hb := hB
  have hh := hH
  split
  · rename_i h
    have hs := lane_and (b := 0) (d := 1) (t := 127) h (show 0 < 2^127 from hh)
    simpa [H] using hs
  · rename_i h
    have h' : a - H < H := by omega
    have hs := lane_and (b := 1) (d := 1) (t := 127) h' (show 0 < 2^127 from hh)
    have he : a - H + H = a := by omega
    change ((a - H + H * 1) &&& (0 + H * 1)) =
      ((a - H) &&& 0) + H * (1 &&& 1) at hs
    simpa [he] using hs

private theorem gate_step {a b m : Nat} (ha : a < B) (hm : m % H = 0) :
    gate (a + B*b) (H + B*m) = a - H + B * gate b m := by
  have hb := hB
  have hh := hH
  have hl : H < B := by omega
  have hc : H ∣ (b &&& m) := by
    apply Nat.dvd_of_mod_eq_zero
    have hs : (b &&& m) % H = b % H &&& m % H := Nat.and_mod_two_pow
    rw [hs, hm, Nat.and_zero]
  have hd : ((a &&& H) + B*(b &&& m)) / H =
      (a &&& H) / H + B*((b &&& m)/H) := by
    obtain ⟨q,hq⟩ := hc
    rw [hq, Nat.mul_div_cancel_left q hh, mul_left_comm B H q, Nat.add_mul_div_left _ _ hh]
  unfold gate
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  change (a+B*b) &&& (((a+B*b) &&& (H+B*m)) / H * (H-1)) =
    a-H + B * (b &&& ((b &&& m)/H * (H-1)))
  rw [and_B ha hl, hd, carry ha]
  split
  · rename_i h
    rw [Nat.zero_div, zero_add, mul_assoc B]
    have hs := and_B (b := b) (d := (b &&& m)/H*(H-1)) ha
      (show 0 < B by decide)
    rw [zero_add, Nat.and_zero] at hs
    rw [Nat.sub_eq_zero_of_le h.le]
    exact hs
  · rename_i h
    rw [Nat.div_self hh, add_mul, one_mul, mul_assoc B,
      and_B ha (show H-1 < B by omega)]
    have he : a &&& (H-1) = a % H := Nat.and_two_pow_sub_one_eq_mod a 127
    have ha' : a % H = a-H := by
      have he' : a-H + H*1 = a := by omega
      have h' := Nat.add_mul_mod_self_left (a-H) H 1
      rw [he', Nat.mod_eq_of_lt (show a-H < H by omega)] at h'
      exact h'
    rw [he, ha']

private theorem gate_pack (n : Nat) (f : Nat → Nat) (hf : ∀ i, f i < B) :
    gate (packN n f) (packN n (fun _ => 1) * H) =
      packN n (fun i => f i - H) := by
  induction n generalizing f with
  | zero => simp [gate, packN]
  | succ n ih =>
    have hd : packN n (fun _ => 1) * H % H = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_left _ _)
    simp only [packN]
    rw [add_mul, one_mul, mul_assoc B, gate_step (hf 0) hd]
    rw [ih _ (fun i => hf (i+1))]

private theorem mask_eq : enc (fun _ _ => (H : Int)) = (mask : Int) := by
  rw [enc_eq_packN _ (fun _ => H) (by intros; rfl)]
  decide +kernel

theorem pos_eq (x : Vec) (h : ∀ i k, -((H:Int)) ≤ x i k ∧ x i k < (H:Int)) :
    pos (enc x) = enc (fun i k => max 0 (x i k)) := by
  let r : Nat → Fin 11 := fun j => ⟨(j / 3) % 11, Nat.mod_lt _ (by decide)⟩
  let s : Nat → Fin 3 := fun j => ⟨j % 3, Nat.mod_lt _ (by decide)⟩
  let f : Nat → Nat := fun j => ((H:Int) + x (r j) (s j)).toNat
  have hf (j : Nat) : f j < B := by
    have h₁ := h (r j) (s j)
    have h₂ := hB
    dsimp only [f]
    omega
  have he (i : Fin 11) (k : Fin 3) : (H:Int) + x i k = (f (3*i.val+k.val) : Int) := by
    have hr : r (3*i.val+k.val) = i := Fin.ext (by dsimp [r]; omega)
    have hs : s (3*i.val+k.val) = k := Fin.ext (by dsimp [s]; omega)
    dsimp only [f]
    rw [hr, hs, Int.toNat_of_nonneg (by have := h i k; omega)]
  have plus : (mask:Int) + enc x = (packN 33 f : Int) := by
    rw [← mask_eq, ← enc_eq_packN _ f he]
    simp only [enc, add_mul, Finset.sum_add_distrib]
  have hpos (i : Fin 11) (k : Fin 3) :
      max 0 (x i k) = ((f (3*i.val+k.val) - H : Nat) : Int) := by
    have he' := he i k
    omega
  have cfg := gate_pack 33 f hf
  rw [← N_eq] at cfg
  rw [enc_eq_packN _ (fun j => f j - H) hpos, pos, plus, Int.toNat_natCast]
  exact congrArg (fun z : Nat => (z : Int)) cfg

#print axioms pos_eq
end Stitch.Packed
