import Fixed.Encoding

/-! Dense row-major input. The physical order is the first matrix followed
by the second matrix, with the column index varying fastest. A permutation
of an auxiliary game lets us reuse the parser theorems for Bit.encode.
That permutation is absent from the encoder and from program addresses. -/

namespace Stitch.Uniform
open Bit

variable {m n : ℕ}

private abbrev Key (m n : ℕ) := Bool × Fin m × Fin n

private def splitKey : Key m n ≃ (Fin m × Fin n) ⊕ (Fin m × Fin n) where
  toFun k := if k.1 then .inr k.2 else .inl k.2
  invFun := Sum.elim (fun p => (false,p)) (fun p => (true,p))
  left_inv := by rintro ⟨b,p⟩; cases b <;> rfl
  right_inv := by rintro (p | p) <;> rfl

private def rowMajor : Key m n ≃ Fin (Fintype.card (Key m n)) :=
  ((splitKey.trans (Equiv.sumCongr finProdFinEquiv finProdFinEquiv)).trans
    finSumFinEquiv).trans (finCongr (by simp [Key, two_mul]))

private theorem rowMajor_first (i : Fin m) (j : Fin n) :
    (rowMajor (false,i,j)).val = i.val*n+j.val := by
  change j.val + n*i.val = i.val*n+j.val
  ac_rfl

private theorem rowMajor_second (i : Fin m) (j : Fin n) :
    (rowMajor (true,i,j)).val = m*n+(i.val*n+j.val) := by
  change m*n + (j.val + n*i.val) = m*n+(i.val*n+j.val)
  ac_rfl

/-- Unary dimensions and width followed by signed binary rational fields. -/
def canonical (g : GamePair (Fin m) (Fin n)) : List Bool :=
  let val := fun k : Key m n => if k.1 then g.2 k.2.1 k.2.2 else g.1 k.2.1 k.2.2
  let w := Finset.univ.sup fun k => max (val k).num.natAbs.size (val k).den.size
  let head := fun a => List.replicate a true ++ [false]
  let keys := (List.finRange (Fintype.card (Key m n))).map rowMajor.symm
  head m ++ head n ++ head w ++ keys.flatMap fun k =>
    let q := val k
    (decide (q.num < 0)) :: (List.ofFn (BitVec.ofNat w q.num.natAbs).getLsb ++
      List.ofFn (BitVec.ofNat w q.den).getLsb)

/-- Recover the two arrays using their ordinary row-major addresses. -/
def readCanonical (m n : ℕ) (s : List Bool) : GamePair (Fin m) (Fin n) :=
  let a := (decode s).atSlot
  (fun i j => a (i.val*n+j.val), fun i j => a (m*n+(i.val*n+j.val)))

noncomputable section

private def perm : Equiv.Perm (Key m n) :=
  (Fintype.equivFin _).trans rowMajor.symm

private def reordered (g : GamePair (Fin m) (Fin n)) : GamePair (Fin m) (Fin n) :=
  (fun i j => entry g (perm (false,i,j)), fun i j => entry g (perm (true,i,j)))

variable (g : GamePair (Fin m) (Fin n))

private theorem entry_reordered (k : Key m n) :
    entry (reordered g) k = entry g (perm k) := by
  rcases k with ⟨b,p⟩
  cases b <;> rfl

private theorem width_reordered : fieldWidth (reordered g) = fieldWidth g := by
  let w := fun (q : ℚ) => max q.num.natAbs.size q.den.size
  apply le_antisymm
  · apply Finset.sup_le
    intro k _
    rw [entry_reordered]
    exact Finset.le_sup (f := fun t => w (entry g t)) (Finset.mem_univ _)
  · apply Finset.sup_le
    intro k _
    have h := Finset.le_sup (f := fun t => w (entry (reordered g) t))
      (Finset.mem_univ (perm.symm k))
    rw [entry_reordered, Equiv.apply_symm_apply] at h
    exact h

private theorem canonical_eq : canonical g = encode (reordered g) := by
  have h (k : Fin (Fintype.card (Key m n))) :
      writeField (field (reordered g) ((Fintype.equivFin _).symm k)) =
      writeField (field g (rowMajor.symm k)) := by
    simp only [field, entry_reordered, perm, Equiv.trans_apply, Equiv.apply_symm_apply]
    rw [width_reordered]
  unfold encode canonical
  simp only [Fintype.card_fin, width_reordered, List.flatMap_map]
  simp_rw [h]
  rfl

theorem canonical_length : (canonical g).length = inputSize g := by
  rw [canonical_eq, encode_length, inputSize, width_reordered]
  rfl

theorem canonical_dims : m + n ≤ (canonical g).length := by
  rw [canonical_length, inputSize, Fintype.card_fin, Fintype.card_fin]
  omega

theorem canonical_padding [NeZero m] [NeZero n] {l : ℕ} (h : Fixed.denseBits g ≤ l) :
    (canonical g).length ≤ Fixed.padding.eval l := by
  rw [canonical_length, ← encode_length]
  exact Fixed.padding_bound g h

theorem canonical_shape :
    (decode (canonical g)).rows = m ∧ (decode (canonical g)).cols = n ∧
    (decode (canonical g)).bits = fieldWidth g ∧ (decode (canonical g)).rest = [] := by
  rw [canonical_eq]
  simpa only [Fintype.card_fin, width_reordered] using decode_shape (reordered g)

theorem canonical_charge :
    (decode (canonical g)).charge ≤ decodeP.eval (canonical g).length := by
  rw [canonical_eq]
  exact decode_charge _

theorem canonical_reads : (decode (canonical g)).reads = (canonical g).length := by
  rw [canonical_eq]
  exact decode_reads _

theorem canonical_fits (i : ℕ) :
    Fits (canonical g).length ((decode (canonical g)).atSlot i : ℝ) := by
  rw [canonical_eq, encode_length, decode_slot]
  split
  · rename_i hi
    let u := reordered g
    let k := (Fintype.equivFin (Key m n)).symm ⟨i,hi⟩
    have hw : max (entry u k).num.natAbs.size (entry u k).den.size ≤ fieldWidth u :=
      Finset.le_sup (f := fun t =>
        max (entry u t).num.natAbs.size (entry u t).den.size) (Finset.mem_univ k)
    have ha := Nat.size_le.mp (le_trans (le_max_left _ _) hw)
    have hb := Nat.size_le.mp (le_trans (le_max_right _ _) hw)
    have h : Fits (fieldWidth u) (entry u k : ℝ) :=
      ⟨_,_,(entry u k).den_pos,ha.le,hb.le,Rat.cast_def _⟩
    exact h.up (by change fieldWidth u ≤ inputSize u; unfold inputSize; omega)
  · simpa using fits_zero (inputSize (reordered g))

private theorem lookup (k : Key m n) :
    (decode (canonical g)).atSlot (rowMajor k).val = entry g k := by
  rw [canonical_eq, decode_slot, dif_pos (rowMajor k).isLt, entry_reordered]
  simp [perm]

theorem lookupA (i : Fin m) (j : Fin n) :
    ((decode (canonical g)).atSlot (i.val*n+j.val) : ℝ) = (g.1 i j : ℝ) := by
  rw [← rowMajor_first i j, lookup]
  rfl

theorem lookupB (i : Fin m) (j : Fin n) :
    ((decode (canonical g)).atSlot (m*n+(i.val*n+j.val)) : ℝ) = (g.2 i j : ℝ) := by
  rw [← rowMajor_second i j, lookup]
  rfl

theorem readCanonical_canonical : readCanonical m n (canonical g) = g :=
  Prod.ext (funext fun i => funext fun j => Rat.cast_injective (α := ℝ) (lookupA g i j))
    (funext fun i => funext fun j => Rat.cast_injective (α := ℝ) (lookupB g i j))

theorem canonical_injective : Function.Injective (canonical (m := m) (n := n)) :=
  Function.LeftInverse.injective (f := canonical) (g := readCanonical m n) readCanonical_canonical

#print axioms canonical_injective
#print axioms lookupA
#print axioms lookupB
#print axioms canonical_fits
#print axioms canonical_padding

end
end Stitch.Uniform
