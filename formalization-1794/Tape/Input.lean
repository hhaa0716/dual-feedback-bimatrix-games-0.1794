import Tape.InputBits
import Tape.InputOrder
import Uniform.Address

/-! Reading an input coordinate from the actual binary game stream. Three
unary fields precede fixed-width blocks. Each block consists of one sign
bit and two little-endian magnitudes. A missing block represents 0/1. -/
namespace Stitch.Tape
open Bit

private def Good (w : ℕ) (s : W) (q : ℚ) : Prop :=
  ofBits (s.tail.take w) = q.num.natAbs ∧
    (s.head?.getD false = true ↔ q.num < 0) ∧
    (if s = [] then 1 else ofBits ((s.tail.drop w).take w)) = q.den

private theorem empty_good (w : ℕ) : Good w [] 0 := by
  simp [Good, ofBits]

variable {m n : ℕ}

private theorem read_good (g : GamePair (Fin m) (Fin n))
    (k : Bool × Fin m × Fin n) (t : W) :
    Good (fieldWidth g) (writeField (field g k) ++ t) (entry g k) := by
  let q := entry g k
  let w := fieldWidth g
  have hw : max q.num.natAbs.size q.den.size ≤ w :=
    Finset.le_sup (f := fun j =>
      max (entry g j).num.natAbs.size (entry g j).den.size) (Finset.mem_univ k)
  have ha := Nat.size_le.mp (le_trans (le_max_left _ _) hw)
  have hb := Nat.size_le.mp (le_trans (le_max_right _ _) hw)
  let a := List.ofFn (BitVec.ofNat w q.num.natAbs).getLsb
  let b := List.ofFn (BitVec.ofNat w q.den).getLsb
  have la : a.length = w := List.length_ofFn
  have lb : b.length = w := List.length_ofFn
  change Good w ((decide (q.num < 0) :: (a ++ b)) ++ t) q
  simp only [Good, List.cons_append, List.append_assoc, List.tail_cons, List.head?_cons,
    Option.getD_some, decide_eq_true_eq, List.cons_ne_nil, if_false]
  rw [← la, List.take_left, List.drop_left, la, ← lb, List.take_left]
  simp only [a,b,ofBits_lsb,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb,
    and_self]

private theorem read_table (g : GamePair (Fin m) (Fin n))
    (keys : List (Bool × Fin m × Fin n)) (i : ℕ) :
    Good (fieldWidth g) ((keys.flatMap fun k => writeField (field g k)).drop
      (i*(1+2*fieldWidth g))) ((keys[i]?.map (entry g)).getD 0) := by
  induction keys generalizing i with
  | nil => simpa using empty_good (fieldWidth g)
  | cons k ks ih =>
    rw [List.flatMap_cons]
    cases i with
    | zero =>
      rw [Nat.zero_mul, List.drop_zero]
      exact read_good g k _
    | succ i =>
      have hw : (writeField (field g k)).length = 1 + 2*fieldWidth g := by
        simp only [writeField, List.length_cons, List.length_append, List.length_ofFn]
        omega
      rw [Nat.succ_mul, Nat.add_comm, ← List.drop_drop, ← hw, List.drop_left, hw]
      exact ih i

private noncomputable def payload (g : GamePair (Fin m) (Fin n)) : W :=
  let ks := (List.finRange (Fintype.card (Bool × Fin m × Fin n))).map (Fintype.equivFin _).symm
  ks.flatMap fun k => writeField (field g k)

private theorem payload_good (g : GamePair (Fin m) (Fin n)) (i : ℕ) :
    Good (fieldWidth g) ((payload g).drop (i*(1+2*fieldWidth g)))
      ((Bit.decode (encode g)).atSlot i) := by
  let l := List.finRange (Fintype.card (Bool × Fin m × Fin n))
  have h := read_table g (l.map (Fintype.equivFin _).symm) i
  rw [decode_slot]
  by_cases hi : i < Fintype.card (Bool × Fin m × Fin n)
  · have h' : i < l.length := by simpa [l] using hi
    rw [dif_pos hi]
    simp only [List.getElem?_map, List.getElem?_eq_getElem h', Option.map_some,
      Option.getD_some, l, List.getElem_finRange] at h
    exact h
  · have h' : l.length ≤ i := by simpa [l] using Nat.le_of_not_lt hi
    rw [dif_neg hi]
    simp only [List.getElem?_map, List.getElem?_eq_none h', Option.map_none,
      Option.getD_none] at h
    exact h

variable {X : Type} {E : X → W}

private theorem atom_encoded {r c : X → ℕ}
    (a : ∀ x, GamePair (Fin (r x)) (Fin (c x))) {i : X → ℕ}
    (h : P E (fun x => encode (a x))) (hi : U E i) :
    Q E (fun x => (Bit.decode (encode (a x))).atSlot (i x)) := by
  have hh : P E (fun x => Fixed.Code.unary (r x) ++
      (Fixed.Code.unary (c x) ++ (Fixed.Code.unary (fieldWidth (a x)) ++ payload (a x)))) := by
    refine h.congr (fun x => ?_)
    simp only [encode, Fintype.card_fin, List.append_assoc]
    rfl
  obtain ⟨hw,ht⟩ := hh.unary.2.unary.2.unary
  have hs := ht.drop (hi.mul ((U.const 1).add ((U.const 2).mul hw)))
  have good (x) := payload_good (a x) (i x)
  exact ⟨⟨B.congr (B.ofBits (hs.tail.take hw)) (fun x => (good x).1),
    D.congr hs.head.eq_true (fun x => (good x).2.1)⟩,
    B.congr (B.ite hs.empty (B.const 1) (B.ofBits ((hs.tail.drop hw).take hw)))
      (fun x => (good x).2.2)⟩

/-- All addresses are allowed. Beyond the table the parser returns zero. -/
theorem Q.atom {x : X → Uniform.Instance} {i : X → ℕ}
    (h : P E (fun a => Uniform.canonical (x a).g)) (hi : U E i) :
    Q E (fun a => (Bit.decode (Uniform.canonical (x a).g)).atSlot (i a)) := by
  choose g hg using fun a => canonical_encoded (x a).g
  exact (atom_encoded g (h.congr hg) hi).congr (fun a => by rw [hg a])

#print axioms Q.atom
end Stitch.Tape
