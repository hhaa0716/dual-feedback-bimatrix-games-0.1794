import Bit.Input
import Bit.Contract

/-!
A sequential parser for the dense input bit string. It reads three unary
headers and then the sign and both little-endian magnitudes of every entry.
The raw fields are retained in the ordering used by the input gates.
The parser counts bit reads. A separate polynomial bound also charges a
cubic arithmetic tariff per read and for the header operations. No claim
about implementation-specific runtime or malformed inputs is needed.
-/

namespace Stitch.Bit

private structure Scan (α : Type) where
  val : α
  rest : List Bool
  reads : ℕ

private def unary : List Bool → Scan ℕ
  | [] => ⟨0, [], 0⟩
  | false :: s => ⟨0, s, 1⟩
  | true :: s =>
    let r := unary s
    ⟨r.val + 1, r.rest, r.reads + 1⟩

private def pull : ℕ → List Bool → Scan (List Bool)
  | 0, s => ⟨[], s, 0⟩
  | _+1, [] => ⟨[], [], 0⟩
  | n+1, b :: s =>
    let r := pull n s
    ⟨b :: r.val, r.rest, r.reads + 1⟩

structure RawField where
  sign : Bool
  numerator : List Bool
  denominator : List Bool

def RawField.value (f : RawField) : ℚ :=
  let a := (BitVec.ofBoolListLE f.numerator).toNat
  let b := (BitVec.ofBoolListLE f.denominator).toNat
  (if f.sign then -(a : ℚ) else (a : ℚ)) / (b : ℚ)

private def records (w : ℕ) : ℕ → List Bool → Scan (List RawField)
  | 0, s => ⟨[], s, 0⟩
  | _+1, [] => ⟨[], [], 0⟩
  | n+1, b :: s =>
    let u := pull w s
    let v := pull w u.rest
    let t := records w n v.rest
    ⟨⟨b, u.val, v.val⟩ :: t.val, t.rest, t.reads + (1 + (u.reads + v.reads))⟩

structure Parsed where
  rows : ℕ
  cols : ℕ
  bits : ℕ
  data : List RawField
  rest : List Bool
  reads : ℕ

def decode (s : List Bool) : Parsed :=
  let m := unary s
  let n := unary m.rest
  let w := unary n.rest
  let d := records w.val (2 * (m.val * n.val)) w.rest
  ⟨m.val, n.val, w.val, d.val, d.rest, m.reads + n.reads + w.reads + d.reads⟩

def Parsed.atSlot (p : Parsed) (i : ℕ) : ℚ := (p.data[i]?.map RawField.value).getD 0

/-- Charge the same cubic upper envelope at every bit read and four more
times for setting up the dimensions, count, and field width. -/
def Parsed.charge (p : Parsed) : ℕ :=
  (p.reads + 4) * (100 * (2 * (p.rows + p.cols + p.bits) + 4)^3)

noncomputable def decodeP : Polynomial ℕ :=
  (Polynomial.X + 4) * (100 * (2 * Polynomial.X + 4)^3)

private theorem unary_header (n : ℕ) (s : List Bool) :
    unary (header n ++ s) = ⟨n, s, n+1⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show header (n+1) = true :: header n by simp [header, List.replicate_succ],
      List.cons_append, unary, ih]

private theorem pull_append (b s : List Bool) :
    pull b.length (b ++ s) = ⟨b, s, b.length⟩ := by
  induction b with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons, List.cons_append, pull, ih]

private theorem pull_bits {w : ℕ} (v : BitVec w) (s : List Bool) :
    pull w (List.ofFn v.getLsb ++ s) = ⟨List.ofFn v.getLsb, s, w⟩ := by
  simpa only [List.length_ofFn] using pull_append (List.ofFn v.getLsb) s

private def raw {w : ℕ} (f : Bool × BitVec w × BitVec w) : RawField :=
  ⟨f.1, List.ofFn f.2.1.getLsb, List.ofFn f.2.2.getLsb⟩

private theorem magnitude {w : ℕ} (v : BitVec w) :
    (BitVec.ofBoolListLE (List.ofFn v.getLsb)).toNat = v.toNat := by
  have h : (List.ofFn v.getLsb).length = w := List.length_ofFn
  suffices (BitVec.ofBoolListLE (List.ofFn v.getLsb)).cast h = v by
    simpa using congrArg BitVec.toNat this
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hl : i < (List.ofFn v.getLsb).length := by simpa
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD,
    List.getElem?_eq_getElem hl, Option.getD_some, List.getElem_ofFn]
  rfl

private theorem raw_value {w : ℕ} (f : Bool × BitVec w × BitVec w) :
    (raw f).value = readField f := by
  simp only [raw, RawField.value, magnitude, readField]

noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] {L : ℕ}

private theorem records_fields (g : GamePair I J) (ks : List (Bool × I × J)) :
    records (fieldWidth g) ks.length (ks.flatMap fun k => writeField (field g k)) =
    ⟨ks.map (fun k => raw (field g k)), [], ks.length * (1 + 2 * fieldWidth g)⟩ := by
  induction ks with
  | nil => simp [records]
  | cons k ks ih =>
    rw [List.length_cons, List.flatMap_cons, writeField, List.cons_append, List.append_assoc,
      records, pull_bits, pull_bits, ih, List.map_cons, Nat.succ_mul ks.length, two_mul]
    rfl

private def slotsOf (I J : Type) [Fintype I] [Fintype J] : List (Bool × I × J) :=
  (List.finRange (Fintype.card (Bool × I × J))).map (Fintype.equivFin _).symm

private theorem decode_encode (g : GamePair I J) :
    decode (encode g) =
      ⟨Fintype.card I, Fintype.card J, fieldWidth g,
        (slotsOf I J).map (fun k => raw (field g k)), [], inputSize g⟩ := by
  have h := records_fields g (slotsOf I J)
  rw [show (slotsOf I J).length = Fintype.card (Bool × I × J) by simp [slotsOf]] at h
  have hm : Fintype.card (Bool × I × J) = 2 * (Fintype.card I * Fintype.card J) := by
    simp
  have he : Fintype.card I + 1 + (Fintype.card J + 1) + (fieldWidth g + 1) =
      Fintype.card I + Fintype.card J + fieldWidth g + 3 := by omega
  unfold decode encode
  simp only [List.append_assoc, unary_header, ← hm, he]
  simpa only [slotsOf, inputSize] using congrArg (fun d : Scan (List RawField) =>
    Parsed.mk (Fintype.card I) (Fintype.card J) (fieldWidth g) d.val d.rest
      (Fintype.card I + Fintype.card J + fieldWidth g + 3 + d.reads)) h

theorem decode_reads (g : GamePair I J) :
    (decode (encode g)).reads = (encode g).length := by
  rw [decode_encode, encode_length]

theorem decode_shape (g : GamePair I J) :
    (decode (encode g)).rows = Fintype.card I ∧ (decode (encode g)).cols = Fintype.card J ∧
    (decode (encode g)).bits = fieldWidth g ∧ (decode (encode g)).rest = [] := by
  simp [decode_encode]

theorem decode_charge (g : GamePair I J) :
    (decode (encode g)).charge ≤ decodeP.eval (encode g).length := by
  simp only [Parsed.charge, decode_encode, encode_length]
  have h : Fintype.card I + Fintype.card J + fieldWidth g ≤ inputSize g := by
    unfold inputSize
    omega
  simp only [decodeP, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_ofNat]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))


theorem decode_slot (g : GamePair I J) (i : ℕ) :
    (decode (encode g)).atSlot i =
      if h : i < Fintype.card (Bool × I × J) then
        entry g ((Fintype.equivFin _).symm ⟨i,h⟩) else 0 := by
  rw [decode_encode]
  by_cases hi : i < Fintype.card (Bool × I × J)
  · rw [dif_pos hi]
    have h : i < (List.finRange (Fintype.card (Bool × I × J))).length := by simpa using hi
    simp only [Parsed.atSlot, slotsOf, List.getElem?_map, List.getElem?_eq_getElem h,
      List.getElem_finRange, Option.map_some, Option.getD_some, raw_value, read_field]
    rfl
  · rw [dif_neg hi]
    have h : (List.finRange (Fintype.card (Bool × I × J))).length ≤ i := by
      simpa using Nat.le_of_not_lt hi
    simp only [Parsed.atSlot, slotsOf, List.getElem?_map, List.getElem?_eq_none h,
      Option.map_none, Option.getD_none]

theorem decode_machine (S : Solver) (N : ℕ) (x : Family I J L) (i : ℕ) :
    ((decode (encode x.1)).atSlot i : ℝ) = (machine S N).input i x := by
  simp only [decode_slot, machine]
  split <;> simp [read_field]

def decodedGame (s : List Bool) : GamePair I J :=
  let p := decode s
  let f := fun (k : Bool × I × J) => p.atSlot (Fintype.equivFin _ k).val
  (fun i j => f (false,i,j), fun i j => f (true,i,j))

theorem decode_game (g : GamePair I J) : decodedGame (encode g) = g := by
  have h (k : Bool × I × J) :
      (decode (encode g)).atSlot (Fintype.equivFin _ k).val = entry g k := by
    rw [decode_slot, dif_pos (Fintype.equivFin _ k).isLt]
    simp
  exact Prod.ext (funext fun i => funext fun j => h (false,i,j))
    (funext fun i => funext fun j => h (true,i,j))

#print axioms decode_game
#print axioms decode_machine
#print axioms decode_reads
#print axioms decode_charge

end
end Stitch.Bit
