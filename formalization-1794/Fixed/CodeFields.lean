import Fixed.Code

/-!
Self-delimiting fields for formula trees. A unary length precedes each
little-endian integer magnitude. Seeds and gate positions use unary indices
with padding determined by the declared arity. Decoding a valid field
preserves every bit of the suffix.
-/

namespace Stitch.Fixed.Code

def unary (n : ℕ) : List Bool := List.replicate n true ++ [false]

def readUnary : List Bool → ℕ × List Bool
  | [] => (0, [])
  | false :: s => (0, s)
  | true :: s =>
    let r := readUnary s
    (r.1 + 1, r.2)

theorem length_unary (n : ℕ) : (unary n).length = n+1 := by
  simp [unary]

theorem read_unary (n : ℕ) (t : List Bool) : readUnary (unary n ++ t) = (n,t) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show unary (n+1) = true :: unary n by simp [unary, List.replicate_succ],
      List.cons_append, readUnary, ih]

private def magnitude (a : ℕ) : List Bool :=
  unary a.size ++ List.ofFn (BitVec.ofNat a.size a).getLsb

private def readMagnitude (s : List Bool) : ℕ × List Bool :=
  let r := readUnary s
  ((BitVec.ofBoolListLE (r.2.take r.1)).toNat, r.2.drop r.1)

private theorem bitvec_roundtrip {w : ℕ} (v : BitVec w) :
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

private theorem read_magnitude (a : ℕ) (t : List Bool) :
    readMagnitude (magnitude a ++ t) = (a,t) := by
  have first (s : List Bool) : (s ++ t).take s.length = s := by simp
  have last (s : List Bool) : (s ++ t).drop s.length = t := by simp
  let v := BitVec.ofNat a.size a
  have h := first (List.ofFn v.getLsb)
  have g := last (List.ofFn v.getLsb)
  rw [List.length_ofFn] at h g
  have lt : a < 2 ^ a.size := Nat.size_le.mp le_rfl
  unfold v at h g
  rw [readMagnitude, magnitude, List.append_assoc, read_unary]
  dsimp only
  rw [h, g, bitvec_roundtrip, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt]

def fraction (q : ℚ) : List Bool :=
  decide (q.num < 0) :: (magnitude q.num.natAbs ++ magnitude q.den)

def readFraction : List Bool → ℚ × List Bool
  | [] => (0, [])
  | b :: s =>
    let a := readMagnitude s
    let d := readMagnitude a.2
    ((if b then -(a.1 : ℚ) else (a.1 : ℚ)) / d.1, d.2)

theorem length_fraction (q : ℚ) :
    (fraction q).length = 3+2*(q.num.natAbs.size+q.den.size) := by
  simp only [fraction, magnitude, List.length_cons, List.length_append,
    List.length_ofFn, length_unary]
  omega

theorem read_fraction (q : ℚ) (t : List Bool) :
    readFraction (fraction q ++ t) = (q,t) := by
  have he (a : ℤ) : (if a < 0 then -(a.natAbs : ℚ) else (a.natAbs : ℚ)) = (a : ℚ) := by
    split
    · have h : (a.natAbs : ℤ) = -a := by omega
      rw [← Int.cast_natCast,h,Int.cast_neg, neg_neg]
    · have h : (a.natAbs : ℤ) = a := by omega
      rw [← Int.cast_natCast,h]
  simp only [fraction, List.cons_append, List.append_assoc, readFraction,
    read_magnitude, decide_eq_true_eq, he, Rat.num_div_den]

private def padded (n i : ℕ) : List Bool :=
  unary i ++ List.replicate (n-i) false

private def readPadded (n : ℕ) (s : List Bool) : ℕ × List Bool :=
  ((readUnary s).1, s.drop (n+1))

private theorem length_padded {n i : ℕ} (h : i ≤ n) : (padded n i).length = n+1 := by
  simp only [padded, List.length_append, List.length_replicate, length_unary]
  omega

private theorem read_padded {n i : ℕ} (h : i ≤ n) (t : List Bool) :
    readPadded n (padded n i ++ t) = (i,t) := by
  have last : (padded n i ++ t).drop (n+1) = t := by
    rw [← length_padded h]
    simp
  rw [readPadded, last, padded, List.append_assoc, read_unary]

def seed {n : ℕ} (i : Fin n) : List Bool := padded n i.val

def readSeed (n : ℕ) [NeZero n] (s : List Bool) : Fin n × List Bool :=
  let r := readPadded n s
  ((if h : r.1 < n then ⟨r.1,h⟩ else 0), r.2)

theorem length_seed {n : ℕ} (i : Fin n) : (seed i).length = n+1 :=
  length_padded i.isLt.le

theorem read_seed {n : ℕ} [NeZero n] (i : Fin n) (t : List Bool) :
    readSeed n (seed i ++ t) = (i,t) := by
  simp only [readSeed, seed, read_padded i.isLt.le, dif_pos i.isLt]

def projection {m n : ℕ} : Option (Fin m ⊕ Fin n) → List Bool
  | none => false :: false :: padded (m+n) 0
  | some (.inl i) => true :: false :: padded (m+n) i.val
  | some (.inr j) => true :: true :: padded (m+n) j.val

def readProjection (m n : ℕ) : List Bool → Option (Fin m ⊕ Fin n) × List Bool
  | a :: b :: s =>
    let r := readPadded (m+n) s
    let p := if a then
      if b then
        if h : r.1 < n then some (.inr (⟨r.1,h⟩ : Fin n)) else none
      else
        if h : r.1 < m then some (.inl (⟨r.1,h⟩ : Fin m)) else none
    else none
    (p,r.2)
  | _ => (none, [])

theorem length_projection {m n : ℕ} (p : Option (Fin m ⊕ Fin n)) :
    (projection p).length = 3+m+n := by
  rcases p with _ | (i | j)
  · rw [projection, List.length_cons, List.length_cons, length_padded (Nat.zero_le _)]
    omega
  · rw [projection, List.length_cons, List.length_cons, length_padded
      (show i.val ≤ m+n by omega)]
    omega
  · rw [projection, List.length_cons, List.length_cons, length_padded
      (show j.val ≤ m+n by omega)]
    omega

theorem read_projection {m n : ℕ} (p : Option (Fin m ⊕ Fin n)) (t : List Bool) :
    readProjection m n (projection p ++ t) = (p,t) := by
  rcases p with _ | (i | j)
  · simp [projection, readProjection, read_padded (Nat.zero_le _)]
  · simp [projection, readProjection, read_padded (show i.val ≤ m+n by omega), i.isLt]
  · simp [projection, readProjection, read_padded (show j.val ≤ m+n by omega), j.isLt]

end Stitch.Fixed.Code

