import Fixed.CodeFields
import Fixed.CodeVector

/-! Prefix coding for rational formulas. The evaluator never reads a
real-valued parameter from the bit string. The parser is total on all
strings and specified here on well-formed prefixes. -/
namespace Stitch.Fixed.Code

def encode (c : Code) : List Bool :=
  match c with
  | .atom i => false :: false :: false :: false ::
      (unary i)
  | .lit q => false :: false :: false :: true ::
      (fraction q)
  | .add u v => false :: false :: true :: false ::
      (u.encode ++ v.encode)
  | .sub u v => false :: false :: true :: true ::
      (u.encode ++ v.encode)
  | .mul u v => false :: true :: false :: false ::
      (u.encode ++ v.encode)
  | .div u v => false :: true :: false :: true ::
      (u.encode ++ v.encode)
  | .branch u v w z => false :: true :: true :: false ::
      (u.encode ++ v.encode ++ w.encode ++ z.encode)
  | .total n f => false :: true :: true :: true ::
      (unary n ++ pack (fun i => (f i).encode))
  | @Code.best n _ k f => true :: false :: false :: false ::
      (unary n ++ seed k ++ pack (fun i => (f i).encode))
  | @Code.lp m n _ _ p f => true :: false :: false :: true ::
      (unary m ++ unary n ++ projection p ++ pack (fun i => pack (fun j => (f i j).encode)))

theorem encode_length (c : Code) : c.encode.length = c.size := by
  induction c <;>
    simp only [encode, size, List.length_cons, List.length_append, length_unary,
      length_fraction, length_seed, length_projection, length_pack, *] <;> omega

private def bad : Code × List Bool := (.atom 0, [])

private def parseBest (rd : List Bool → Code × List Bool) (n : ℕ)
    (s : List Bool) : Code × List Bool :=
  if hn : n ≠ 0 then
    letI : NeZero n := ⟨hn⟩
    let k := readSeed n s
    let a := parseVec rd n k.2
    (.best n k.1 a.1, a.2)
  else bad

private def parseMatrix (rd : List Bool → Code × List Bool) (m n : ℕ)
    (s : List Bool) : Code × List Bool :=
  if h : m ≠ 0 ∧ n ≠ 0 then
    letI : NeZero m := ⟨h.1⟩
    letI : NeZero n := ⟨h.2⟩
    let p := readProjection m n s
    let a := parseVec (parseVec rd n) m p.2
    (.lp m n p.1 a.1, a.2)
  else bad

def read : ℕ → List Bool → Code × List Bool
  | 0, _ => bad
  | fuel + 1, s =>
    match s with
    | false :: false :: false :: false :: t =>
      let a := readUnary t
      (.atom a.1, a.2)
    | false :: false :: false :: true :: t =>
      let a := readFraction t
      (.lit a.1, a.2)
    | false :: false :: true :: false :: t =>
      let a := read fuel t
      let b := read fuel a.2
      (.add a.1 b.1, b.2)
    | false :: false :: true :: true :: t =>
      let a := read fuel t
      let b := read fuel a.2
      (.sub a.1 b.1, b.2)
    | false :: true :: false :: false :: t =>
      let a := read fuel t
      let b := read fuel a.2
      (.mul a.1 b.1, b.2)
    | false :: true :: false :: true :: t =>
      let a := read fuel t
      let b := read fuel a.2
      (.div a.1 b.1, b.2)
    | false :: true :: true :: false :: t =>
      let a := read fuel t
      let b := read fuel a.2
      let c := read fuel b.2
      let d := read fuel c.2
      (.branch a.1 b.1 c.1 d.1, d.2)
    | false :: true :: true :: true :: t =>
      let n := readUnary t
      let a := parseVec (read fuel) n.1 n.2
      (.total n.1 a.1, a.2)
    | true :: false :: false :: false :: t =>
      let n := readUnary t
      parseBest (read fuel) n.1 n.2
    | true :: false :: false :: true :: t =>
      let m := readUnary t
      let n := readUnary m.2
      parseMatrix (read fuel) m.1 n.1 n.2
    | _ => bad

def decode (s : List Bool) : Code := (read s.length s).1

private theorem each {n : ℕ} (w : Fin n → ℕ) (i : Fin n) : w i ≤ ∑ j, w j :=
  Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem read_append (c : Code) {fuel : ℕ} (h : c.size ≤ fuel) (t : List Bool) :
    read fuel (c.encode ++ t) = (c,t) := by
  induction fuel generalizing c t with
  | zero => cases c <;> rw [size] at h <;> omega
  | succ fuel ih =>
    cases c with
    | atom i => simp only [encode, List.cons_append, read, read_unary]
    | lit q => simp only [encode, List.cons_append, read, read_fraction]
    | add u v =>
      rw [size] at h
      simp only [encode, List.cons_append, List.append_assoc, read,
        ih u (by omega), ih v (by omega)]
    | sub u v =>
      rw [size] at h
      simp only [encode, List.cons_append, List.append_assoc, read,
        ih u (by omega), ih v (by omega)]
    | mul u v =>
      rw [size] at h
      simp only [encode, List.cons_append, List.append_assoc, read,
        ih u (by omega), ih v (by omega)]
    | div u v =>
      rw [size] at h
      simp only [encode, List.cons_append, List.append_assoc, read,
        ih u (by omega), ih v (by omega)]
    | branch u v w z =>
      rw [size] at h
      simp only [encode, List.cons_append, List.append_assoc, read,
        ih u (by omega), ih v (by omega), ih w (by omega), ih z (by omega)]
    | total n f =>
      rw [size] at h
      have hh (i : Fin n) : (f i).size ≤ fuel := by
        have := each (fun j => (f j).size) i
        omega
      have hv := parse_pack (read fuel) (fun i => (f i).encode) f
        (fun i => ih (f i) (hh i)) t
      simp only [encode, List.cons_append, List.append_assoc]
      rw [read, read_unary]
      simp only [hv]
    | @best n hn k f =>
      rw [size] at h
      have hh (i : Fin n) : (f i).size ≤ fuel := by
        have := each (fun j => (f j).size) i
        omega
      have hv := parse_pack (read fuel) (fun i => (f i).encode) f
        (fun i => ih (f i) (hh i)) t
      simp only [encode, List.cons_append, List.append_assoc]
      rw [read, read_unary]
      simp only [parseBest, dif_pos (NeZero.ne n), read_seed, hv]
    | @lp m n hm hn p f =>
      rw [size] at h
      have hh (i : Fin m) (j : Fin n) : (f i j).size ≤ fuel := by
        have := each (fun k => ∑ l, (f k l).size) i
        have := each (fun l => (f i l).size) j
        omega
      have hv := parse_pack (parseVec (read fuel) n)
        (fun i => pack (fun j => (f i j).encode)) f
        (fun i => parse_pack (read fuel) (fun j => (f i j).encode) (f i)
          (fun j => ih (f i j) (hh i j))) t
      simp only [encode, List.cons_append, List.append_assoc]
      rw [read, read_unary]
      dsimp only
      rw [read_unary]
      simp only [parseMatrix, dif_pos (And.intro (NeZero.ne m) (NeZero.ne n)), read_projection, hv]

theorem decode_encode (c : Code) : decode c.encode = c := by
  have h := read_append c (encode_length c).symm.le []
  simp only [List.append_nil] at h
  exact congrArg Prod.fst h

theorem encode_injective : Function.Injective encode :=
  Function.LeftInverse.injective decode_encode

#print axioms decode_encode
end Stitch.Fixed.Code
