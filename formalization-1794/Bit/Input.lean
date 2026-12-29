import Bit.Width
import Mathlib.Data.Nat.Size
import Mathlib.Data.Finset.Lattice.Fold

/-! Dense rational input. Three unary fields with separators give the
two dimensions and the common magnitude width. Each entry carries one
sign bit followed by its numerator magnitude and positive denominator
in that many bits each. The two matrices use a common fixed ordering. -/

noncomputable section
namespace Stitch.Bit

variable {I J : Type} [Fintype I] [Fintype J] {L : ℕ}

abbrev GamePair (I J : Type) := (I → J → ℚ) × (I → J → ℚ)

def entry (g : GamePair I J) (k : Bool × I × J) : ℚ :=
  if k.1 then g.2 k.2.1 k.2.2 else g.1 k.2.1 k.2.2

def fieldWidth (g : GamePair I J) : ℕ :=
  Finset.univ.sup fun k =>
    max (entry g k).num.natAbs.size (entry g k).den.size

def inputSize (g : GamePair I J) : ℕ :=
  Fintype.card I + Fintype.card J + fieldWidth g + 3 +
    Fintype.card (Bool × I × J) * (1 + 2 * fieldWidth g)

private theorem entry_bound (g : GamePair I J) (k : Bool × I × J) :
    (entry g k).num.natAbs < 2 ^ fieldWidth g ∧ (entry g k).den < 2 ^ fieldWidth g := by
  rw [← Nat.size_le, ← Nat.size_le, ← max_le_iff]
  exact Finset.le_sup (f := fun t => max (entry g t).num.natAbs.size (entry g t).den.size)
    (Finset.mem_univ k)

/-- One indexed field of the physical data. -/
def field (g : GamePair I J) (k : Bool × I × J) :
    Bool × BitVec (fieldWidth g) × BitVec (fieldWidth g) :=
  (decide ((entry g k).num < 0), BitVec.ofNat _ (entry g k).num.natAbs,
    BitVec.ofNat _ (entry g k).den)

def readField {w : ℕ} (t : Bool × BitVec w × BitVec w) : ℚ :=
  (if t.1 then -(t.2.1.toNat : ℚ) else (t.2.1.toNat : ℚ)) / t.2.2.toNat

theorem read_field (g : GamePair I J) (k : Bool × I × J) :
    readField (field g k) = entry g k := by
  obtain ⟨ha,hb⟩ := entry_bound g k
  simp only [readField,field,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb,
    decide_eq_true_eq]
  have he (a : ℤ) : (if a < 0 then -(a.natAbs : ℚ) else (a.natAbs : ℚ)) = (a : ℚ) := by
    split
    · have h : (a.natAbs : ℤ) = -a := by omega
      rw [← Int.cast_natCast,h,Int.cast_neg, neg_neg]
    · have h : (a.natAbs : ℤ) = a := by omega
      rw [← Int.cast_natCast,h]
  rw [he, Rat.num_div_den]


def header (n : ℕ) : List Bool := List.replicate n true ++ [false]

def writeField {w : ℕ} (t : Bool × BitVec w × BitVec w) : List Bool :=
  t.1 :: (List.ofFn t.2.1.getLsb ++ List.ofFn t.2.2.getLsb)

private theorem fields_length (g : GamePair I J) (ks : List (Bool × I × J)) :
    (ks.flatMap fun k => writeField (field g k)).length = ks.length * (1 + 2 * fieldWidth g) := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons, Nat.add_mul, one_mul]
    simp only [writeField,List.length_cons,List.length_append,List.length_ofFn]
    omega

def encode (g : GamePair I J) : List Bool :=
  let ks := (List.finRange (Fintype.card (Bool × I × J))).map (Fintype.equivFin _).symm
  header (Fintype.card I) ++ header (Fintype.card J) ++ header (fieldWidth g) ++
    ks.flatMap fun k => writeField (field g k)

theorem encode_length (g : GamePair I J) : (encode g).length = inputSize g := by
  simp only [encode, List.length_append, fields_length, List.length_map, List.length_finRange,
    header, List.length_replicate, List.length_singleton, inputSize]
  omega

private theorem bits_eq {w : ℕ} {a b : BitVec w}
    (h : List.ofFn a.getLsb = List.ofFn b.getLsb) : a = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have ha : i < (List.ofFn a.getLsb).length := by simpa
  have hb : i < (List.ofFn b.getLsb).length := by simpa
  have hp := congrArg (fun t : List Bool => t[i]?) h
  change a.getLsb ⟨i, hi⟩ = b.getLsb ⟨i, hi⟩
  simpa only [List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb,
    List.getElem_ofFn, Option.some.injEq] using hp

private theorem read_same {v w : ℕ} {t : Bool × BitVec v × BitVec v}
    {s : Bool × BitVec w × BitVec w} (hw : v = w) (he : writeField t = writeField s) :
    readField t = readField s := by
  subst w
  obtain ⟨ha,hbc⟩ := List.cons.inj he
  obtain ⟨hb,hc⟩ := List.append_inj hbc (by simp)
  unfold readField
  rw [ha,bits_eq hb,bits_eq hc]

private theorem fields_eq {g h : GamePair I J} (hw : fieldWidth g = fieldWidth h)
    (ks : List (Bool × I × J))
    (he : (ks.flatMap fun k => writeField (field g k)) =
      (ks.flatMap fun k => writeField (field h k))) (k : Bool × I × J)
    (hk : k ∈ ks) : entry g k = entry h k := by
  induction ks with
  | nil => simp at hk
  | cons p ks ih =>
    rw [List.flatMap_cons,List.flatMap_cons] at he
    obtain ⟨e,es⟩ := List.append_inj he (by simp [writeField,hw])
    rcases List.mem_cons.mp hk with eq | mem
    · subst k
      simpa only [read_field] using read_same hw e
    · exact ih es mem

theorem encode_injective : Function.Injective (encode (I := I) (J := J)) := by
  intro g h he
  have hs := congrArg List.length he
  rw [encode_length,encode_length,inputSize,inputSize] at hs
  have hw : fieldWidth g = fieldWidth h := by
    rcases le_total (fieldWidth g) (fieldWidth h) with hl|hl
    · have := Nat.mul_le_mul_left (Fintype.card (Bool × I × J))
        (show 1+2*fieldWidth g ≤ 1+2*fieldWidth h by omega)
      omega
    · have := Nat.mul_le_mul_left (Fintype.card (Bool × I × J))
        (show 1+2*fieldWidth h ≤ 1+2*fieldWidth g by omega)
      omega
  unfold encode at he
  have e := List.append_inj_right he (by rw [hw])
  have hi (k : Bool × I × J) : entry g k = entry h k := by
    refine fields_eq hw _ e _ (List.mem_map.mpr ?_)
    exact ⟨Fintype.equivFin _ k, List.mem_finRange _, Equiv.symm_apply_apply _ k⟩
  exact Prod.ext (funext fun i => funext fun j => hi (false,i,j))
    (funext fun i => funext fun j => hi (true,i,j))

def Family (I J : Type) [Fintype I] [Fintype J] (L : ℕ) :=
  {g : GamePair I J // inputSize g ≤ L}

def matrixA (x : Family I J L) (i : I) (j : J) : ℝ := x.1.1 i j
def matrixB (x : Family I J L) (i : I) (j : J) : ℝ := x.1.2 i j

def machine (S : Solver) (N : ℕ) : Model (Family I J L) where
  n := N + 5000 + 2 * L
  big := by omega
  S := S
  input i x :=
    if h : i < Fintype.card (Bool × I × J) then
      readField (field x.1 ((Fintype.equivFin _).symm ⟨i,h⟩))
    else 0

theorem dims [Nonempty (Family I J L)] : Fintype.card I + Fintype.card J ≤ L := by
  obtain ⟨x⟩ := ‹Nonempty (Family I J L)›
  have h := x.2
  unfold inputSize at h
  omega

private theorem slots (x : Family I J L) : Fintype.card (Bool × I × J) ≤ L := by
  have h := x.2
  unfold inputSize at h
  rw [Nat.mul_add, Nat.mul_one] at h
  omega

theorem input_width (S : Solver) (N : ℕ) :
    ∀ i, i < (machine (I := I) (J := J) (L := L) S N).n →
      ∀ x : Family I J L, Fits (N+5000+2*L) ((machine S N).input i x) := by
  intro i _ x
  simp only [machine]
  split
  · rw [read_field]
    have hx := x.2
    unfold inputSize at hx
    have he (k : Bool × I × J) : Fits (fieldWidth x.1) (entry x.1 k : ℝ) := by
      obtain ⟨ha,hb⟩ := entry_bound x.1 k
      exact ⟨_,_,(entry x.1 k).den_pos,ha.le,hb.le,Rat.cast_def _⟩
    exact (he _).up (by omega)
  · exact fits_zero _

private theorem atom_entry (S : Solver) (N : ℕ) (k : Bool × I × J) :
    Calc (machine (I := I) (J := J) (L := L) S N) 0 (fun x => (entry x.1 k : ℝ)) := by
  by_cases h : Nonempty (Family I J L)
  · obtain ⟨x⟩ := h
    let i := Fintype.equivFin (Bool × I × J) k
    have hi := i.isLt
    have hs := slots x
    have hn : i.val < (machine (I := I) (J := J) (L := L) S N).n := by
      simp only [machine]
      omega
    apply (Calc.atom i.val hn).congr
    intro g
    simp only [machine,dif_pos hi,read_field]
    simp [i]
  · exact zero.congr fun x => (h ⟨x⟩).elim

theorem atom_A (S : Solver) (N : ℕ) :
    Mat (machine S N) 0 (matrixA (I := I) (J := J) (L := L)) :=
  fun i j => atom_entry S N (false,i,j)

theorem atom_B (S : Solver) (N : ℕ) :
    Mat (machine S N) 0 (matrixB (I := I) (J := J) (L := L)) :=
  fun i j => atom_entry S N (true,i,j)

#print axioms encode_injective
#print axioms encode_length
#print axioms input_width
#print axioms atom_A
#print axioms atom_B
end Stitch.Bit
end
