import Bit.Writer

/-!
Concatenated output for a pair of distributions. The decoder is given
the two game dimensions. Each data bit is followed by a continuation
bit. A zero continuation bit marks the end of the coordinate.
-/

namespace Stitch.Bit

private def frame : List Bool → List Bool
  | [] => []
  | a :: l => a :: (!l.isEmpty) :: frame l

private def unframe : List Bool → List Bool × List Bool
  | a :: true :: l =>
    let t := unframe l
    (a :: t.1, t.2)
  | a :: false :: l => ([a], l)
  | _ => ([], [])

private theorem unframe_append (s t : List Bool) (h : s ≠ []) :
    unframe (frame s ++ t) = (s,t) := by
  induction s with
  | nil => contradiction
  | cons a s ih =>
    cases s with
    | nil => rfl
    | cons b s =>
      change unframe (a :: true :: (frame (b::s) ++ t)) = _
      rw [unframe, ih (by simp)]

private theorem frame_length (s : List Bool) : (frame s).length = 2*s.length := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rw [frame, List.length_cons, List.length_cons, List.length_cons, ih]
    omega

private def splitWords : ℕ → List Bool → List (List Bool)
  | 0, _ => []
  | n+1, stream =>
    let r := unframe stream
    r.1 :: splitWords n r.2

private theorem split_join (l : List (List Bool)) (h : ∀ u ∈ l, u ≠ []) :
    splitWords l.length (l.flatMap frame) = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.length_cons, List.flatMap_cons, splitWords, unframe_append _ _ (h a (by simp))]
    exact congrArg (a :: ·) (ih fun u hu => h u (List.mem_cons_of_mem a hu))

private theorem join_length (l : List (List Bool)) :
    (l.flatMap frame).length = 2*(l.map List.length).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, frame_length, ih, List.map_cons,
      List.sum_cons, Nat.left_distrib]

/-- Emit framed canonical fractions in the order of the two arrays. -/
def ratStream {m n : ℕ} (p : Fin m → ℚ) (q : Fin n → ℚ) : List Bool :=
  (List.ofFn (fun k => ratWire (p k)) ++ List.ofFn (fun k => ratWire (q k))).flatMap frame

noncomputable section

variable {I J X : Type} [Fintype I] [Fintype J]

private def words (p : Game.Dist I) : List (List Bool) :=
  List.ofFn fun k => wire (p.w ((Fintype.equivFin I).symm k))

private theorem words_nonempty (p : Game.Dist I) (s : List Bool) (h : s ∈ words p) :
    s ≠ [] := by
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp h
  simp [wire]

private theorem words_size (p : Game.Dist I) :
    ((words p).map List.length).sum = ∑ i, (wire (p.w i)).length := by
  rw [words, List.map_ofFn, List.sum_ofFn]
  exact Fintype.sum_equiv (Fintype.equivFin I).symm _ _ (fun _ => rfl)

/-- A single bit string containing first the row, then the column strategy. -/
def stream (p : Game.Dist I) (q : Game.Dist J) : List Bool :=
  (words p ++ words q).flatMap frame

theorem ratStream_eq {p : Game.Dist I} {q : Game.Dist J}
    {u : Fin (Fintype.card I) → ℚ} {v : Fin (Fintype.card J) → ℚ}
    (hu : ∀ i, (u i : ℝ) = p.w ((Fintype.equivFin I).symm i))
    (hv : ∀ j, (v j : ℝ) = q.w ((Fintype.equivFin J).symm j)) :
    ratStream u v = stream p q := by
  unfold ratStream stream words
  simp only [← hu,← hv,wire_rat]

private theorem split_stream (p : Game.Dist I) (q : Game.Dist J) :
    splitWords (Fintype.card I + Fintype.card J) (stream p q) = words p ++ words q := by
  have hl : (words p ++ words q).length = Fintype.card I + Fintype.card J := by
    simp [words]
  rw [← hl, stream]
  refine split_join _ (fun s h => ?_)
  exact (List.mem_append.mp h).elim (words_nonempty p s) (words_nonempty q s)

private def fieldAt (l : List (List Bool)) (i : I) : ℚ :=
  readWire (l[(Fintype.equivFin I i).val]?.getD [])

private theorem fieldAt_words (p : Game.Dist I) (i : I) :
    fieldAt (words p) i = readWire (wire (p.w i)) := by
  simp [fieldAt, words, (Fintype.equivFin I i).isLt]

def getLeft (s : List Bool) (i : I) : ℚ :=
  fieldAt ((splitWords (Fintype.card I + Fintype.card J) s).take (Fintype.card I)) i

def getRight (s : List Bool) (j : J) : ℚ :=
  fieldAt ((splitWords (Fintype.card I + Fintype.card J) s).drop (Fintype.card I)) j


theorem ChargedPair.stream {M : Model X} {C : Contract M.S}
    {x : X → Game.Dist I} {y : X → Game.Dist J} {b : ℕ}
    (h : ChargedPair M C x y b) (z : X) :
    (∀ i, (getLeft (I := I) (J := J) (stream (x z) (y z)) i : ℝ) = (x z).w i) ∧
    (∀ j, (getRight (I := I) (J := J) (stream (x z) (y z)) j : ℝ) = (y z).w j) ∧
    (stream (x z) (y z)).length ≤ 2*b := by
  obtain ⟨⟨ha,hb⟩,hlen⟩ := h.binary z
  have hw : (words (x z)).length = Fintype.card I := by simp [words]
  refine ⟨fun i => ?_, fun j => ?_, ?_⟩
  · rw [getLeft, split_stream, ← hw, List.take_left, fieldAt_words]
    exact ha i
  · rw [getRight, split_stream, ← hw, List.drop_left, fieldAt_words]
    exact hb j
  · rw [Stitch.Bit.stream, join_length, List.map_append, List.sum_append, words_size, words_size]
    exact Nat.mul_le_mul_left _ hlen

#print axioms ChargedPair.stream
end
end Stitch.Bit
