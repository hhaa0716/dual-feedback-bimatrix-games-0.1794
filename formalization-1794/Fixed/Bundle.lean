import Fixed.Advice

/-! One advice string per input length cap. Over canonical finite action
sets all admissible dimensions fit in the square table indexed by the cap.
Each entry is a self-delimiting serialized circuit. The universal evaluator
reads the dimensions from the game, never from a separate auxiliary input.
The existence proof does not include a uniform polynomial-time procedure
for generating the advice. -/
namespace Stitch.Fixed.Bundle

private def frame (s : List Bool) := Code.unary s.length ++ s

private def splitFrame (s : List Bool) :=
  let a := Code.readUnary s
  (a.2.take a.1, a.2.drop a.1)

private theorem split_frame (u t : List Bool) :
    splitFrame (frame u ++ t) = (u,t) := by
  simp only [splitFrame, frame, List.append_assoc, Code.read_unary,
    List.take_left, List.drop_left]

private def row (l : ℕ) (u : ℕ → ℕ → List Bool) (i : Fin (l+1)) :=
  Code.pack fun j : Fin (l+1) => frame (u i j)

def bundle (l : ℕ) (u : ℕ → ℕ → List Bool) : List Bool :=
  Code.unary l ++ Code.pack (row l u)

private def selectAt (m n l : ℕ) (s : List Bool) : List Bool :=
  if h : m ≤ l ∧ n ≤ l then
    let t := Code.parseVec (Code.parseVec splitFrame (l+1)) (l+1) s
    t.1 ⟨m,Nat.lt_succ_of_le h.1⟩ ⟨n,Nat.lt_succ_of_le h.2⟩
  else []

def select (m n : ℕ) (u : List Bool) : List Bool :=
  let a := Code.readUnary u
  selectAt m n a.1 a.2

theorem select_bundle {m n l : ℕ} (hm : m ≤ l) (hn : n ≤ l) (u : ℕ → ℕ → List Bool) :
    select m n (bundle l u) = u m n := by
  have hp := Code.parse_pack (Code.parseVec splitFrame (l+1)) (row l u)
    (fun i j : Fin (l+1) => u i j)
    (fun i => Code.parse_pack splitFrame (fun j : Fin (l+1) => frame (u i j))
      (fun j : Fin (l+1) => u i j) (fun j => split_frame (u i j))) []
  rw [List.append_nil] at hp
  rw [select, bundle, Code.read_unary]
  simp only [selectAt, dif_pos (And.intro hm hn), hp]

theorem length_bundle (l : ℕ) {u : ℕ → ℕ → List Bool} {b : ℕ} (h : ∀ i j, (u i j).length ≤ b) :
    (bundle l u).length ≤ l+1 + (l+1)*((l+1)*(2*b+1)) := by
  have elem (i j : Fin (l+1)) : (frame (u i j)).length ≤ 2*b+1 := by
    rw [frame, List.length_append, Code.length_unary]
    have := h i j
    omega
  have rows (i : Fin (l+1)) : (row l u i).length ≤ (l+1)*(2*b+1) := by
    rw [row, Code.length_pack]
    exact port_sum (by simp) (elem i)
  rw [bundle, List.length_append, Code.length_unary, Code.length_pack]
  exact Nat.add_le_add_left (port_sum (by simp) rows) _

/-- Select a program by reading the two dimension fields of the game. -/
def program (b s : List Bool) : List Bool :=
  let a := Bit.decode s
  select a.rows a.cols b

def execute (b s : List Bool) : List Bool :=
  Circuit.interpret (program b s) s

/-- In addition to the single-circuit meter, count the entire serialized
table and an extra decode of the input for selecting its row and column. -/
def charge (b s : List Bool) : ℕ :=
  b.length + (Bit.decode s).charge + Circuit.meter (program b s) s

theorem program_bundle {m n l : ℕ} (u : ℕ → ℕ → List Bool)
    (g : Bit.GamePair (Fin m) (Fin n)) (hg : (Bit.encode g).length ≤ l) :
    program (bundle l u) (Bit.encode g) = u m n := by
  rw [Bit.encode_length, Bit.inputSize, Fintype.card_fin, Fintype.card_fin] at hg
  simp only [program, (Bit.decode_shape g).1, (Bit.decode_shape g).2.1, Fintype.card_fin]
  exact select_bundle (by omega) (by omega) u

end Stitch.Fixed.Bundle

namespace Stitch.Fixed

def LengthBound : Prop :=
  ∃ P : Polynomial ℕ, ∀ l : ℕ, ∃ b : List Bool, b.length ≤ P.eval l ∧
    ∀ (m n : ℕ) [NeZero m] [NeZero n] (g : Bit.GamePair (Fin m) (Fin n)),
      (Bit.encode g).length ≤ l →
        Bundle.charge b (Bit.encode g) ≤ P.eval l ∧
        (Normalized g → Solves g (Bundle.execute b (Bit.encode g)))

private theorem extra_decode {m n l : ℕ} (g : Bit.GamePair (Fin m) (Fin n))
    (h : (Bit.encode g).length ≤ l) :
    (Bit.decode (Bit.encode g)).charge ≤ Bit.decodeP.eval l := by
  apply (Bit.decode_charge g).trans
  simp only [Bit.decodeP, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_ofNat]
  exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

theorem combine_advice (h : AdviceBound) : LengthBound := by
  obtain ⟨P,hP⟩ := h
  let k : Polynomial ℕ := Polynomial.X + 1
  let table := k + k * (k * (2*P+1))
  refine ⟨table + Bit.decodeP + P, ?_⟩
  intro l
  have entry (m n : ℕ) : ∃ u : List Bool, u.length ≤ P.eval l ∧
      ∀ [NeZero m] [NeZero n] (g : Bit.GamePair (Fin m) (Fin n)),
        (Bit.encode g).length ≤ l →
          Circuit.meter u (Bit.encode g) ≤ P.eval l ∧
          (Normalized g → Solves g (Circuit.interpret u (Bit.encode g))) := by
    by_cases hm : m = 0
    · exact ⟨[], Nat.zero_le _, by intro _ _; exact (NeZero.ne m hm).elim⟩
    by_cases hn : n = 0
    · exact ⟨[], Nat.zero_le _, by intro _ _; exact (NeZero.ne n hn).elim⟩
    let : NeZero m := ⟨hm⟩
    let : NeZero n := ⟨hn⟩
    obtain ⟨u,hu,hg⟩ := hP (I := Fin m) (J := Fin n) l
    exact ⟨u, hu, by intro _ _; exact hg⟩
  choose u hu using entry
  have hlen : (Bundle.bundle l u).length ≤ table.eval l := by
    simpa only [table, k, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_ofNat] using
      Bundle.length_bundle l (u := u) (b := P.eval l) (fun i j => (hu i j).1)
  simp only [Polynomial.eval_add]
  refine ⟨Bundle.bundle l u, by omega, ?_⟩
  intro m n _ _ g hg
  rw [Bundle.charge, Bundle.execute, Bundle.program_bundle u g hg]
  obtain ⟨hc,hs⟩ := (hu m n).2 g hg
  exact ⟨Nat.add_le_add (Nat.add_le_add hlen (extra_decode g hg)) hc, hs⟩

theorem advice_by_length (cert : Endgame.StaticHyp Endgame.windows) : LengthBound :=
  combine_advice (advice cert)

#print axioms advice_by_length
end Stitch.Fixed
