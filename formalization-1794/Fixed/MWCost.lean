import Fixed.MWCharge
import Fixed.MW
import Fixed.OracleWidth

/-!
The matrix gate used by the algorithm on rational inputs. Its charge is
the sum of the two wire transfers and the recorded ticks of the very same
integer execution that produced its reply. Each output costs a full solve
if recomputed by a separate formula. No exact-LP complexity hypothesis
appears in this contract.
-/
noncomputable section
namespace Stitch.Fixed
open Bit Feedback.ApproximateEncodedOracle

private def unpackTicks (p : ℤ × ℤ) :=
  rawTicks p.1 p.2 (rat p : ℝ)

/-- Charge the common denominator once per coordinate. Read both endpoints,
compare the upper endpoint against r and write the four-bit flag word. -/
def outputTicks {m n : ℕ} (z : Output m n) : ℕ :=
  (∑ i : Fin m, unpackTicks (z.rowNumerators[i], z.rowDen)) +
  (∑ j : Fin n, unpackTicks (z.colNumerators[j], z.colDen)) +
  unpackTicks z.upper + unpackTicks z.lower + pairTicks (rat z.upper : ℝ) Game.r + 4

def outputLimit (k b : ℕ) : ℕ :=
  k*rawLimit b + k*rawLimit b + rawLimit b + rawLimit b + 100*(2*(b+13)+4)^3 + 4

private theorem outputTicks_le {m n k b : ℕ} (z : Output m n)
    (hm : m ≤ k) (hn : n ≤ k) (hs : StrategyWidth z b b)
    (hu : z.upper.1.natAbs ≤ 2^b) (hu' : z.upper.2.natAbs ≤ 2^b)
    (hl : z.lower.1.natAbs ≤ 2^b) (hl' : z.lower.2.natAbs ≤ 2^b)
    (hx : ∀ i : Fin m, Fits b (rat (z.rowNumerators[i], z.rowDen) : ℝ))
    (hy : ∀ j : Fin n, Fits b (rat (z.colNumerators[j], z.colDen) : ℝ))
    (hp : Fits b (rat z.upper : ℝ)) (hq : Fits b (rat z.lower : ℝ)) :
    outputTicks z ≤ outputLimit k b := by
  have hm' : Fintype.card (Fin m) ≤ k := by simpa
  have hn' : Fintype.card (Fin n) ≤ k := by simpa
  unfold outputTicks outputLimit
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_) ?_) ?_) le_rfl
  · exact port_sum hm' fun i => rawTicks_le (hs.row_num i) hs.row_den (hx i)
  · exact port_sum hn' fun j => rawTicks_le (hs.col_num j) hs.col_den (hy j)
  · exact rawTicks_le hu hu' hp
  · exact rawTicks_le hl hl' hq
  · exact flagTicks_le hp

variable {U V : Type} [Fintype U] [Fintype V] [Nonempty U] [Nonempty V]

def mwTicks (F : U → V → ℝ) : ℕ :=
  let run := solve (mwA F) mwN
  inputTicks F + run.ticks + outputTicks run.value

def mwTime : Polynomial ℕ :=
  let k : Polynomial ℕ := Polynomial.X
  let b := Weak.oracleBudget mwN
  let load := 2*k+4 + 5*(100*(2*k+4)^3) + (2*k+4)
  let raw := 2*b+4 + 100*(2*b+8)^3 + (2*b+4)
  k*(k*load) + b + (k*raw + k*raw + raw + raw + 100*(2*(b+13)+4)^3 + 4)

theorem mwTime_eval (k : ℕ) :
    let b := (Weak.oracleBudget mwN).eval k
    mwTime.eval k = k*(k*loadLimit k) + b + outputLimit k b := by
  simp [mwTime, loadLimit, rawLimit, outputLimit]

theorem mw_bound {m n : ℕ} (F : U → V → ℝ)
    (hu : Fintype.card U ≤ m) (hv : Fintype.card V ≤ m) (h : ∀ i j, Fits n (F i j)) :
    let L := mwTime.eval (m+n+1)
    mwTicks F ≤ L ∧ Fits L (mw.solve F).flag ∧
    (∀ i, Fits L ((mw.solve F).row.w i)) ∧ (∀ j, Fits L ((mw.solve F).col.w j)) := by
  let k := m+n+1
  have ku : Fintype.card U ≤ k := hu.trans (by dsimp [k]; omega)
  have kv : Fintype.card V ≤ k := hv.trans (by dsimp [k]; omega)
  have hk : ∀ i j, Fits k (F i j) := fun i j => (h i j).up (by dsimp [k]; omega)
  have hw := mwA_fits F hk
  obtain ⟨ht,hs,hu₁,hu₂,hl₁,hl₂⟩ :=
    Weak.oracle_raw_bound (mwA F) mwN_pos (mwA_box F) hw ku kv
  obtain ⟨_,hx,hy,hp,hq⟩ := Weak.oracle_bound (mwA F) mwN_pos (mwA_box F) hw ku kv
  have hout := outputTicks_le _ ku kv hs hu₁ hu₂ hl₁ hl₂ hx hy hp hq
  have big : (Weak.oracleBudget mwN).eval k ≤ mwTime.eval k := by
    rw [mwTime_eval]
    exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  dsimp only
  rw [mw_solve F h]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mwTime_eval]
    exact Nat.add_le_add (Nat.add_le_add (inputTicks_le F ku kv hk) ht) hout
  · rw [mwReply_flag]
    split
    · exact fits_zero _
    · exact port_one _
  · intro i
    rw [mwReply_row]
    exact (hx _).up big
  · intro j
    rw [mwReply_col]
    exact (hy _).up big

def mwContract : Contract mw where
  time := mwTime
  ticks := mwTicks
  bound := mw_bound

#print axioms mw_bound
#print axioms mwContract
end Stitch.Fixed
end
