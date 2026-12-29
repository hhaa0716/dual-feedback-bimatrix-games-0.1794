import Fixed.MW
import Bit.Input

/-! Eliminate the off-domain extension from every gate of the charged run.
The induction preserves all output functions, all cost functions and all
bounds simultaneously over a fixed input family. -/
noncomputable section
namespace Stitch.Fixed
open Bit Rational

def rawSolver : Solver where
  solve F := mwReply F

def rawContract (K : Contract mw) : Contract rawSolver where
  time := K.time
  ticks F := K.ticks F
  bound F hu hv h := by
    have hb := K.bound F hu hv h
    dsimp only at hb
    rw [mw_solve F h] at hb
    exact hb

section
open Feedback.ApproximateEncodedOracle
variable {U V : Type} [Fintype U] [Fintype V]

/-- Reorder a rational table by fixed permutations and clip out-of-range
entries. This form of the solver input has no real operations. -/
def tableQ (A : U → V → ℚ) (i : Fin (Fintype.card U)) (j : Fin (Fintype.card V)) : ℚ :=
  max (-1) (min 1 (A ((Fintype.equivFin U).symm i) ((Fintype.equivFin V).symm j)))

theorem raw_table (A : U → V → ℚ) :
    mwA (fun i j => (A i j : ℝ)) = tableQ A := by
  funext i j
  simp only [mwA, tableQ, wire_rat, ratWire_read]

/-- Every scalar output of the real semantics agrees with the corresponding
coordinate of the integer solve on the rational data. -/
theorem raw_on_rat [Nonempty U] [Nonempty V] (A : U → V → ℚ) :
    let out := (solve (tableQ A) mwN).value
    let y := rawSolver.solve (fun i j => (A i j : ℝ))
    y.flag = (if rat out.upper ≤ 897/5000 then 0 else 1) ∧
    (∀ i, y.row.w i = (rat (out.rowNumerators[Fintype.equivFin U i], out.rowDen) : ℝ)) ∧
    (∀ j, y.col.w j = (rat (out.colNumerators[Fintype.equivFin V j], out.colDen) : ℝ)) := by
  rw [← raw_table A]
  exact ⟨mwReply_flag _,mwReply_row _,mwReply_col _⟩

#print axioms raw_on_rat
end

private theorem raw_proj {U V : Type} [Fintype U] [Fintype V] [Nonempty U] [Nonempty V]
    (F : U → V → ℝ) (proj : Reply U V → ℝ)
    (hp : proj = Reply.flag ∨ (∃ i, proj = fun y => y.row.w i) ∨
      (∃ j, proj = fun y => y.col.w j)) :
    Q (proj (mwReply F)) := by
  rcases hp with rfl | ⟨i,rfl⟩ | ⟨j,rfl⟩
  · rw [mwReply_flag]
    split
    · exact q_zero
    · exact q_one
  · dsimp only
    rw [mwReply_row]
    exact q_rat _
  · dsimp only
    rw [mwReply_col]
    exact q_rat _

variable {I J : Type} [Fintype I] [Fintype J] {l N : ℕ}

theorem raw_runs (K : Contract mw) {f : Family I J l → ℝ} {t : Family I J l → ℕ}
    (h : Runs (machine mw N) K f t) :
    Runs (machine rawSolver N) (rawContract K) f t ∧ ∀ x, Q (f x) := by
  induction h with
  | atom i hi => exact ⟨.atom i hi, fun x => (input_width mw N i hi x).q⟩
  | lit hc => exact ⟨.lit hc, fun _ => hc.q⟩
  | add _ _ a b => exact ⟨.add a.1 b.1, fun x => (a.2 x).add (b.2 x)⟩
  | sub _ _ a b => exact ⟨.sub a.1 b.1, fun x => (a.2 x).sub (b.2 x)⟩
  | mul _ _ a b => exact ⟨.mul a.1 b.1, fun x => (a.2 x).mul (b.2 x)⟩
  | div _ _ a b => exact ⟨.div a.1 b.1, fun x => (a.2 x).div (b.2 x)⟩
  | ite _ _ _ _ a b c d =>
    refine ⟨.ite a.1 b.1 c.1 d.1, fun x => ?_⟩
    dsimp only
    split
    · exact c.2 x
    · exact d.2 x
  | @sum U _ f t hn _ ih =>
    exact ⟨.sum (M := machine rawSolver N) (C := rawContract K)
      (f := f) (t := t) hn (fun i => (ih i).1),
      fun x => q_sum (f := f x) (fun i => (ih i).2 x)⟩
  | @best U _ _ f t hn _ v hv ih =>
    refine ⟨.best (M := machine rawSolver N) (C := rawContract K)
      (f := f) (t := t) hn (fun i => (ih i).1) hv, fun x => ?_⟩
    obtain ⟨i,hi⟩ := (hv x).1
    rw [hi]
    exact (ih i).2 x
  | @lp U V _ _ _ _ F t hn hm _ proj hp ih =>
    have he (x : Family I J l) :
        (machine (I := I) (J := J) (L := l) mw N).S.solve (F x) = mwReply (F x) :=
      mw_agree (F x) (fun i j => (ih i j).2 x)
    simp only [he]
    exact ⟨.lp (M := machine rawSolver N) (C := rawContract K)
      (F := F) (t := t) hn hm (fun i j => (ih i j).1) proj hp,
      fun x => raw_proj (F x) proj hp⟩

theorem raw_pair (K : Contract mw) {x : Family I J l → Game.Dist I}
    {y : Family I J l → Game.Dist J} {b : ℕ}
    (h : ChargedPair (machine mw N) K x y b) :
    ChargedPair (machine rawSolver N) (rawContract K) x y b := by
  obtain ⟨s,t,hs,ht,hb⟩ := h
  exact ⟨s,t,fun i => (raw_runs K (hs i)).1, fun j => (raw_runs K (ht j)).1, hb⟩

#print axioms raw_pair
end Stitch.Fixed
end
