import Bit.Trace

/-! A depth bound uniform in the dimensions, all entries and the solver.
The occurrences of the chosen history are eliminated via its recurrence. -/
noncomputable section
namespace Stitch.Bit
open Interpolation Application Charts

variable {I J L V W C X : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype V]
    [Fintype W] [Fintype C] [Nonempty C]
    {vertex : L → Prediction.Label} {Δ : ℝ}

theorem Vec.up {M : Model X} {d e : ℕ} {p : X → Game.Dist I}
    (h : Vec M d p) (le : d ≤ e) : Vec M e p := fun i => (h i).up le

theorem ProbVec.up {M : Model X} {d e : ℕ} {p : X → Prob I}
    (h : ProbVec M d p) (le : d ≤ e) : ProbVec M e p := fun i => (h i).up le

omit [Fintype I] [Fintype J] in
theorem Mat.up {M : Model X} {d e : ℕ} {A : X → I → J → ℝ}
    (h : Mat M d A) (le : d ≤ e) : Mat M e A := fun i j => (h i j).up le

def ProbeDepth (G : Atlas L V W C vertex Δ) (T N D : ℕ) : Prop :=
  ∀ {X I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    {M : Model X} [Exact M.S] {A B : X → I → J → ℝ}, N ≤ M.n → 2 * Fintype.card I ≤ M.n →
    Fintype.card J ≤ M.n → Mat M 0 A → Mat M 0 B →
    ∀ i, ProbVec M D (fun x => probe G T M.S (A x) (B x) i)

theorem probe_depth (G : Atlas L V W C vertex Δ) (T : ℕ) (hg : Rational.QAtlas G) :
    ∃ N D, ProbeDepth G T N D := by
  obtain ⟨N,U,history⟩ := history_depth T vertex hg.label
  obtain ⟨R,hr⟩ := round_depth G hg
  let depth := fun t : ℕ => 1 + t * (U+100)
  refine ⟨N+R,depth T,?_⟩
  intro X I J _ _ _ _ M _ A B hN hi hj ha hb
  have hn : N ≤ M.n := by omega
  have hr' : R ≤ M.n := by omega
  let H := fun x => trace G T M.S (A x) (B x)
  have spec (x) := trace_spec G T M.S (A x) (B x)
  have anchor : Vec M 1 (fun x => (H x).anchor) := by
    intro i
    apply ((calc_anchor (by omega) hj ha).1 i).congr
    intro x
    exact congrArg (fun p : Game.Dist I => p.w i) (spec x).1.symm
  have mono {i j : ℕ} (h : i ≤ j) : depth i ≤ depth j :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ h) 1
  have step (j : ℕ) : depth (j+1) = depth j + U + 100 := by
    unfold depth
    rw [Nat.succ_mul]
    omega
  let p := fun t x => prediction (H x).data t
  have pred (t : Fin T) : ∀ l, ProbVec M (depth t.val + U) (fun x => p t x l) := by
    induction t using WellFoundedLT.induction with
    | ind t ih =>
      refine history H t hn (fun x => (spec x).2.1) (anchor.up (by unfold depth; omega)) ?_
      intro j hlt
      have h := (hr (p := p j) hr' hi hj (ha.up (Nat.zero_le _))
        (hb.up (Nat.zero_le _)) (ih j hlt)).1
      have le : depth j.val + U + 100 ≤ depth t.val := by
        rw [← step]
        exact mono hlt
      have e (x) : (H x).step j = (program G M.S (A x) (B x)).next (p j x) :=
        (spec x).2.2 j
      simp only [e]
      exact ⟨h.1.up le,h.2.1.up le,h.2.2.up le⟩
  rintro (i | ⟨t,v|w⟩)
  · intro j
    classical
    change Calc _ _ (fun _ => (Game.point i).w j)
    unfold Game.point
    dsimp
    split
    · exact one
    · exact zero
  · have h := (hr (p := p t) hr' hi hj (ha.up (Nat.zero_le _)) (hb.up (Nat.zero_le _))
      (pred t)).2.1 v
    exact h.up (by rw [← step]; exact mono t.isLt)
  · have h := (hr (p := p t) hr' hi hj (ha.up (Nat.zero_le _)) (hb.up (Nat.zero_le _))
      (pred t)).2.2 w
    exact h.up (by rw [← step]; exact mono t.isLt)

#print axioms probe_depth
end Stitch.Bit
end
