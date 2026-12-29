import Uniform.Rep
import Bit.History
import Fixed.TriCalc
import Bit.Pick

/-! Reuse of shape-independent finite formulas. A fixed collection of
uniformly generated expressions may be substituted into a single derivation
of Bit.Calc over the entire input family. The auxiliary model interprets every
solver projection by a constant, so the translation needs no LP oracle. -/

noncomputable section
namespace Stitch.Uniform

variable {X U : Type} [Fintype U] {E : Ctx X}

private def constantReply : Bit.Solver where
  solve {_ _} _ _ _ _ _ := ⟨0, Game.point (Classical.arbitrary _),
    Game.point (Classical.arbitrary _)⟩

/-- Index a fixed family of expressions, padding unused addresses by zero. -/
def slots (N : ℕ) (values : U → X → ℝ) : Bit.Model X where
  n := N + 5000 + Fintype.card U
  big := by omega
  S := constantReply
  input i x := if h : i < Fintype.card U then
    values ((Fintype.equivFin U).symm ⟨i,h⟩) x else 0

variable {N d : ℕ} {values : U → X → ℝ}

theorem slot (i : U) : Bit.Calc (slots N values) 0 (values i) := by
  let j := Fintype.equivFin U i
  have hj : j.val < (slots N values).n := by
    change j.val < N + 5000 + Fintype.card U
    omega
  apply (Bit.Calc.atom j.val hj).congr
  intro x
  simp [slots, j]

private theorem finiteMax [Nonempty U] {f : X → U → ℝ} {v : X → ℝ}
    (hf : ∀ i, Rep E (fun x => f x i))
    (hv : ∀ x, (∃ i, v x = f x i) ∧ ∀ i, f x i ≤ v x) : Rep E v := by
  classical
  have aux (s : Finset U) : ∃ g, Rep E g ∧
      ∀ x, (∃ i, g x = f x i) ∧ ∀ i ∈ s, f x i ≤ g x := by
    induction s using Finset.induction_on with
    | empty =>
      let i := Classical.arbitrary U
      exact ⟨_, hf i, fun _ => ⟨⟨i,rfl⟩, by simp⟩⟩
    | @insert i s _ ih =>
      obtain ⟨g,hg,h⟩ := ih
      refine ⟨_, hg.ite (hf i) (hf i) hg, ?_⟩
      intro x
      obtain ⟨ha,hb⟩ := h x
      constructor
      · split
        · exact ⟨i,rfl⟩
        · exact ha
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · split <;> order
        · have := hb j hj
          split <;> order
  obtain ⟨g,hg,h⟩ := aux Finset.univ
  apply hg.congr
  intro x
  obtain ⟨i,hi⟩ := (h x).1
  obtain ⟨j,hj⟩ := (hv x).1
  exact le_antisymm (hi.le.trans ((hv x).2 i))
    (hj.le.trans ((h x).2 j (Finset.mem_univ _)))

theorem pointRep (i j : U) : Rep E (fun _ => (Game.point i).w j) := by
  by_cases h : j = i
  · simpa [Game.point,h] using (one (E := E))
  · simpa [Game.point,h] using (zero (E := E))

/-- A single formula derivation over all inputs lifts to a uniform program. -/
theorem liftSlots {f : X → ℝ} (hv : ∀ i, Rep E (values i))
    (h : Bit.Calc (slots N values) d f) : Rep E f := by
  induction h with
  | atom i _ =>
    by_cases hi : i < Fintype.card U
    · simpa only [slots, dif_pos hi] using hv ((Fintype.equivFin U).symm ⟨i,hi⟩)
    · simpa only [slots, dif_neg hi] using (zero (E := E))
  | lit h => exact Rep.lit h.q
  | step _ ih => exact ih
  | add _ _ a b => exact a.add b
  | sub _ _ a b => exact a.sub b
  | mul _ _ a b => exact a.mul b
  | div _ _ a b => exact a.div b
  | ite _ _ _ _ a b c d => exact a.ite b c d
  | @sum _ _ _ f _ _ ih => exact Rep.sum Finset.univ (f := f) ih
  | @best _ _ _ _ f _ _ _ h ih => exact finiteMax (f := f) ih h
  | lp _ _ _ proj hp _ =>
    rcases hp with rfl | ⟨i,rfl⟩ | ⟨j,rfl⟩
    · exact zero
    · exact pointRep (Classical.arbitrary _) i
    · exact pointRep (Classical.arbitrary _) j

theorem triRep {F : X → (Fin 2 × Bool) → Fin 3 → ℝ}
    (h : ∀ i j, Rep E (fun x => F x i j)) :
    Rep E (fun x => (Fixed.tri (F x)).flag) ∧
    ∀ j, Rep E (fun x => (Fixed.tri (F x)).col.w j) := by
  let a := fun (p : (Fin 2 × Bool) × Fin 3) (x : X) => F x p.1 p.2
  have ha (p) : Rep E (a p) := h _ _
  have hm : Bit.Mat (slots 0 a) 0 F := fun i j => slot (N := 0) (values := a) (i,j)
  obtain ⟨flag,col⟩ := Fixed.tri_depth hm
  exact ⟨liftSlots ha flag, fun j => liftSlots ha (col j)⟩

theorem pickRep [Nonempty U] {f a : X → U → ℝ}
    (hf : ∀ i, Rep E (fun x => f x i)) (ha : ∀ i, Rep E (fun x => a x i)) :
    Rep E (fun x => a x (Bit.pick (f x))) := by
  let b := fun (i : U ⊕ U) (x : X) => Sum.elim (f x) (a x) i
  have hb (i) : Rep E (b i) := by
    cases i with
    | inl i => exact hf i
    | inr i => exact ha i
  have hn : Fintype.card U ≤ (slots (Fintype.card U) b).n := by
    change Fintype.card U ≤ Fintype.card U + 5000 + Fintype.card (U ⊕ U)
    omega
  apply liftSlots hb (Bit.calc_pick (f := f) (g := a) (d := 0) hn ?_ ?_)
  · intro i
    exact slot (N := Fintype.card U) (values := b) (.inl i)
  · intro i
    exact slot (N := Fintype.card U) (values := b) (.inr i)

#print axioms liftSlots
#print axioms triRep
#print axioms pickRep

end Stitch.Uniform
end
