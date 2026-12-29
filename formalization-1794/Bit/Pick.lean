import Bit.Base

/-! Deterministic tie breaking. Valid positions score n,n-1,...,1.
Invalid positions score 0,-1,...,1-n. Thus the maximum is unique,
and an entirely invalid input defaults to its first position. -/
noncomputable section
namespace Stitch.Bit

variable {U : Type} [Fintype U] [Nonempty U]

omit [Nonempty U] in
private def rank (i : U) : ℕ := (Fintype.equivFin U i).val

omit [Nonempty U] in
private def score (f : U → ℝ) (i : U) : ℝ :=
  if f i ≤ 0 then (Fintype.card U : ℝ) - rank i else 0 - rank i

omit [Nonempty U] in
private theorem valid_iff (f : U → ℝ) (i : U) : 0 < score f i ↔ f i ≤ 0 := by
  have lt : (rank i : ℝ) < Fintype.card U := by
    exact_mod_cast (Fintype.equivFin U i).isLt
  have nn : (0 : ℝ) ≤ rank i := Nat.cast_nonneg _
  unfold score
  split <;> constructor <;> intro <;> linarith

omit [Nonempty U] in
private theorem score_inj (f : U → ℝ) : Function.Injective (score f) := by
  intro i j he
  have iff : f i ≤ 0 ↔ f j ≤ 0 := by rw [← valid_iff, ← valid_iff f j, he]
  unfold score at he
  simp only [iff] at he
  have h : (rank i : ℝ) = rank j := by split at he <;> linarith
  apply (Fintype.equivFin U).injective
  apply Fin.ext
  exact_mod_cast h

private theorem top_exists (f : U → ℝ) : ∃ i, ∀ j, score f j ≤ score f i := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (score f) Finset.univ_nonempty
  exact ⟨i, fun j => hi j (Finset.mem_univ _)⟩

def pick (f : U → ℝ) : U := (top_exists f).choose

private theorem maximal (f : U → ℝ) (i : U) : score f i ≤ score f (pick f) :=
  (top_exists f).choose_spec i

theorem pick_ok (f : U → ℝ) (h : ∃ i, f i ≤ 0) : f (pick f) ≤ 0 := by
  obtain ⟨i,hi⟩ := h
  exact (valid_iff _ _).mp (((valid_iff _ _).mpr hi).trans_le (maximal f i))

theorem pick_first (f : U → ℝ) {i : U} (hi : f i ≤ 0) :
    Fintype.equivFin U (pick f) ≤ Fintype.equivFin U i := by
  have h := maximal f i
  simp only [score, if_pos hi, if_pos (pick_ok f ⟨i,hi⟩)] at h
  have r : (rank (pick f) : ℝ) ≤ rank i := by linarith
  change rank (pick f) ≤ rank i
  exact_mod_cast r

theorem pick_default (f : U → ℝ) (h : ∀ i, 0 < f i) :
    (Fintype.equivFin U (pick f)).val = 0 := by
  let j : Fin (Fintype.card U) := ⟨0,Fintype.card_pos⟩
  have e := maximal f ((Fintype.equivFin U).symm j)
  simp only [score, if_neg (not_le.mpr (h _)), rank, Equiv.apply_symm_apply] at e
  have r : ((Fintype.equivFin U (pick f)).val : ℝ) ≤ j.val := by linarith
  exact Nat.eq_zero_of_le_zero (by exact_mod_cast r : (Fintype.equivFin U (pick f)).val ≤ j.val)

private theorem selected (f g : U → ℝ) :
    (∑ i, if score f (pick f) ≤ score f i then g i else 0) = g (pick f) := by
  classical
  rw [Finset.sum_eq_single (pick f)]
  · simp
  · intro i _ hi
    exact if_neg (fun h => hi (score_inj f (le_antisymm (maximal f i) h)))
  · simp

theorem calc_pick {X : Type} {M : Model X} {d : ℕ} {f g : X → U → ℝ}
    (n : Fintype.card U ≤ M.n) (h : ∀ i, Calc M d (fun x => f x i))
    (k : ∀ i, Calc M d (fun x => g x i)) :
    Calc M (d+10) (fun x => g x (pick (f x))) := by
  have hs (i : U) : Calc M (d+2) (fun x => score (f x) i) := by
    have hr : Calc M d (fun _ => (rank i : ℝ)) :=
      literal (small_nat _ ((Fintype.equivFin U i).isLt.le.trans n))
    exact (h i).step.ite zero ((literal (small_nat _ n)).sub hr) (zero.sub hr)
  have hm : Calc M (d+3) (fun x => score (f x) (pick (f x))) :=
    Calc.best (f := fun x i => score (f x) i) n hs
      (fun x => ⟨⟨pick (f x),rfl⟩, maximal _⟩)
  have hv : Calc M (d+5) (fun x =>
      ∑ i, if score (f x) (pick (f x)) ≤ score (f x) i then g x i else 0) :=
    Calc.sum (f := fun x i =>
      if score (f x) (pick (f x)) ≤ score (f x) i then g x i else 0)
      n (fun i => hm.ite (hs i).step ((k i).up (by omega)) zero)
  exact (hv.congr (g := fun x => g x (pick (f x))) (fun x => selected _ _)).up (by omega)

#print axioms calc_pick
#print axioms pick_first
#print axioms pick_default

end Stitch.Bit
end
