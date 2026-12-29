import Bit.Width
import Bit.SmallSystem
import Mathlib.Data.Matrix.Mul

/-! A probability vector and a nonnegative safety margin are coordinates
of one bounded linear system. Maximizing the last coordinate preserves
even an arbitrarily small strict separation from the threshold. -/
noncomputable section
namespace Stitch.Bit
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J] {m n : ℕ}

private abbrev Rows (I J : Type) := (Option J × Bool) ⊕ Bool ⊕ I

private def coeff (F : I → J → ℝ) : Matrix (Rows I J) (Option J) ℝ :=
  Matrix.of fun row j =>
    match row with
    | .inl (k,b) => if k = j then (if b then 1 else -1) else 0
    | .inr (.inl b) => if j.isSome then (if b then 1 else -1) else 0
    | .inr (.inr i) => Option.elim j 1 (F i)

private def bound (r : ℝ) : Rows I J → ℝ
  | .inl (_,b) => if b then 1 else 0
  | .inr (.inl b) => if b then 1 else -1
  | .inr (.inr _) => r

omit [Fintype I] in
private theorem coeff_iff (F : I → J → ℝ) (r : ℝ) (x : Option J → ℝ) :
    (coeff F).mulVec x ≤ bound r ↔
      (∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧ (∑ j, x (some j)) = 1 ∧
      (∀ i, x none + ∑ j, x (some j)*F i j ≤ r) := by
  constructor
  · intro h
    refine ⟨fun j => ⟨?_,?_⟩, le_antisymm ?_ ?_, fun i => ?_⟩
    · simpa [Matrix.mulVec_apply_eq_sum, coeff, bound, ite_mul] using h (.inl (j,false))
    · simpa [Matrix.mulVec_apply_eq_sum, coeff, bound, ite_mul] using h (.inl (j,true))
    · simpa [Matrix.mulVec_apply_eq_sum, coeff, bound, Fintype.sum_option] using h (.inr (.inl true))
    · simpa [Matrix.mulVec_apply_eq_sum, coeff, bound, Fintype.sum_option, Finset.sum_neg_distrib]
        using h (.inr (.inl false))
    · simpa [Matrix.mulVec_apply_eq_sum, coeff, bound, Fintype.sum_option,
        Option.elim, mul_comm] using h (.inr (.inr i))
  · rintro ⟨hj,hs,hf⟩ (⟨j,_|_⟩ | (_|_) | i)
    · simpa [Matrix.mulVec_apply_eq_sum, coeff, bound, ite_mul] using (hj j).1
    · simpa [Matrix.mulVec_apply_eq_sum, coeff, bound, ite_mul] using (hj j).2
    · simp [Matrix.mulVec_apply_eq_sum, coeff, bound, Fintype.sum_option, Finset.sum_neg_distrib, hs]
    · simp [Matrix.mulVec_apply_eq_sum, coeff, bound, Fintype.sum_option, hs]
    · simpa [Matrix.mulVec_apply_eq_sum, coeff, bound, Fintype.sum_option,
        Option.elim, mul_comm] using hf i

private theorem unit_fits (n : ℕ) : Fits n 1 :=
  ⟨1,1,by decide,by simpa using (Nat.one_le_two_pow (n := n)),Nat.one_le_two_pow,by norm_num⟩

private theorem threshold_fits : Fits 13 Game.r :=
  ⟨897,5000,by decide,by decide,by decide,by norm_num [Game.r]⟩

omit [Fintype I] [Fintype J] in
private theorem data_fits (F : I → J → ℝ) (r : ℝ)
    (hf : ∀ i j, Fits n (F i j)) (hr : Fits 13 r) :
    (∀ i j, Fits (n+13) (coeff F i j)) ∧
    (∀ i : Rows I J, Fits (n+13) (bound r i)) := by
  constructor
  · rintro (⟨k,b⟩ | b | i) j
    · simp only [coeff, Matrix.of_apply]
      split
      · split
        · exact unit_fits _
        · exact (unit_fits _).neg
      · exact fits_zero _
    · simp only [coeff, Matrix.of_apply]
      split
      · split
        · exact unit_fits _
        · exact (unit_fits _).neg
      · exact fits_zero _
    · cases j with
      | none => exact unit_fits _
      | some j => exact (hf i j).up (by omega)
  · rintro (⟨_,_|_⟩ | (_|_) | _)
    · exact fits_zero _
    · exact unit_fits _
    · exact (unit_fits _).neg
    · exact unit_fits _
    · exact hr.up (by omega)

private theorem reduce (F : I → J → ℝ) (r : ℝ)
    (hm : Fintype.card J ≤ m) (hf : ∀ i j, Fits n (F i j)) (hr : Fits 13 r)
    (p : Game.Dist J) (δ : ℝ) (hd : 0 ≤ δ ∧ δ ≤ 1)
    (hp : ∀ i, δ + Game.avg p (F i) ≤ r) :
    ∃ q : Game.Dist J, (∀ j, Fits ((m+n+20)^10) (q.w j)) ∧
      ∀ i, δ + Game.avg q (F i) ≤ r := by
  let x : Option J → ℝ := fun j => Option.elim j δ p.w
  have feas : (coeff F).mulVec x ≤ bound r := by
    apply (coeff_iff _ _ _).mpr
    refine ⟨?_,p.total,hp⟩
    rintro (_ | j)
    · exact hd
    · refine ⟨p.nn j, ?_⟩
      have h := Finset.single_le_sum (f := p.w) (fun i _ => p.nn i) (Finset.mem_univ j)
      exact h.trans_eq p.total
  have hb : ∃ c : ℝ, ∀ y : Option J → ℝ, (coeff F).mulVec y ≤ bound r → ∀ j, |y j| ≤ c := by
    refine ⟨1, fun y hy j => ?_⟩
    have e := ((coeff_iff _ _ _).mp hy).1 j
    rw [abs_of_nonneg e.1]
    exact e.2
  obtain ⟨a,b⟩ := data_fits F r hf hr
  have hj : Fintype.card (Option J) ≤ m+1 := by rw [Fintype.card_option]; omega
  obtain ⟨y,hy,hδ,hw⟩ := small_system (coeff F) (bound r) none x feas hb hj a b
  obtain ⟨hy',hs,hf'⟩ := (coeff_iff F r y).mp hy
  have le : (m+1+(n+13)+2)^8 ≤ (m+n+20)^10 :=
    (Nat.pow_le_pow_left (by omega : m+1+(n+13)+2 ≤ m+n+20) 8).trans
      (Nat.pow_le_pow_right (by omega) (by decide))
  exact ⟨⟨fun j => y (some j),fun j => (hy' _).1,hs⟩,fun j => (hw (some j)).up le,
    fun i => (add_le_add_left hδ _).trans (hf' i)⟩

/-- The finite matrix alternative has small witnesses in both branches.
The slack of the strict branch need not have any specified lower bound. -/
theorem small_minimax [Nonempty I] [Nonempty J] (F : I → J → ℝ)
    (hi : Fintype.card I ≤ m) (hj : Fintype.card J ≤ m)
    (hf : ∀ i j, Fits n (F i j)) :
    (∃ y : Game.Dist J, (∀ j, Fits ((m+n+20)^10) (y.w j)) ∧
      ∀ i, Game.avg y (F i) ≤ Game.r) ∨
    (∃ p : Game.Dist I, (∀ i, Fits ((m+n+20)^10) (p.w i)) ∧
      ∀ j, Game.r < Game.avg p (fun i => F i j)) := by
  rcases Game.finite_minimax I J F with ⟨y,hy⟩ | ⟨p,hp⟩
  · obtain ⟨q,hq,h⟩ := reduce F Game.r hj hf threshold_fits y 0 ⟨le_rfl,zero_le_one⟩
      (by simpa using hy)
    exact .inl ⟨q,hq,by simpa using h⟩
  · let d (j : J) := Game.avg p (fun i => F i j) - Game.r
    obtain ⟨j,_,hj'⟩ := Finset.exists_min_image Finset.univ d Finset.univ_nonempty
    let δ := min 1 (d j)
    have hδ : 0 < δ := lt_min zero_lt_one (sub_pos.mpr (hp j))
    let G (k : J) (i : I) := - F i k
    have neg (q : Game.Dist I) (k : J) :
        Game.avg q (G k) = -Game.avg q (fun i => F i k) := by
      simp [Game.avg,G,Finset.sum_neg_distrib]
    have hG (k : J) : δ + Game.avg p (G k) ≤ -Game.r := by
      have h := (min_le_right (1:ℝ) (d j)).trans (hj' k (Finset.mem_univ k))
      change δ ≤ Game.avg p (fun i => F i k) - Game.r at h
      rw [neg]
      linarith
    obtain ⟨q,hq,h⟩ := reduce G (-Game.r) hi (fun i j => (hf j i).neg)
      threshold_fits.neg p δ ⟨hδ.le, min_le_left _ _⟩ hG
    refine .inr ⟨q,hq,fun k => ?_⟩
    have e := h k
    rw [neg] at e
    linarith

#print axioms small_minimax
end Stitch.Bit
end
