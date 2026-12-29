import Bit.Query
import Stitch.QLP

/-!
The repair gate keeps a fraction of the input strategy and spreads the
remaining mass uniformly over all best replies. The best payoff is a
maximum of finitely many numbers. No choice of a maximizing index needs
to be implemented.
-/
noncomputable section
namespace Stitch.Bit
open Game

variable {I J X : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

omit [Nonempty J] in
private def winner (A : I → J → ℝ) (y : Game.Dist J) (i : I) : ℝ :=
  if best A y ≤ avg y (A i) then 1 else 0

omit [Nonempty J] in
private theorem winner_nn (A : I → J → ℝ) (y : Game.Dist J) (i : I) :
    0 ≤ winner A y i := by
  unfold winner
  split <;> norm_num

omit [Nonempty J] in
private theorem winner_total (A : I → J → ℝ) (y : Game.Dist J) :
    0 < ∑ i, winner A y i := by
  refine Finset.sum_pos' (fun i _ => winner_nn A y i)
    ⟨br A y, Finset.mem_univ _, ?_⟩
  simp [winner, best]

omit [Nonempty J] in
private def uniform (A : I → J → ℝ) (y : Game.Dist J) : Game.Dist I where
  w i := winner A y i / ∑ k, winner A y k
  nn i := div_nonneg (winner_nn _ _ _) (winner_total A y).le
  total := by rw [← Finset.sum_div, div_self (winner_total A y).ne']

omit [Nonempty J] in
private theorem uniform_pay (A : I → J → ℝ) (y : Game.Dist J) :
    avg (uniform A y) (fun i => avg y (A i)) = best A y := by
  refine Eq.trans ?_ (avg_const (uniform A y) (best A y))
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : best A y ≤ avg y (A i)
  · rw [hi.antisymm (le_best _ _ i)]
  · simp [uniform, winner, hi]

private def keep (x : ℝ) := if x ≤ r then 1 else r / x

private theorem keep_bounds (x : ℝ) : 0 ≤ keep x ∧ keep x ≤ 1 := by
  unfold keep
  split
  · norm_num
  next h =>
    have h' := lt_of_not_ge h
    have hx := r_pos.trans h'
    exact ⟨div_nonneg r_pos.le hx.le, (div_le_one hx).mpr h'.le⟩

omit [Nonempty J] in
private def adjust (A : I → J → ℝ) (p : Game.Dist I) (y : Game.Dist J) : Game.Dist I :=
  Game.mix p (uniform A y) (keep (reg A p y)) (keep_bounds _).1 (keep_bounds _).2

omit [Nonempty J] in
private theorem unchanged {A : I → J → ℝ} {p : Game.Dist I} {y : Game.Dist J}
    (h : reg A p y ≤ r) : adjust A p y = p := by
  have he : (adjust A p y).w = p.w := by
    funext i
    simp [adjust, Game.mix, keep, h]
  cases p
  exact Game.Dist.mk.injEq _ _ _ _ _ _ |>.mpr he

private theorem adjusted {A B : I → J → ℝ} (hB : Game.Box B)
    (p : Game.Dist I) (y : Game.Dist J)
    (hK : K (reg A p y) (reg (flipM B) y p) ≤ r) (hh : r < reg A p y) :
    reg A (adjust A p y) y ≤ r ∧ reg (flipM B) y (adjust A p y) ≤ r := by
  let x := reg A p y
  let t := keep x
  have hx : 0 < x := r_pos.trans hh
  have ht : 0 ≤ t := (keep_bounds x).1
  have ht' : t * x = r := by
    rw [show t = r / x from if_neg hh.not_ge, div_mul_cancel₀ _ hx.ne']
  have hk : R * x + r * reg (flipM B) y p ≤ r := by
    rw [K_forms] at hK
    exact (le_max_left _ _).trans hK
  refine ⟨?_, (col_mix hB p (uniform A y) y t ht (keep_bounds _).2).trans ?_⟩
  · rw [reg, pay, adjust, avg_mix, uniform_pay]
    change best A y - (t * pay A p y + (1 - t) * best A y) ≤ r
    unfold x reg at ht'
    linarith only [ht']
  · apply le_of_mul_le_mul_left _ hx
    unfold R at hk
    linarith only [hk, ht', congrArg (fun z => z * reg (flipM B) y p) ht']

/-- This function is total, even on candidates that fail the LP test. -/
def repair (A B : I → J → ℝ) (p : Game.Dist I) (y : Game.Dist J) :
    Game.Dist I × Game.Dist J :=
  (adjust A p y, adjust (flipM B) y p)

theorem repair_ok {A B : I → J → ℝ} (hA : Game.Box A) (hB : Game.Box B)
    {p : Game.Dist I} {y : Game.Dist J}
    (hk : K (reg A p y) (reg (flipM B) y p) ≤ r) :
    Nash A B (repair A B p y).1 (repair A B p y).2 := by
  change Nash A B (adjust A p y) (adjust (flipM B) y p)
  rcases le_or_gt (reg A p y) r with hx | hx
  · rw [unchanged hx]
    rcases le_or_gt (reg (flipM B) y p) r with hy | hy
    · rw [unchanged hy]
      exact ⟨hx, hy⟩
    · rw [K_symm] at hk
      exact (adjusted (box_flip hA) y p hk hy).symm
  · have hy : reg (flipM B) y p ≤ r := by
      rw [K_forms] at hk
      have h := (le_max_left _ _).trans hk
      have hR := mul_lt_mul_of_pos_left hx R_pos
      unfold R at h hR
      apply le_of_mul_le_mul_left _ r_pos
      linarith only [h,hR]
    rw [unchanged hy]
    exact adjusted hB p y hk hx

variable {M : Model X} {d : ℕ} {A B : X → I → J → ℝ}
    {p : X → Game.Dist I} {y : X → Game.Dist J}

omit [Nonempty I] [Nonempty J] [Fintype I] in
private theorem eval_payoff (hj : Fintype.card J ≤ M.n)
    (a : Mat M d A) (hy : Vec M d y) (i : I) :
    Calc M (d+2) (fun x => avg (y x) (A x i)) :=
  Calc.sum (f := fun x j => (y x).w j * A x i j) hj fun j => (hy j).mul (a i j)

omit [Nonempty J] in
private theorem eval_best (hi : Fintype.card I ≤ M.n) (hj : Fintype.card J ≤ M.n)
    (a : Mat M d A) (hy : Vec M d y) :
    Calc M (d+3) (fun x => best (A x) (y x)) :=
  Calc.best (f := fun x i => avg (y x) (A x i)) hi (eval_payoff hj a hy)
    (fun x => ⟨⟨br (A x) (y x), rfl⟩, le_best (A x) (y x)⟩)

omit [Nonempty J] in
theorem calc_reg (hi : Fintype.card I ≤ M.n) (hj : Fintype.card J ≤ M.n)
    (a : Mat M d A) (hp : Vec M d p) (hy : Vec M d y) :
    Calc M (d+10) (fun x => reg (A x) (p x) (y x)) := by
  have hpay : Calc M (d+4) (fun x => pay (A x) (p x) (y x)) :=
    Calc.sum (f := fun x i => (p x).w i * avg (y x) (A x i)) hi
      fun i => (hp i).step.step.mul (eval_payoff hj a hy i)
  exact ((eval_best hi hj a hy).step.sub hpay).up (by omega)

omit [Nonempty J] in
private theorem eval_uniform (hi : Fintype.card I ≤ M.n) (hj : Fintype.card J ≤ M.n)
    (a : Mat M d A) (hy : Vec M d y) :
    Vec M (d+6) (fun x => uniform (A x) (y x)) := by
  have hw (i : I) : Calc M (d+4) (fun x => winner (A x) (y x) i) :=
    (eval_best hi hj a hy).ite (eval_payoff hj a hy i).step one zero
  have hsum := Calc.sum (f := fun x => winner (A x) (y x)) hi hw
  exact fun i => (hw i).step.div hsum

omit [Nonempty J] in
private theorem eval_adjust (hi : Fintype.card I ≤ M.n) (hj : Fintype.card J ≤ M.n)
    (a : Mat M d A) (hp : Vec M d p) (hy : Vec M d y) :
    Vec M (d+40) (fun x => adjust (A x) (p x) (y x)) := by
  have hr := calc_reg hi hj a hp hy
  have hkeep : Calc M (d+12) (fun x => keep (reg (A x) (p x) (y x))) :=
    hr.step.ite calc_r one (calc_r.div hr)
  have hu := eval_uniform hi hj a hy
  intro i
  have h1 := hkeep.mul ((hp i).up (by omega))
  have h2 := (one.sub hkeep).mul ((hu i).up (by omega))
  exact (h1.step.add h2).up (by omega)

theorem calc_repair (hi : Fintype.card I ≤ M.n) (hj : Fintype.card J ≤ M.n)
    (a : Mat M d A) (b : Mat M d B) (hp : Vec M d p) (hy : Vec M d y) :
    Vec M (d+40) (fun x => (repair (A x) (B x) (p x) (y x)).1) ∧
    Vec M (d+40) (fun x => (repair (A x) (B x) (p x) (y x)).2) := by
  have b' : Mat M d (fun x => flipM (B x)) := fun j i => b i j
  exact ⟨eval_adjust hi hj a hp hy, eval_adjust hj hi b' hy hp⟩

#print axioms repair_ok
#print axioms calc_reg
#print axioms calc_repair

end Stitch.Bit
end
