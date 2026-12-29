import Fixed.Code
import Fixed.MW

/-!
The two classes of matrix queries in one orientation have the same
column labels. Their row labels are either the actions themselves or
two ordered copies of them. An extension to other types is used only
to instantiate the abstract solver interface. The concrete gate
identities below remove this extension and specify all permutations.
-/
namespace Stitch.Uniform
open Bit Fixed

private def splitBool {m : ℕ} : Fin m × Bool ≃ Fin m ⊕ Fin m where
  toFun k := if k.2 then .inr k.1 else .inl k.1
  invFun := Sum.elim (fun i => (i,false)) (fun i => (i,true))
  left_inv := by rintro ⟨i,b⟩; cases b <;> rfl
  right_inv := by rintro (i | i) <;> rfl

/-- First all false rows, followed by all true rows. -/
def rank {m : ℕ} : Fin m × Bool ≃ Fin (m+m) :=
  splitBool.trans finSumFinEquiv

@[simp] theorem rank_val {m : ℕ} (k : Fin m × Bool) :
    (rank k).val = if k.2 then m + k.1.val else k.1.val := by
  rcases k with ⟨i,b⟩
  cases b <;> rfl

noncomputable section
namespace Oriented

structure Axis (U : Type) where
  len : ℕ
  idx : U ≃ Fin len
  pos : NeZero len

attribute [instance] Axis.pos

variable {U V : Type} [Fintype U] [Fintype V] [Nonempty U] [Nonempty V]
    {m n : ℕ} [NeZero m] [NeZero n]

def straight (m : ℕ) [NeZero m] : Axis (Fin m) :=
  ⟨m, Equiv.refl _, inferInstance⟩

def paired (m : ℕ) [NeZero m] : Axis (Fin m × Bool) :=
  ⟨m+m, rank, inferInstance⟩

private def other (U : Type) [Fintype U] [Nonempty U] : Axis U :=
  ⟨Fintype.card U, Fintype.equivFin U, inferInstance⟩

open scoped Classical in
def rows (m : ℕ) [NeZero m] (U : Type) [Fintype U] [Nonempty U] : Axis U :=
  if h : U = Fin m then h.symm ▸ straight m
  else if h : U = (Fin m × Bool) then h.symm ▸ paired m
  else other U

open scoped Classical in
def cols (n : ℕ) [NeZero n] (V : Type) [Fintype V] [Nonempty V] : Axis V :=
  if h : V = Fin n then h.symm ▸ straight n else other V

theorem rows_eq : rows m (Fin m) = straight m := by
  unfold rows
  rw [dif_pos rfl]

theorem cols_eq : cols n (Fin n) = straight n := by
  unfold cols
  rw [dif_pos rfl]

theorem paired_eq : rows m (Fin m × Bool) = paired m := by
  have ne : (Fin m × Bool) ≠ Fin m := by
    intro e
    have h := Fintype.card_congr (Equiv.cast e)
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at h
    have := NeZero.ne m
    omega
  unfold rows
  rw [dif_neg ne, dif_pos rfl]

open Feedback.ApproximateLP Feedback.ApproximateEncodedOracle

omit [Nonempty U] in
private def dist (e : Axis U) (a : Fin e.len → ℚ)
    (hn : ∀ i, 0 ≤ a i) (ht : ∑ i, a i = 1) : Game.Dist U where
  w i := (a (e.idx i) : ℝ)
  nn i := by exact_mod_cast hn (e.idx i)
  total := by
    calc
      _ = ∑ k, (a k : ℝ) := Fintype.sum_equiv e.idx _ _ (fun _ => rfl)
      _ = 1 := by exact_mod_cast ht

def clamp (A : Fin m → Fin n → ℚ) (i : Fin m) (j : Fin n) : ℚ :=
  max (-1) (min 1 (A i j))

omit [NeZero m] [NeZero n] in
theorem clamp_box (A : Fin m → Fin n → ℚ) : ∀ i j, -1 ≤ clamp A i j ∧ clamp A i j ≤ 1 :=
  fun _ _ => ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

def make (u : Axis U) (v : Axis V) (A : Fin u.len → Fin v.len → ℚ) : Reply U V :=
  let z := certificate (clamp A) mwN mwN_pos (clamp_box A)
  ⟨if z.upper ≤ 897/5000 then 0 else 1,dist u z.x z.x_nonneg z.x_sum,dist v z.y z.y_nonneg z.y_sum⟩

omit [Nonempty U] [Nonempty V] in
theorem make_valid (u : Axis U) (v : Axis V) (A : Fin u.len → Fin v.len → ℚ)
    (F : U → V → ℝ) (he : ∀ i j, (A (u.idx i) (v.idx j) : ℝ) = F i j)
    (hb : ∀ i j, -1 ≤ F i j ∧ F i j ≤ 1) : mwValid F (make u v A) := by
  have hc (i j) : (clamp A (u.idx i) (v.idx j) : ℝ) = F i j := by
    unfold clamp
    push_cast
    rw [he,min_eq_right (hb i j).2,max_eq_right (hb i j).1]
  let z := certificate (clamp A) mwN mwN_pos (clamp_box A)
  by_cases hu : z.upper ≤ 897/5000
  · left
    refine ⟨if_pos hu, ?_⟩
    intro i
    calc
      _ = ∑ l, (clamp A (u.idx i) l : ℝ) * (z.y l : ℝ) := by
        refine Fintype.sum_equiv v.idx _ _ (fun j => ?_)
        rw [hc,mul_comm]
        rfl
      _ ≤ Game.r := by
        unfold Game.r
        have hv := Rat.cast_le (K := ℝ) |>.mpr ((z.primal (u.idx i)).trans hu)
        push_cast at hv
        exact hv
  right
  refine ⟨if_neg hu, ?_⟩
  intro j
  have hl : (897 : ℚ)/5000 - 1/10^24 < z.lower := by
    have hgap := z.gap
    unfold mwN at hgap
    norm_num at hgap
    linarith only [lt_of_not_ge hu, hgap]
  calc
    Weak.r < ∑ k, (z.x k : ℝ) * (clamp A k (v.idx j) : ℝ) := by
      unfold Weak.r Game.r
      have hv := Rat.cast_lt (K := ℝ) |>.mpr (hl.trans_le (z.dual (v.idx j)))
      push_cast at hv
      exact hv
    _ = _ := by
      symm
      refine Fintype.sum_equiv u.idx _ _ (fun i => ?_)
      rw [hc]
      rfl

open scoped Classical in
def dispatch (u : Axis U) (v : Axis V) (F : U → V → ℝ) : Reply U V :=
  if h : ∃ A : Fin u.len → Fin v.len → ℚ, ∀ i j, (A (u.idx i) (v.idx j) : ℝ) = F i j then
    make u v h.choose
  else mw.solve F

theorem dispatch_valid (u : Axis U) (v : Axis V) (F : U → V → ℝ)
    (hb : ∀ i j, -1 ≤ F i j ∧ F i j ≤ 1) : mwValid F (dispatch u v F) := by
  unfold dispatch
  split
  · rename_i h
    exact make_valid u v _ F h.choose_spec hb
  exact Reliable.spec (S := mw) F hb

theorem dispatch_eq (u : Axis U) (v : Axis V) (A : Fin u.len → Fin v.len → ℚ)
    (F : U → V → ℝ) (he : ∀ i j, (A (u.idx i) (v.idx j) : ℝ) = F i j) :
    dispatch u v F = make u v A := by
  have h : ∃ B : Fin u.len → Fin v.len → ℚ, ∀ i j, (B (u.idx i) (v.idx j) : ℝ) = F i j :=
    ⟨A,he⟩
  rw [dispatch,dif_pos h]
  apply congrArg (make u v)
  funext k l
  obtain ⟨i,rfl⟩ := u.idx.surjective k
  obtain ⟨j,rfl⟩ := v.idx.surjective l
  exact Rat.cast_injective (α := ℝ) ((h.choose_spec i j).trans (he i j).symm)

end Oriented

open Oriented

def solver (m n : ℕ) [NeZero m] [NeZero n] : Solver where
  solve {U V} _ _ _ _ F := dispatch (rows m U) (cols n V) F

instance reliable (m n : ℕ) [NeZero m] [NeZero n] : Reliable (solver m n) where
  spec F hb := dispatch_valid _ _ F hb

variable {m n : ℕ} [NeZero m] [NeZero n]

section First
variable {F : Fin m → Fin n → ℝ} {A : Fin m → Fin n → ℚ}

private theorem first_eq (h : ∀ i j, (A i j : ℝ) = F i j) :
    (solver m n).solve F = make (straight m) (straight n) A := by
  unfold solver
  dsimp only
  rw [rows_eq,cols_eq]
  exact dispatch_eq _ _ _ _ h

theorem gate_flag (h : ∀ i j, (A i j : ℝ) = F i j) :
    (Code.gate none A : ℝ) = ((solver m n).solve F).flag := by
  rw [first_eq h,Code.gate]
  simp only [apply_ite Rat.cast,Rat.cast_zero,Rat.cast_one]
  rfl

theorem gate_row (h : ∀ i j, (A i j : ℝ) = F i j) (i : Fin m) :
    (Code.gate (some (.inl i)) A : ℝ) = ((solver m n).solve F).row.w i := by
  rw [first_eq h]
  rfl

theorem gate_col (h : ∀ i j, (A i j : ℝ) = F i j) (j : Fin n) :
    (Code.gate (some (.inr j)) A : ℝ) = ((solver m n).solve F).col.w j := by
  rw [first_eq h]
  rfl

end First

section Second
variable {F : Fin m × Bool → Fin n → ℝ} {A : Fin (m+m) → Fin n → ℚ}

private theorem second_eq (h : ∀ i j, (A (rank i) j : ℝ) = F i j) :
    (solver m n).solve F = make (paired m) (straight n) A := by
  unfold solver
  dsimp only
  rw [paired_eq,cols_eq]
  exact dispatch_eq _ _ _ _ h

theorem gate2_flag (h : ∀ i j, (A (rank i) j : ℝ) = F i j) :
    (Code.gate none A : ℝ) = ((solver m n).solve F).flag := by
  rw [second_eq h,Code.gate]
  simp only [apply_ite Rat.cast,Rat.cast_zero,Rat.cast_one]
  rfl

theorem gate2_row (h : ∀ i j, (A (rank i) j : ℝ) = F i j) (i : Fin m × Bool) :
    (Code.gate (some (.inl (rank i))) A : ℝ) = ((solver m n).solve F).row.w i := by
  rw [second_eq h]
  rfl

theorem gate2_col (h : ∀ i j, (A (rank i) j : ℝ) = F i j) (j : Fin n) :
    (Code.gate (some (.inr j)) A : ℝ) = ((solver m n).solve F).col.w j := by
  rw [second_eq h]
  rfl

end Second

#print axioms reliable
#print axioms gate_col
#print axioms gate2_row
end
end Stitch.Uniform
