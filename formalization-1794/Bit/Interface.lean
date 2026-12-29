import Bit.SmallLP
import Bit.PairCost

/-! Non-vacuous LP *interface* bound. The gate is charged for sending
every matrix entry and receiving all coordinates, including the unused
ones. No claim about internal pivoting or ellipsoid steps is made here. -/
noncomputable section
namespace Stitch.Bit
open Finset

variable {U V : Type} [Fintype U] [Fintype V] [Nonempty U] [Nonempty V]

def Valid (F : U → V → ℝ) (y : Reply U V) :=
  (y.flag = 0 ∧ ∀ i, Game.avg y.col (F i) ≤ Game.r) ∨
  (y.flag = 1 ∧ ∀ j, Game.r < Game.avg y.row (fun i => F i j))

def Short (y : Reply U V) (b : ℕ) :=
  Fits b y.flag ∧ (∀ i, Fits b (y.row.w i)) ∧ ∀ j, Fits b (y.col.w j)

omit [Nonempty U] in
private theorem point_short (i : U) (n : ℕ) (j : U) :
    Fits n ((Game.point i).w j) := by
  classical
  unfold Game.point
  dsimp
  split
  · exact ⟨1,1,by decide,by simpa using (Nat.one_le_two_pow (n := n)),
      Nat.one_le_two_pow,by simp⟩
  exact fits_zero _

theorem short_reply (F : U → V → ℝ) :
    ∃ y, Valid F y ∧ ∀ {m n : ℕ}, Fintype.card U ≤ m → Fintype.card V ≤ m →
      (∀ i j, Fits n (F i j)) → Short y ((m+n+20)^10) := by
  classical
  let w := univ.sup fun i => univ.sup fun j => width (F i j)
  let d := max (Fintype.card U) (Fintype.card V)
  by_cases h : ∃ n, ∀ i j, Fits n (F i j)
  · obtain ⟨r,hr⟩ := h
    have hf (i j) : Fits w (F i j) := by
      apply (hr i j).at_width.up
      exact le_trans (le_sup (f := fun j => width (F i j)) (mem_univ j))
        (le_sup (f := fun i => univ.sup fun j => width (F i j)) (mem_univ i))
    have le {m n} (hu : Fintype.card U ≤ m) (hv : Fintype.card V ≤ m)
        (hn : ∀ i j, Fits n (F i j)) : (d+w+20)^10 ≤ (m+n+20)^10 := by
      have hl : w ≤ n := Finset.sup_le fun i _ => Finset.sup_le fun j _ => (hn i j).width_le
      have hd : d ≤ m := max_le hu hv
      exact Nat.pow_le_pow_left (by omega) _
    rcases small_minimax F (le_max_left _ _) (le_max_right _ _) hf with
      ⟨y,hy,hs⟩ | ⟨p,hp,hs⟩
    · refine ⟨⟨0,Game.point (Classical.arbitrary U),y⟩,.inl ⟨rfl,hs⟩,?_⟩
      intro m n hu hv hn
      exact ⟨fits_zero _,point_short _ _,fun j => (hy j).up (le hu hv hn)⟩
    · refine ⟨⟨1,p,Game.point (Classical.arbitrary V)⟩,.inr ⟨rfl,hs⟩,?_⟩
      intro m n hu hv hn
      exact ⟨⟨1,1,by decide,by simp; exact Nat.one_le_two_pow,Nat.one_le_two_pow,by simp⟩,
        fun i => (hp i).up (le hu hv hn), point_short _ _⟩
  · have any : ∃ y, Valid F y := by
      rcases Game.finite_minimax U V F with ⟨y,hy⟩ | ⟨p,hp⟩
      · exact ⟨⟨0,Game.point (Classical.arbitrary U),y⟩,.inl ⟨rfl,hy⟩⟩
      · exact ⟨⟨1,p,Game.point (Classical.arbitrary V)⟩,.inr ⟨rfl,hp⟩⟩
    obtain ⟨y,hy⟩ := any
    exact ⟨y,hy,fun {_ n} _ _ hn => (h ⟨n,hn⟩).elim⟩

def shortSolver : Solver where
  solve F := (short_reply F).choose

instance short_exact : Exact shortSolver where
  spec F := (short_reply F).choose_spec.1

def ioCharge (F : U → V → ℝ) (y : Reply U V) : ℕ :=
  1 + (∑ i, ∑ j, writeTicks (F i j)) + writeTicks y.flag +
    (∑ i, writeTicks (y.row.w i)) + (∑ j, writeTicks (y.col.w j))

def ioBound (s : ℕ) : ℕ :=
  1 + s*(s*(2*s+4)) + (2*((s+20)^10)+4) +
    s*(2*((s+20)^10)+4) + s*(2*((s+20)^10)+4)

def ioPoly : Polynomial ℕ :=
  let s : Polynomial ℕ := Polynomial.X
  1 + s*(s*(2*s+4)) + (2*((s+20)^10)+4) +
    s*(2*((s+20)^10)+4) + s*(2*((s+20)^10)+4)

theorem io_eval (s : ℕ) : ioPoly.eval s = ioBound s := by
  simp [ioPoly, ioBound]

private theorem count {I : Type} [Fintype I] {s w : ℕ} {f : I → ℕ}
    (h : Fintype.card I ≤ s) (hf : ∀ i, f i ≤ w) : ∑ i, f i ≤ s*w := by
  calc
    _ ≤ ∑ _ : I, w := sum_le_sum fun i _ => hf i
    _ = Fintype.card I * w := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ h

private theorem charge_le {x : ℝ} {n : ℕ} (h : Fits n x) : writeTicks x ≤ 2*n+4 :=
  Nat.add_le_add_right (Nat.mul_le_mul_left _ h.width_le) _

theorem io_charge_le (F : U → V → ℝ) {m n : ℕ}
    (hu : Fintype.card U ≤ m) (hv : Fintype.card V ≤ m) (hf : ∀ i j, Fits n (F i j)) :
    ioCharge F (shortSolver.solve F) ≤ ioBound (m+n+1) := by
  let s := m+n+1
  have u : Fintype.card U ≤ s := by omega
  have v : Fintype.card V ≤ s := by omega
  have w : (m+n+20)^10 ≤ (s+20)^10 := Nat.pow_le_pow_left (by omega) _
  have hy : Short (shortSolver.solve F) ((m+n+20)^10) := (short_reply F).choose_spec.2 hu hv hf
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl
    (count u fun i => count v fun j => charge_le ((hf i j).up (by change n ≤ s; omega))))
    (charge_le (hy.1.up w))) (count u fun i => charge_le ((hy.2.1 i).up w)))
    (count v fun j => charge_le ((hy.2.2 j).up w))

/-- An oracle-access cost model, excluding the internal LP algorithm. -/
def ioContract : Contract shortSolver where
  time := ioPoly
  ticks F := ioCharge F (shortSolver.solve F)
  bound := by
    intro U V _ _ _ _ m n F hu hv hf
    dsimp only
    rw [io_eval]
    have h : Short (shortSolver.solve F) ((m+n+20)^10) := (short_reply F).choose_spec.2 hu hv hf
    have l : (m+n+20)^10 ≤ ioBound (m+n+1) := by
      have k : (m+n+20)^10 ≤ (m+n+1+20)^10 := Nat.pow_le_pow_left (by omega) _
      unfold ioBound
      omega
    exact ⟨io_charge_le F hu hv hf, h.1.up l, fun i => (h.2.1 i).up l,
      fun j => (h.2.2 j).up l⟩

#print axioms short_reply
#print axioms ioContract
end Stitch.Bit
end
