import Bit.Contract
import Bit.School

/-!
Polynomial bit cost of bounded-depth formulas.

A run is for a single output coordinate and all inputs of the given
shape. Costs are functions of the same input, not per-instance choices
of a cheap formula. The charge model includes repeated subexpressions,
both comparison branches, the full matrix of each LP query, its oracle
charge and reading its selected output. Arithmetic uses the rational
operation tariff of Bit.School. The host language and the implementation
of the LP routine are outside this tariff.
-/

noncomputable section
namespace Stitch.Bit

variable {X : Type}

/-- Evaluation with no sharing. The last index gives the total charge for
each input. A depth padding step has no corresponding instruction. -/
inductive Runs (M : Model X) (C : Contract M.S) : (X → ℝ) → (X → ℕ) → Prop
  | atom (i : ℕ) (hi : i < M.n) :
      Runs M C (M.input i) (fun x => width (M.input i x) + 2)
  | lit {c : ℝ} (h : Fits M.n c) :
      Runs M C (fun _ => c) (fun _ => width c + 2)
  | add {f g t u} (a : Runs M C f t) (b : Runs M C g u) :
      Runs M C (fun x => f x + g x) (fun x => t x + u x + pairTicks (f x) (g x))
  | sub {f g t u} (a : Runs M C f t) (b : Runs M C g u) :
      Runs M C (fun x => f x - g x) (fun x => t x + u x + pairTicks (f x) (g x))
  | mul {f g t u} (a : Runs M C f t) (b : Runs M C g u) :
      Runs M C (fun x => f x * g x) (fun x => t x + u x + pairTicks (f x) (g x))
  | div {f g t u} (a : Runs M C f t) (b : Runs M C g u) :
      Runs M C (fun x => f x / g x) (fun x => t x + u x + pairTicks (f x) (g x))
  | ite {f g a b s t u v} (hf : Runs M C f s) (hg : Runs M C g t)
      (ha : Runs M C a u) (hb : Runs M C b v) :
      Runs M C (fun x => if f x ≤ g x then a x else b x)
        (fun x => s x + t x + u x + v x + pairTicks (f x) (g x) + pairTicks (a x) (b x))
  | sum {U : Type} [Fintype U] {f : X → U → ℝ} {t : U → X → ℕ}
      (n : Fintype.card U ≤ M.n)
      (h : ∀ i, Runs M C (fun x => f x i) (t i)) :
      Runs M C (fun x => ∑ i, f x i) (fun x => (∑ i, t i x) + sumTicks (f x))
  | best {U : Type} [Fintype U] [Nonempty U] {f : X → U → ℝ} {t : U → X → ℕ}
      (n : Fintype.card U ≤ M.n)
      (h : ∀ i, Runs M C (fun x => f x i) (t i))
      {v : X → ℝ} (hv : ∀ x, (∃ i, v x = f x i) ∧ ∀ i, f x i ≤ v x) :
      Runs M C v (fun x => (∑ i, t i x) + maxTicks (f x))
  | lp {U V : Type} [Fintype U] [Fintype V] [Nonempty U] [Nonempty V]
      {F : X → U → V → ℝ} {t : U → V → X → ℕ}
      (n : Fintype.card U ≤ M.n) (m : Fintype.card V ≤ M.n)
      (h : ∀ i j, Runs M C (fun x => F x i j) (t i j))
      (proj : Reply U V → ℝ)
      (hp : proj = Reply.flag ∨ (∃ i, proj = fun y => y.row.w i) ∨
        (∃ j, proj = fun y => y.col.w j)) :
      Runs M C (fun x => proj (M.S.solve (F x)))
        (fun x => (∑ i, ∑ j, t i j x) + C.ticks (F x) +
          width (proj (M.S.solve (F x))) + 2)

variable {M : Model X} {n u : ℕ} {p : Polynomial ℕ}

private theorem sum_bound {I : Type} [Fintype I] {a : I → ℕ}
    (hn : Fintype.card I ≤ n) (h : ∀ i, a i ≤ u) : ∑ i, a i ≤ n*u := by
  calc
    _ ≤ ∑ _i : I, u := Finset.sum_le_sum fun i _ => h i
    _ = Fintype.card I * u := by simp
    _ ≤ n*u := Nat.mul_le_mul_right _ hn

private theorem pair_upper {x y : ℝ} (ha : Fits u x) (hb : Fits u y) (n : ℕ) :
    pairTicks x y ≤ 100*(2*((n+1)*(u+2))+4)^3 := by
  have he : u ≤ (n+1)*(u+2) := by rw [Nat.succ_mul]; omega
  exact pairTicks_le (ha.up he) (hb.up he)

private theorem binary_upper {x y z : ℝ} {a b : ℕ}
    (ha : Fits u x ∧ a ≤ u) (hb : Fits u y ∧ b ≤ u)
    (hz : Fits (2*u+2) z) :
    Fits (layerNat p n u) z ∧ a + b + pairTicks x y ≤ layerNat p n u := by
  have h := pair_upper ha.1 hb.1 n
  dsimp only [layerNat]
  constructor
  · apply hz.up
    omega
  · omega

private theorem fan_upper {z : ℝ} {a b : ℕ} (hz : Fits ((n+1)*(u+2)) z)
    (ha : a ≤ n*u) (hb : b ≤ (n+1)*(100*(2*((n+1)*(u+2))+4)^3)) :
    Fits (layerNat p n u) z ∧ a+b ≤ layerNat p n u := by
  dsimp only [layerNat]
  constructor
  · apply hz.up
    omega
  · omega


private theorem select_upper {x y a b : ℝ} {tx ty ta tb : ℕ}
    (hx : Fits u x ∧ tx ≤ u) (hy : Fits u y ∧ ty ≤ u)
    (ha : Fits u a ∧ ta ≤ u) (hb : Fits u b ∧ tb ≤ u) :
    Fits (layerNat p n u) (if x ≤ y then a else b) ∧
      tx+ty+ta+tb+pairTicks x y+pairTicks a b ≤ layerNat p n u := by
  have h := pair_upper hx.1 hy.1 n
  have k := pair_upper ha.1 hb.1 n
  have hnk := Nat.le_mul_of_pos_left (100*(2*((n+1)*(u+2))+4)^3) (show 0 < n+1 by omega)
  dsimp only [layerNat]
  constructor
  · split
    · apply ha.1.up
      omega
    · apply hb.1.up
      omega
  · omega

private theorem lp_upper {U V : Type} [Fintype U] [Fintype V] [Nonempty U] [Nonempty V]
    {F : U → V → ℝ} {t : U → V → ℕ}
    (C : Contract M.S)
    (hn : Fintype.card U ≤ M.n) (hm : Fintype.card V ≤ M.n)
    (h : ∀ i j, Fits u (F i j) ∧ t i j ≤ u)
    (proj : Reply U V → ℝ)
    (hp : proj = Reply.flag ∨ (∃ i, proj = fun y => y.row.w i) ∨
      (∃ j, proj = fun y => y.col.w j)) :
    Fits (layerNat C.time M.n u) (proj (M.S.solve F)) ∧
      (∑ i, ∑ j, t i j) + C.ticks F + width (proj (M.S.solve F)) + 2 ≤
        layerNat C.time M.n u := by
  obtain ⟨ht,hf,hr,hc⟩ := C.bound F hn hm (fun i j => (h i j).1)
  have ha : Fits (C.time.eval (M.n+u+1)) (proj (M.S.solve F)) := by
    rcases hp with rfl | ⟨i,rfl⟩ | ⟨j,rfl⟩
    · exact hf
    · exact hr _
    · exact hc _
  have hw := ha.width_le
  have hb : (∑ i, ∑ j, t i j) ≤ M.n * M.n * u := by
    rw [Nat.mul_assoc]
    exact sum_bound hn (fun i => sum_bound hm (fun j => (h i j).2))
  dsimp only [layerNat]
  constructor
  · apply ha.up
    omega
  · omega


/-- Uniform semantic evaluation and a polynomial charge bound. The same
formula computes every input of the given shape. -/
theorem cost (C : Contract M.S) {d : ℕ} {f : X → ℝ}
    (hi : ∀ i, i < M.n → ∀ x, Fits M.n (M.input i x)) (h : Calc M d f) :
    ∃ t, Runs M C f t ∧ ∀ x,
      Fits ((P C.time d).eval M.n) (f x) ∧ t x ≤ (P C.time d).eval M.n := by
  induction h with
  | atom i hn =>
    refine ⟨_, Runs.atom i hn, fun x => ?_⟩
    rw [P_zero]
    exact ⟨(hi i hn x).up (by omega), Nat.add_le_add_right (hi i hn x).width_le 2⟩
  | lit h =>
    refine ⟨_, Runs.lit h, fun _ => ?_⟩
    rw [P_zero]
    exact ⟨h.up (by omega), Nat.add_le_add_right h.width_le 2⟩
  | step _ ih =>
    obtain ⟨t,ht,h⟩ := ih
    refine ⟨t,ht,fun x => ?_⟩
    rw [P_succ]
    have hx := h x
    dsimp only [layerNat]
    exact ⟨hx.1.up (by omega), by omega⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨s,hs,a⟩ := h₁
    obtain ⟨t,ht,b⟩ := h₂
    refine ⟨_, Runs.add hs ht, fun x => ?_⟩
    rw [P_succ]
    exact binary_upper (a x) (b x) ((a x).1.add (b x).1)
  | sub _ _ h₁ h₂ =>
    obtain ⟨s,hs,a⟩ := h₁
    obtain ⟨t,ht,b⟩ := h₂
    refine ⟨_, Runs.sub hs ht, fun x => ?_⟩
    rw [P_succ]
    exact binary_upper (a x) (b x) ((a x).1.sub (b x).1)
  | mul _ _ h₁ h₂ =>
    obtain ⟨s,hs,a⟩ := h₁
    obtain ⟨t,ht,b⟩ := h₂
    refine ⟨_, Runs.mul hs ht, fun x => ?_⟩
    rw [P_succ]
    exact binary_upper (a x) (b x) ((a x).1.mul (b x).1)
  | div _ _ h₁ h₂ =>
    obtain ⟨s,hs,a⟩ := h₁
    obtain ⟨t,ht,b⟩ := h₂
    refine ⟨_, Runs.div hs ht, fun x => ?_⟩
    rw [P_succ]
    exact binary_upper (a x) (b x) ((a x).1.div (b x).1)
  | ite _ _ _ _ hf hg ha hb =>
    obtain ⟨s,hs,a⟩ := hf
    obtain ⟨t,ht,b⟩ := hg
    obtain ⟨u,hu,c⟩ := ha
    obtain ⟨v,hv,d⟩ := hb
    refine ⟨_, Runs.ite hs ht hu hv, fun x => ?_⟩
    rw [P_succ]
    exact select_upper (a x) (b x) (c x) (d x)
  | @sum d U _ f hn _ ih =>
    choose t ht h using ih
    refine ⟨_, Runs.sum (f := f) hn ht, fun x => ?_⟩
    rw [P_succ]
    have hf (i : U) := (h i x).1
    exact fan_upper (fits_sum hn hf) (sum_bound hn (fun i => (h i x).2)) (sumTicks_le hn hf)
  | @best d U _ _ f hn _ v hv ih =>
    choose t ht h using ih
    refine ⟨_, Runs.best (f := f) hn ht hv, fun x => ?_⟩
    rw [P_succ]
    obtain ⟨i,hi⟩ := (hv x).1
    have hf (j : U) := (h j x).1
    have hx : Fits ((M.n+1)*((P C.time d).eval M.n+2)) (v x) := by
      rw [hi]
      apply (hf i).up
      rw [Nat.succ_mul]
      omega
    exact fan_upper hx (sum_bound hn (fun j => (h j x).2)) (maxTicks_le hn hf)
  | @lp d U V _ _ _ _ F hn hm _ proj hp ih =>
    choose t ht h using ih
    refine ⟨_, Runs.lp (F := F) hn hm ht proj hp, fun x => ?_⟩
    rw [P_succ]
    exact lp_upper (M := M) (F := F x) (t := fun i j => t i j x)
      C hn hm (fun i j => h i j x) proj hp

#print axioms cost
end Stitch.Bit
end
