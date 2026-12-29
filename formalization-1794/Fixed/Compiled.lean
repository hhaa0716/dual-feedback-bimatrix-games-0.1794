import Fixed.CodeTicks
import Fixed.SizeBudget
import Fixed.Raw
import Fixed.MWCost
import Bit.Canonical

/-! For every derivation of a run, build one finite, rational expression
valid across the whole input family. The size bound is pointwise, even
when the charge varies with the input. -/
namespace Stitch.Fixed
open Bit

private theorem lit_size {n : ℕ} {q : ℚ} (h : Fits n (q : ℝ)) :
    (Code.lit q).size ≤ 16*n+100 := by
  obtain ⟨h₁,h₂⟩ := reduced h
  rw [← Int.natCast_natAbs] at h₁
  have h₃ : q.num.natAbs ≤ 2^n := by exact_mod_cast h₁
  have h₄ : 2^n < (2 : ℕ)^(n+1) := by
    rw [pow_succ]
    have h₅ := Nat.one_le_two_pow (n := n)
    omega
  have h₆ := Nat.size_le.mpr (h₃.trans_lt h₄)
  have h₇ := Nat.size_le.mpr (h₂.trans_lt h₄)
  rw [Code.size]
  omega

private theorem quota_self (b t : ℕ) : b ≤ quota b t :=
  Nat.le_mul_of_pos_right _ (by omega)

private theorem mw_lower {U V : Type} [Fintype U] [Fintype V] [Nonempty U] [Nonempty V]
    (F : U → V → ℝ) : Fintype.card U * Fintype.card V ≤ (rawContract mwContract).ticks F := by
  change _ ≤ mwTicks F
  exact (card_input F).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

variable {I J : Type} [Fintype I] [Fintype J] {l N : ℕ}
    {f : Family I J l → ℝ} {t : Family I J l → ℕ}

theorem compile_with (h : Runs (machine rawSolver N) (rawContract mwContract) f t)
    (a : Family I J l → ℕ → ℚ)
    (ha : ∀ x i, (a x i : ℝ) = (machine rawSolver N).input i x) :
    ∃ c : Code, ∀ x, (c.eval (a x) : ℝ) = f x ∧ c.ticks (a x) = t x ∧
      c.size ≤ quota (16*(N+5000+2*l)+100) (t x) := by
  let B := 16*(N+5000+2*l)+100
  have hb : 4 ≤ B := by dsimp only [B]; omega
  induction h with
  | atom i hi =>
    change i < N+5000+2*l at hi
    refine ⟨.atom i,fun x => ⟨ha x i,?_,?_⟩⟩
    · rw [Code.ticks, ← rational_width, ha]
    rw [Code.size]
    exact le_trans (by omega) (quota_self _ _)
  | @lit r hr =>
    obtain ⟨q,rfl⟩ := hr.q
    refine ⟨.lit q,fun _ => ⟨rfl, ?_, (lit_size hr).trans (quota_self _ _)⟩⟩
    simp only [Code.ticks, rational_width]
  | add _ _ hx hy =>
    obtain ⟨u,hu⟩ := hx
    obtain ⟨v,hv⟩ := hy
    refine ⟨.add u v, fun x => ⟨?_,?_,?_⟩⟩
    · rw [Code.eval, Rat.cast_add, (hu x).1, (hv x).1]
    · rw [Code.ticks, (hu x).2.1, (hv x).2.1, ratPairTicks_eq, (hu x).1, (hv x).1]
    rw [Code.size]
    refine le_trans ?_ (quota_bin (hu x).2.2 (hv x).2.2 (le_trans (by decide : 1 ≤ 2) (pair_one _ _)))
    change 4 + _ + _ ≤ B + _ + _
    omega
  | sub _ _ hx hy =>
    obtain ⟨u,hu⟩ := hx
    obtain ⟨v,hv⟩ := hy
    refine ⟨.sub u v, fun x => ⟨?_,?_,?_⟩⟩
    · rw [Code.eval, Rat.cast_sub, (hu x).1, (hv x).1]
    · rw [Code.ticks, (hu x).2.1, (hv x).2.1, ratPairTicks_eq, (hu x).1, (hv x).1]
    rw [Code.size]
    refine le_trans ?_ (quota_bin (hu x).2.2 (hv x).2.2 (le_trans (by decide : 1 ≤ 2) (pair_one _ _)))
    change 4 + _ + _ ≤ B + _ + _
    omega
  | mul _ _ hx hy =>
    obtain ⟨u,hu⟩ := hx
    obtain ⟨v,hv⟩ := hy
    refine ⟨.mul u v, fun x => ⟨?_,?_,?_⟩⟩
    · rw [Code.eval, Rat.cast_mul, (hu x).1, (hv x).1]
    · rw [Code.ticks, (hu x).2.1, (hv x).2.1, ratPairTicks_eq, (hu x).1, (hv x).1]
    rw [Code.size]
    refine le_trans ?_ (quota_bin (hu x).2.2 (hv x).2.2 (le_trans (by decide : 1 ≤ 2) (pair_one _ _)))
    change 4 + _ + _ ≤ B + _ + _
    omega
  | div _ _ hx hy =>
    obtain ⟨u,hu⟩ := hx
    obtain ⟨v,hv⟩ := hy
    refine ⟨.div u v, fun x => ⟨?_,?_,?_⟩⟩
    · rw [Code.eval, Rat.cast_div, (hu x).1, (hv x).1]
    · rw [Code.ticks, (hu x).2.1, (hv x).2.1, ratPairTicks_eq, (hu x).1, (hv x).1]
    rw [Code.size]
    refine le_trans ?_ (quota_bin (hu x).2.2 (hv x).2.2 (le_trans (by decide : 1 ≤ 2) (pair_one _ _)))
    change 4 + _ + _ ≤ B + _ + _
    omega
  | ite _ _ _ _ hx hy hz hw =>
    obtain ⟨u,hu⟩ := hx
    obtain ⟨v,hv⟩ := hy
    obtain ⟨r,hr⟩ := hz
    obtain ⟨s,hs⟩ := hw
    refine ⟨.branch u v r s, fun x => ⟨?_,?_,?_⟩⟩
    · simp only [Code.eval, ← (hu x).1, ← (hv x).1, Rat.cast_le]
      split
      · exact (hr x).1
      · exact (hs x).1
    · rw [Code.ticks, (hu x).2.1, (hv x).2.1, (hr x).2.1, (hs x).2.1,
        ratPairTicks_eq, ratPairTicks_eq, (hu x).1, (hv x).1, (hr x).1, (hs x).1]
    rw [Code.size]
    refine le_trans ?_ (quota_ite (hu x).2.2 (hv x).2.2 (hr x).2.2 (hs x).2.2 (pair_one _ _))
    change 4 + _ + _ + _ + _ ≤ B + _ + _ + _ + _
    omega
  | @sum U _ f t hn _ ih =>
    choose z hz using ih
    refine ⟨.total _ (Code.reindex z), fun x => ⟨?_,?_,?_⟩⟩
    · exact Code.total_eval (fun i => (hz i x).1)
    · exact Code.total_ticks (f := f x) (t := fun i => t i x) (fun i => (hz i x).1)
        (fun i => (hz i x).2.1)
    rw [Code.size, Code.size_sum]
    change Fintype.card U ≤ N+5000+2*l at hn
    refine le_trans ?_ (quota_sum (a := fun i => (z i).size) (t := fun i => t i x)
      (fun i => (hz i x).2.2) (card_sum (f x)))
    omega
  | @best U _ _ f t hn _ v hv ih =>
    choose z hz using ih
    let seed := Fintype.equivFin U (Classical.arbitrary U)
    refine ⟨.best _ seed (Code.reindex z), fun x => ⟨?_,?_,?_⟩⟩
    · exact Code.best_eval seed (fun i => (hz i x).1) (hv x)
    · exact Code.best_ticks (f := f x) (t := fun i => t i x) (fun i => (hz i x).1)
        (fun i => (hz i x).2.1)
    rw [Code.size, Code.size_sum]
    change Fintype.card U ≤ N+5000+2*l at hn
    refine le_trans ?_ (quota_sum (a := fun i => (z i).size) (t := fun i => t i x)
      (fun i => (hz i x).2.2) (card_max (f x)))
    omega
  | @lp U V _ _ _ _ F t hn hm _ proj hp ih =>
    choose z hz using ih
    obtain ⟨p,hp'⟩ := Code.lp_eval proj hp
    refine ⟨.lp _ _ p (Code.matrix z), fun x => ⟨?_,?_,?_⟩⟩
    · exact hp' (F x) z (a x) (fun i j => (hz i j x).1)
    · exact Code.matrix_ticks (F := F x) (t := fun i j => t i j x)
        (fun i j => (hz i j x).1) (fun i j => (hz i j x).2.1)
        (hp' (F x) z (a x) (fun i j => (hz i j x).1))
    rw [Code.size, Code.size_matrix]
    change Fintype.card U ≤ N+5000+2*l at hn
    change Fintype.card V ≤ N+5000+2*l at hm
    refine le_trans ?_ (quota_lp (a := fun i j => (z i j).size) (t := fun i j => t i j x)
      (fun i j => (hz i j x).2.2) (mw_lower (F x)))
    omega

#print axioms compile_with
end Stitch.Fixed


