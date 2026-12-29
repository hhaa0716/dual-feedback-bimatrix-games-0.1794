import Stitch.Reduction

/-! Dynamic hypotheses with explicit slack for fixed-precision LP queries. -/
namespace Stitch.Robust
open Prediction Endgame Static Freeze Selection
variable {L U J : Type*} [Fintype L] [Fintype U] {T K : ℕ}

structure Input (d : Data L U T K) (B D : ℕ) (Δ : ℝ) (P C : J → U → ℝ)
    (M : State T → ℝ) (N : Fin T → ℝ) : Prop where
  lengths : ∀ i : Fin K, d.n i = Windows.len B i.val
  mesh : Δ*((D:ℝ)+1) ≤ 1/10^18
  nonneg : 0 ≤ Δ
  near : History.Near d.weights d.x d.vertex Δ
  u₀ : d.u 0 = d.anchor
  v₀ : d.v 0 = d.anchor
  row : ∀ j t, InUnit (P j t)
  col : ∀ j t, InUnit (C j t)
  safe : ∀ j, r - 1/10^24 ≤ avg d.anchor (P j)
  capUV : ∀ j p, Prob p → avg p (P j) + avg p (C j) ≤ 2-q + 1/10^23
  best : ∀ t, InUnit (M t)
  bestU : ∀ t, N t ≤ 1
  root : ∀ j, avg d.anchor (C j) ≤ M 0
  bestAt : ∀ (t : Fin T) j, avg (actual d t.val) (C j) ≤ M t.succ
  slopeA : ∀ t : Fin T, slope (d.x (t.val+1) 0)
  slopeB : ∀ t : Fin T, slope (d.x (t.val+1) 1)
  compare : ∀ s : Fin T, ∃ j e : J, ∃ z : ℝ,
    slope z ∧ M s.succ = avg (actual d s.val) (C j) ∧
    avg d.anchor (C j) - avg d.anchor (C e) ≤ cap z + 1/10^22 ∧
    ∀ p, Prob p → avg p (C j) + z*avg p (P j) - avg p (C e) ≤ R*z-r + 1/10^22

  first : ∀ (t : Fin T) j, let a := d.x (t.val+1) 0;
    r*(1+a)-25/10^18 ≤
      (avg (d.u t.succ) (P j) - avg (actual d t.val) (P j)) +
      a*(M t.succ - avg (actual d t.val) (C j))
  second : ∀ (t : Fin T) j, let b := d.x (t.val+1) 1;
    r*(1+b)-25/10^18 ≤
      (avg (d.v t.succ) (P j) - avg (d.u t.succ) (P j)) +
      b*(N t - avg (d.u t.succ) (C j))

end Stitch.Robust
