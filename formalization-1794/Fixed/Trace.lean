import Fixed.Round
import Fixed.Weak
import Fixed.Bounds
import Fixed.Robust
import Bit.History

noncomputable section
namespace Stitch.Fixed
open Bit Interpolation Application Charts

variable {I J L V W C X : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype V]
    [Fintype W] [Fintype C] [Nonempty I] [Nonempty J] [Nonempty C]
    {vertex : L → Prediction.Label} {Δ : ℝ}

variable (G : Atlas L V W C vertex Δ) (T : ℕ) (S : Solver) (A B : I → J → ℝ)

def trace : Run L I T :=
  ((program G S A B).trajectory (S.solve A).row T).choose

theorem trace_spec :
    (program G S A B).Executes (S.solve A).row (trace G T S A B) :=
  ((program G S A B).trajectory (S.solve A).row T).choose_spec

abbrev Trial (I V W : Type) (T : ℕ) := I ⊕ (Fin T × (V ⊕ W))

def probe : Trial I V W T → Prob I
  | .inl i => prob (Game.point i)
  | .inr (t,.inl v) => mix (G.toBase v) (prediction (trace G T S A B).data t)
  | .inr (t,.inr w) => mix (G.toFirst w)
      (G.row₁ (prediction (trace G T S A B).data t) (oracle S A B))

def passes (i : Trial I V W T) := (query S A B (probe G T S A B i)).flag ≤ 0

variable [Reliable S]

theorem failure (hA : Game.Box A) (hB : Game.Box B)
    (h : ¬ ∃ i, passes G T S A B i) :
    ∀ i, ∃ π, Weak.Dual A B (prob (Game.point i)) π := by
  intro i
  exact ⟨_,miss S hA hB _ (fun hp => h ⟨.inl i,hp⟩)⟩

theorem hit (cert : Endgame.StaticHyp Endgame.windows) (mesh : Mesh Δ)
    (ht : Selection.horizon (Endgame.depth Endgame.base Endgame.windows) (Fintype.card L) ≤ T)
    (hA : Game.Box A) (hB : Game.Box B)
    (hs : ∀ j, Weak.r < Game.avg (S.solve A).row (fun i => A i j))
    (hi : ∀ i, ∃ π, Weak.Dual A B (prob (Game.point i)) π)
    (hj : ∀ j, ∃ π, Weak.Dual (Game.flipM B) (Game.flipM A) (prob (Game.point j)) π)
    (h : ¬ ∃ i, passes G T S A B i) : False := by
  let H := trace G T S A B
  obtain ⟨ha,hv,hstep⟩ := trace_spec G T S A B
  have valid (t : Fin T) : (H.step t).Valid H.vertex Δ := by
    unfold H
    rw [hstep t,hv]
    exact (program G S A B).valid _
  have safe : ∀ j, Weak.r < Game.avg H.anchor (fun i => A i j) := by
    unfold H
    rw [ha]
    exact hs
  refine Robust.dynamic_discrete_1794 cert ht
    (Weak.input H hA hB safe hi hj mesh valid ?_ ?_)
  · intro t k
    let p := prediction H.data t
    let c := ((program G S A B).select p).1
    let v := (G.piece c).first k
    have hm : Weak.Dual A B (mix (G.toBase v) p)
        (G.reply₁ p (oracle S A B) v) :=
      miss S hA hB _ (fun hp => h ⟨.inr (t,.inl v),hp⟩)
    unfold v at hm
    rw [G.first, push_mix] at hm
    unfold Run.firstInput Run.p H
    rw [hstep t]
    exact hm
  · intro t k
    let p := prediction H.data t
    let c := ((program G S A B).select p).1
    let w := (G.piece c).second k
    have hm : Weak.Dual A B (mix (G.toFirst w) (G.row₁ p (oracle S A B)))
        (G.reply₂ p (oracle S A B) w) :=
      miss S hA hB _ (fun hp => h ⟨.inr (t,.inr w),hp⟩)
    unfold w at hm
    rw [G.second, push_mix] at hm
    unfold Run.secondInput H
    rw [hstep t]
    exact hm

theorem calc_anchor {M : Model X} {d : ℕ} {A : X → I → J → ℝ}
    (hi : Fintype.card I ≤ M.n) (hj : Fintype.card J ≤ M.n) (a : Mat M d A) :
    Vec M (d+1) (fun x => (M.S.solve (A x)).row) ∧
    Vec M (d+1) (fun x => (M.S.solve (A x)).col) := by
  exact ⟨fun i => Calc.lp (F := A) hi hj a (fun y => y.row.w i) (.inr (.inl ⟨i,rfl⟩)),
    fun j => Calc.lp (F := A) hi hj a (fun y => y.col.w j) (.inr (.inr ⟨j,rfl⟩))⟩

end Stitch.Fixed
end


