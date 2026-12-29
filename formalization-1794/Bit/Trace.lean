import Bit.Round
import Bit.History

noncomputable section
namespace Stitch.Bit
open Interpolation Application Charts

variable {I J L V W C X : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype V]
    [Fintype W] [Fintype C] [Nonempty I] [Nonempty J] [Nonempty C]
    {vertex : L → Prediction.Label} {Δ : ℝ}

variable (G : Atlas L V W C vertex Δ) (T : ℕ) (S : Solver) [Exact S] (A B : I → J → ℝ)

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

theorem failure (h : ¬ ∃ i, Passed A B (probe G T S A B i)) :
    ∀ i, Game.Fails A B (Game.point i) := by
  intro i y
  by_contra! hk
  exact h ⟨.inl i,y,(Game.fixed_iff _ _ _ _).mpr hk⟩

theorem hit (cert : Endgame.StaticHyp Endgame.windows) (mesh : Mesh Δ)
    (ht : Selection.horizon (Endgame.depth Endgame.base Endgame.windows) (Fintype.card L) ≤ T)
    (hA : Game.Box A) (hB : Game.Box B) (hs : Game.Safe A (S.solve A).row)
    (hi : ∀ i, Game.Fails A B (Game.point i))
    (hj : ∀ j, Game.Fails (Game.flipM B) (Game.flipM A) (Game.point j)) :
    ∃ i, Passed A B (probe G T S A B i) := by
  have state := prepare (Game.finite_minimax _ _) hs hi hj
  obtain ⟨t,_,h⟩ := (program G S A B).terminates cert hA hB state mesh ht
    (trace_spec G T S A B)
  rcases h with ⟨v,hv⟩ | ⟨_,w,hw⟩
  · exact ⟨.inr (t,.inl v),hv⟩
  · exact ⟨.inr (t,.inr w),hw⟩

theorem calc_anchor {M : Model X} {d : ℕ} {A : X → I → J → ℝ}
    (hi : Fintype.card I ≤ M.n) (hj : Fintype.card J ≤ M.n) (a : Mat M d A) :
    Vec M (d+1) (fun x => (M.S.solve (A x)).row) ∧
    Vec M (d+1) (fun x => (M.S.solve (A x)).col) := by
  exact ⟨fun i => Calc.lp (F := A) hi hj a (fun y => y.row.w i) (.inr (.inl ⟨i,rfl⟩)),
    fun j => Calc.lp (F := A) hi hj a (fun y => y.col.w j) (.inr (.inr ⟨j,rfl⟩))⟩

end Stitch.Bit
end
