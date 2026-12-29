import Stitch.QGrid
import Stitch.GridExecution
import Stitch.QProject

/-!
# Rational fixed-point choices on the nested triangular grid

The two affine equations on a given second-level cell use the same
three weights. Once an LP response is fixed at each vertex, all
coefficients in both equations are rational for rational predictions.
One simultaneous projection of the weights leaves both equations true
in the very same cell, including when the fixed point is on an edge.
-/
noncomputable section
namespace Stitch.Rational
open Interpolation Application Charts Prediction

variable {L V W C I J : Type} [Fintype L] [Fintype V] [Fintype W]
  [Fintype I] [Fintype J] {vertex : L → Label} {Δ : ℝ} {G : Atlas L V W C vertex Δ}

theorem q_reply₁ (hg : QAtlas G) {p : L → Prob I} (hp : ∀ l, QProb (p l))
    {o : Prob I → Game.Dist (I × Bool)} (hq : ∀ u, QProb u → QDist (o u)) (v : V) :
    QDist (G.reply₁ p o v) :=
  hq _ (q_mix _ _ (hg.base v) hp)

theorem q_row₁ (hg : QAtlas G) {p : L → Prob I} (hp : ∀ l, QProb (p l))
    {o : Prob I → Game.Dist (I × Bool)} (hq : ∀ u, QProb u → QDist (o u)) (v : V) :
    QProb (G.row₁ p o v) :=
  q_normalize _ (q_reply₁ hg hp hq v)

theorem q_reply₂ (hg : QAtlas G) {p : L → Prob I} (hp : ∀ l, QProb (p l))
    {o : Prob I → Game.Dist (I × Bool)} (hq : ∀ u, QProb u → QDist (o u)) (w : W) :
    QDist (G.reply₂ p o w) :=
  hq _ (q_mix _ _ (hg.first w) (q_row₁ hg hp hq))

theorem q_values (hg : QAtlas G) {p : L → Prob I} (hp : ∀ l, QProb (p l))
    {o : Prob I → Game.Dist (I × Bool)} (hq : ∀ u, QProb u → QDist (o u)) (w : W) :
    Q (G.values p o w).1 ∧ Q (G.values p o w).2 :=
  ⟨q_mean (G.toFirst w) (hg.first w) (g := fun v => Game.slope (G.reply₁ p o v))
     (fun v => q_slope _ (q_reply₁ hg hp hq v)),
   q_slope _ (q_reply₂ hg hp hq w)⟩

theorem q_corners (hg : QAtlas G) (c : C) (k : Fin 3) :
    Q ((G.piece c).corners vertex k).1 ∧ Q ((G.piece c).corners vertex k).2 := by
  have h (i : Fin 2) : Q (mean ((G.piece c).cw k) fun j =>
      mean ((G.piece c).cv j) fun u => vertex ((G.piece c).label u) i) :=
    q_mean _ (hg.cw c k) (fun j =>
      q_mean _ (hg.cv c j) (fun u => hg.label ((G.piece c).label u) i))
  exact ⟨h 0,h 1⟩

/-- An equality of affine plane-valued functions at l is preserved at
its projected probability vector u. Both coordinates use the same f. -/
theorem project_affine {f : ℝ →ₗ[ℚ] ℝ} {l u : Prob (Fin 3)}
    (hu : ∀ i, u.w i = f (l.w i)) {x y : Fin 3 → Plane}
    (hx : ∀ k, Q (x k).1 ∧ Q (x k).2) (hy : ∀ k, Q (y k).1 ∧ Q (y k).2)
    (h : aff x l.w = aff y l.w) : aff x u.w = aff y u.w := by
  apply Prod.ext
  · change mean u (fun k => (x k).1) = mean u (fun k => (y k).1)
    rw [project_mean hu (fun k => (hx k).1), project_mean hu (fun k => (hy k).1)]
    exact congrArg f (congrArg Prod.fst h)
  · change mean u (fun k => (x k).2) = mean u (fun k => (y k).2)
    rw [project_mean hu (fun k => (hx k).2), project_mean hu (fun k => (hy k).2)]
    exact congrArg f (congrArg Prod.snd h)

/-- Rationalize a real fixed point without changing the selected cell
or either layer's LP responses. -/
theorem cell_rational (hg : QAtlas G) {p : L → Prob I} (hp : ∀ l, QProb (p l))
    {o : Prob I → Game.Dist (I × Bool)} (hq : ∀ u, QProb u → QDist (o u))
    {c : C} {l : Prob (Fin 3)} (h : (G.record p o c l).Valid vertex Δ) :
    ∃ u, QProb u ∧ (G.record p o c u).Valid vertex Δ := by
  have he : aff (fun k => G.values p o ((G.piece c).second k)) l.w =
      aff ((G.piece c).corners vertex) l.w := by
    rw [G.evaluation p o c l, G.position p o c l]
    exact Prod.ext h.fixA h.fixB
  obtain ⟨f,u,hu,_,hproj⟩ := project_prob l
  have he' := project_affine hproj
    (fun k => q_values hg hp hq ((G.piece c).second k)) (q_corners hg c) he
  rw [G.evaluation p o c u, G.position p o c u] at he'
  exact ⟨u,hu,h.diameter,h.first,h.second,congrArg Prod.fst he',congrArg Prod.snd he'⟩

/-- A total selection function for the real execution, rational on all
rational inputs. The LP oracle is preserved exactly. -/
theorem choose_program [Fintype C] [Nonempty J] (hg : QAtlas G) {A B : I → J → ℝ}
    (o : Prob I → Game.Dist (I × Bool))
    (ho : ∀ p, Passed A B p ∨ Dual A B p (o p))
    (hq : ∀ p, QProb p → QDist (o p)) :
    ∃ σ : Grid.Program G A B, σ.oracle = o ∧
      ∀ p, (∀ l, QProb (p l)) → QProb (σ.select p).2 := by
  have select (p : L → Prob I) :
      ∃ z : C × Prob (Fin 3), (G.record p o z.1 z.2).Valid vertex Δ ∧
        ((∀ l, QProb (p l)) → QProb z.2) := by
    obtain ⟨⟨c,l⟩,h⟩ := Grid.select_cell G p o
    by_cases hp : ∀ v, QProb (p v)
    · obtain ⟨u,hu,hvalid⟩ := cell_rational hg hp hq h
      exact ⟨(c,u),hvalid,fun _ => hu⟩
    · exact ⟨(c,l),h,fun h' => (hp h').elim⟩
  exact ⟨⟨o,ho,fun p => (select p).choose,fun p => (select p).choose_spec.1⟩,rfl,
    fun p => (select p).choose_spec.2⟩

#print axioms project_affine
#print axioms cell_rational
#print axioms choose_program

end Stitch.Rational
end

