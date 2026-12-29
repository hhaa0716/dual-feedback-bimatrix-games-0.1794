import Fixed.Cell
import Stitch.QPolicy
import Uniform.Lift
import Uniform.Oriented

/-!
The affine coefficients at each cell combine the two computed coordinates
and the fixed rational grid. The chosen cell can index a family of scalars
even after extending the input context, for example by a row index.
-/
noncomputable section
namespace Stitch.Uniform
open Charts Interpolation Application

private def axis (i : Fin 2) (v : Plane) := if i = 0 then v.1 else v.2

private def affineTest (u v : Fin 3 → Plane) (i : Fin 2 × Bool) (k : Fin 3) :=
  let δ := axis i.1 (u k) - axis i.1 (v k)
  if i.2 then Game.r + δ else Game.r - δ

variable {L V W C : Type} [Fintype L] [Fintype V] [Fintype W] [Fintype C]
    [Nonempty C] {vertex : L → Prediction.Label} {Δ : ℝ}

theorem selectRep {G : Atlas L V W C vertex Δ}
    {X : Type} {E : Ctx X} {m n : X → ℕ} [∀ x, NeZero (m x)] [∀ x, NeZero (n x)]
    {A B : ∀ x, Fin (m x) → Fin (n x) → ℝ} {p : ∀ x, L → Prob (Fin (m x))}
    (hg : Rational.QAtlas G)
    (hv : ∀ w,
      Rep E (fun x => (G.values (p x) (Bit.oracle (solver (m x) (n x)) (A x) (B x)) w).1) ∧
      Rep E (fun x => (G.values (p x) (Bit.oracle (solver (m x) (n x)) (A x) (B x)) w).2)) :
    let c := fun x => (Fixed.program G (solver (m x) (n x)) (A x) (B x)).select (p x)
    (∀ k, Rep E (fun x => (c x).2.w k)) ∧
    (∀ {Y : Type} {D : Ctx Y} {g : Y → X}, Sub E D g → ∀ a : Y → C → ℝ,
      (∀ i, Rep D (fun y => a y i)) → Rep D (fun y => a y (c (g y)).1)) := by
  let val := fun (c : C) (x : X) (k : Fin 3) =>
    G.values (p x) (Bit.oracle (solver (m x) (n x)) (A x) (B x)) ((G.piece c).second k)
  let F := fun c x => affineTest (val c x) ((G.piece c).corners vertex)
  have cost (c : C) : ∀ i k, Rep E (fun x => F c x i k) := by
    rintro ⟨i,b⟩ k
    have hδ : Rep E (fun x =>
        axis i (val c x k) - axis i ((G.piece c).corners vertex k)) := by
      unfold axis
      by_cases e : i = 0
      · simp only [if_pos e]
        exact (hv ((G.piece c).second k)).1.sub (Rep.lit (Rational.q_corners hg c k).1)
      · simp only [if_neg e]
        exact (hv ((G.piece c).second k)).2.sub (Rep.lit (Rational.q_corners hg c k).2)
    cases b
    · exact (Rep.lit Rational.q_r).sub hδ
    · exact (Rep.lit Rational.q_r).add hδ
  let f := fun x c => (Fixed.tri (F c x)).flag
  have hf (c : C) : Rep E (fun x => f x c) := (triRep (F := F c) (cost c)).1
  constructor
  · intro k
    let a := fun x c => (Fixed.tri (F c x)).col.w k
    exact pickRep (f := f) (a := a) hf (fun c => (triRep (F := F c) (cost c)).2 k)
  · intro Y D g s a ha
    exact pickRep (f := fun y => f (g y)) (a := a) (fun c => (hf c).along s) ha

#print axioms selectRep
end Stitch.Uniform
end
