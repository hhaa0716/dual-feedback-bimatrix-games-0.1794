import Uniform.Query
import Uniform.Cell

/-!
Uniform generation for one complete grid round. All vertices and cells are
in a single fixed atlas. The game-dependent selection is applied separately
to each requested output coordinate after substitution into its context.
-/
namespace Stitch.Uniform
open Interpolation Application Charts

variable {X : Type} {E : Ctx X}

private theorem fixedMix {U V : Type} [Fintype U] [Fintype V]
    {w : X → Prob U} {p : X → U → Prob V}
    (hw : ∀ i, Rep E (fun x => (w x).w i))
    (hp : ∀ i j, Rep E (fun x => (p x i).w j)) :
    ∀ j, Rep E (fun x => (Interpolation.mix (w x) (p x)).w j) :=
  fun j => Rep.sum Finset.univ (f := fun x i => (w x).w i * (p x i).w j)
    (fun i => (hw i).mul (hp i j))

variable {L V W C : Type} [Fintype L] [Fintype V] [Fintype W] [Fintype C]
  {vertex : L → Prediction.Label} {Δ : ℝ}

variable [Nonempty C] {m n : X → ℕ} [∀ x, NeZero (m x)] [∀ x, NeZero (n x)]
  {A B : ∀ x, Fin (m x) → Fin (n x) → ℝ}

theorem round (G : Atlas L V W C vertex Δ) (hg : Rational.QAtlas G)
    (hm : Num E m) (hn : Num E n) (ha : Mat E m n A) (hb : Mat E m n B)
    {p : ∀ x, L → Prob (Fin (m x))} (hp : ∀ l, Arr E m (fun x => (p x l).w)) :
    let r := fun x => (Fixed.program G (solver (m x) (n x)) (A x) (B x)).next (p x)
    ((∀ l, Rep E (fun x => (r x).globalWeights.w l)) ∧
      Arr E m (fun x => (r x).u.w) ∧ Arr E m (fun x => (r x).v.w)) ∧
    (∀ v, Arr E m (fun x => (Interpolation.mix (G.toBase v) (p x)).w)) ∧
    ∀ w, Arr E m (fun x => (Interpolation.mix (G.toFirst w)
      (G.row₁ (p x) (Bit.oracle (solver (m x) (n x)) (A x) (B x)))).w) := by
  let o := fun x => Bit.oracle (solver (m x) (n x)) (A x) (B x)
  have t₁ (v : V) : Arr E m (fun x => (Interpolation.mix (G.toBase v) (p x)).w) :=
    mix (w := fun _ => G.toBase v) (p := p) (fun l => Rep.lit (hg.base v l)) hp
  have r₁ (v : V) : ∀ b, Arr E m (fun x i => (G.reply₁ (p x) (o x) v).w (i,b)) :=
    (query hm hn ha hb (p := fun x => Interpolation.mix (G.toBase v) (p x)) (t₁ v)).1
  have n₁ (v : V) := normalize hm (π := fun x => G.reply₁ (p x) (o x) v) (r₁ v)
  have t₂ (w : W) : Arr E m (fun x =>
      (Interpolation.mix (G.toFirst w) (G.row₁ (p x) (o x))).w) :=
    mix (w := fun _ => G.toFirst w) (p := fun x => G.row₁ (p x) (o x))
      (fun v => Rep.lit (hg.first w v)) (fun v => (n₁ v).1)
  have r₂ (w : W) : ∀ b, Arr E m (fun x i => (G.reply₂ (p x) (o x) w).w (i,b)) :=
    (query hm hn ha hb (p := fun x =>
      Interpolation.mix (G.toFirst w) (G.row₁ (p x) (o x))) (t₂ w)).1
  have n₂ (w : W) := normalize hm (π := fun x => G.reply₂ (p x) (o x) w) (r₂ w)
  have hv (w : W) : Rep E (fun x => (G.values (p x) (o x) w).1) ∧
      Rep E (fun x => (G.values (p x) (o x) w).2) :=
    ⟨Rep.sum Finset.univ (f := fun x v =>
      (G.toFirst w).w v * Game.slope (G.reply₁ (p x) (o x) v))
      (fun v => (Rep.lit (hg.first w v)).mul (n₁ v).2), (n₂ w).2⟩
  obtain ⟨hl,hs⟩ := selectRep (G := G) (A := A) (B := B) (p := p) hg hv
  let r := fun x => (Fixed.program G (solver (m x) (n x)) (A x) (B x)).next (p x)
  have hl₂ : ∀ i, Rep E (fun x => (r x).l₂.w i) := hl
  have hl₁ : ∀ i, Rep E (fun x => (r x).l₁.w i) :=
    fixedMix (w := fun x => (r x).l₂) (p := fun x => (r x).cw) hl₂
      (fun i k => hs (Sub.refl E) (fun _ c => ((G.piece c).cw i).w k)
        (fun c => Rep.lit (hg.cw c i k)))
  have hl₀ : ∀ i, Rep E (fun x => (r x).l₀.w i) :=
    fixedMix (w := fun x => (r x).l₁) (p := fun x => (r x).cv) hl₁
      (fun i k => hs (Sub.refl E) (fun _ c => ((G.piece c).cv i).w k)
        (fun c => Rep.lit (hg.cv c i k)))
  have hw : ∀ l, Rep E (fun x => (r x).globalWeights.w l) :=
    fixedMix (w := fun x => (r x).l₀)
      (p := fun x k => prob (Game.point ((r x).label k))) hl₀
      (fun k l => hs (Sub.refl E) (fun _ c => (Game.point ((G.piece c).label k)).w l)
        (fun c => pointRep _ _))
  have hu : Arr E m (fun x => (r x).u.w) := by
    refine mix (w := fun x => (r x).l₁) (p := fun x => (r x).u₁) hl₁ ?_
    intro k Y D g s i hi
    exact hs s (fun y c => (G.row₁ (p (g y)) (o (g y)) ((G.piece c).first k)).w (i y))
      (fun c => (n₁ ((G.piece c).first k)).1 s i hi)
  have hv' : Arr E m (fun x => (r x).v.w) := by
    refine mix (w := fun x => (r x).l₂) (p := fun x => (r x).u₂) hl₂ ?_
    intro k Y D g s i hi
    exact hs s (fun y c =>
      (Game.normalize (G.reply₂ (p (g y)) (o (g y)) ((G.piece c).second k))).w (i y))
      (fun c => (n₂ ((G.piece c).second k)).1 s i hi)
  exact ⟨⟨hw,hu,hv'⟩,t₁,t₂⟩

#print axioms round
end Stitch.Uniform
