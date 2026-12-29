import Uniform.Gates
import Bit.Query

/-!
The fixed-row query is printed from templates for its two input matrices
and the prediction. Only the Bool labels and the fixed mixing index are
enumerated here. Row and column sums use the variable-size loops.
-/
namespace Stitch.Uniform
open Interpolation Application

variable {X : Type} {E : Ctx X} {m n : X → ℕ}

theorem mix {U : Type} [Fintype U] {w : X → Prob U}
    {p : ∀ x, U → Prob (Fin (m x))}
    (hw : ∀ i, Rep E (fun x => (w x).w i))
    (hp : ∀ i, Arr E m (fun x => (p x i).w)) :
    Arr E m (fun x => (Interpolation.mix (w x) (p x)).w) := by
  intro Y D g s i hi
  exact Rep.sum Finset.univ (f := fun y v => (w (g y)).w v * (p (g y) v).w (i y))
    (fun v => ((hw v).along s).mul (hp v s i hi))

private theorem weight (b : Bool) : Rep E (fun _ => Game.weight b) :=
  Rep.lit (Rational.q_weight b)

theorem normalize (hm : Num E m) {π : ∀ x, Game.Dist (Fin (m x) × Bool)}
    (h : ∀ b, Arr E m (fun x i => (π x).w (i,b))) :
    Arr E m (fun x => (Game.normalize (π x)).w) ∧
      Rep E (fun x => Game.slope (π x)) := by
  have raw : Arr E m (fun x i => Game.raw (π x) i) := by
    intro Y D g s i hi
    exact Rep.sum Finset.univ (f := fun y b => (π (g y)).w (i y,b) * Game.weight b)
      (fun b => (h b s i hi).mul (weight b))
  have mass : Rep E (fun x => Game.mass (π x)) :=
    (Rep.total hm raw).congr (fun x => Game.raw_total (π x))
  exact ⟨fun {Y D g} s i hi => (raw s i hi).div (mass.along s),
    (one.sub mass).div mass⟩

variable [∀ x, NeZero (m x)] [∀ x, NeZero (n x)]
  {A B : ∀ x, Fin (m x) → Fin (n x) → ℝ}

theorem query (hm : Num E m) (hn : Num E n) (ha : Mat E m n A) (hb : Mat E m n B)
    {p : ∀ x, Prob (Fin (m x))} (hp : Arr E m (fun x => (p x).w)) :
    (∀ b, Arr E m (fun x i =>
      (Bit.oracle (solver (m x) (n x)) (A x) (B x) (p x)).w (i,b))) ∧
      Arr E n (fun x => (Bit.query (solver (m x) (n x)) (A x) (B x) (p x)).col.w) := by
  have av {F : ∀ x, Fin (m x) → Fin (n x) → ℝ} (h : Mat E m n F) :
      Arr E n (fun x j => Game.avg (asDist (p x)) (fun i => F x i j)) := by
    intro Y D g s j hj
    apply Rep.total (hm.along s) (a := fun y i => (p (g y)).w i * F (g y) i (j y))
    intro Z K r t i hi
    exact (hp (s.trans t) i hi).mul
      (h (s.trans t) i (fun z => j (r z)) hi (Num.along hj t))
  have best : Rep E (fun x => Game.best (Game.flipM (B x)) (asDist (p x))) :=
    Rep.best hn (av hb) (fun x =>
      ⟨⟨Game.br (Game.flipM (B x)) (asDist (p x)), rfl⟩,
       Game.le_best (Game.flipM (B x)) (asDist (p x))⟩)
  refine probeGate hm hn (F := fun x => Game.D (A x) (B x) (asDist (p x))) ?_
  intro b Y D g s i j hi hj
  exact ((weight b).mul ((ha s i j hi hj).sub (av ha s j hj))).add
    ((one.sub (weight b)).mul ((best.along s).sub (av hb s j hj)))

#print axioms mix
#print axioms normalize
#print axioms query

end Stitch.Uniform
