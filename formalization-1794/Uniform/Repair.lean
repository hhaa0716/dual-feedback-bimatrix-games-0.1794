import Uniform.Fan
import Bit.Repair

/-!
Uniform generation of the two regret tests and the repair operation.
All maxima are computed by a single fan over the actions. Averaging the
maximizers avoids making the circuit depend on a choice of best reply.
-/
namespace Stitch.Uniform

variable {X : Type} {E : Ctx X} {m n : X → ℕ}
  {A B : ∀ x, Fin (m x) → Fin (n x) → ℝ}
  {p : ∀ x, Game.Dist (Fin (m x))} {q : ∀ x, Game.Dist (Fin (n x))}

private theorem actionPayoffs (hn : Num E n) (ha : Mat E m n A)
    (hq : Arr E n (fun x => (q x).w)) :
    Arr E m (fun x i => Game.avg (q x) (A x i)) := by
  intro Y D g s i hi
  refine Rep.total (a := fun y j => (q (g y)).w j * A (g y) (i y) j) (hn.along s) ?_
  intro Z K k t j hj
  exact (hq (s.trans t) j hj).mul (ha (s.trans t) (fun z => i (k z)) j (hi.along t) hj)

variable [∀ x, NeZero (m x)] [∀ x, NeZero (n x)]

omit [∀ x, NeZero (n x)] in
private theorem bestPayoff (hm : Num E m) (hn : Num E n) (ha : Mat E m n A)
    (hq : Arr E n (fun x => (q x).w)) :
    Rep E (fun x => Game.best (A x) (q x)) :=
  Rep.best hm (actionPayoffs (q := q) hn ha hq)
    (fun x => ⟨⟨Game.br (A x) (q x), rfl⟩, Game.le_best (A x) (q x)⟩)

omit [∀ x, NeZero (n x)] in
theorem reg (hm : Num E m) (hn : Num E n) (ha : Mat E m n A)
    (hp : Arr E m (fun x => (p x).w)) (hq : Arr E n (fun x => (q x).w)) :
    Rep E (fun x => Game.reg (A x) (p x) (q x)) := by
  have he : Arr E m (fun x i => Game.avg (q x) (A x i)) :=
    actionPayoffs (q := q) hn ha hq
  have hpay : Rep E (fun x => Game.pay (A x) (p x) (q x)) := by
    refine Rep.total (a := fun x i => (p x).w i * Game.avg (q x) (A x i)) hm ?_
    intro Y D g s i hi
    exact (hp s i hi).mul (he s i hi)
  exact (bestPayoff (q := q) hm hn ha hq).sub hpay

private noncomputable def repairWeights {I J : Type} [Fintype I] [Fintype J] [Nonempty I]
    (A : I → J → ℝ) (p : Game.Dist I) (q : Game.Dist J) (i : I) : ℝ :=
  let w := fun j => if Game.best A q ≤ Game.avg q (A j) then (1 : ℝ) else 0
  let t := if Game.reg A p q ≤ Game.r then 1 else Game.r / Game.reg A p q
  t * p.w i + (1 - t) * (w i / ∑ j, w j)

omit [∀ x, NeZero (n x)] in
/-- A single player's repaired strategy only uses their own payoff matrix. -/
private theorem repairFirst (hm : Num E m) (hn : Num E n) (ha : Mat E m n A)
    (hp : Arr E m (fun x => (p x).w)) (hq : Arr E n (fun x => (q x).w)) :
    Arr E m (fun x => repairWeights (A x) (p x) (q x)) := by
  have he : Arr E m (fun x i => Game.avg (q x) (A x i)) :=
    actionPayoffs (q := q) hn ha hq
  have hb := bestPayoff (q := q) hm hn ha hq
  let w : ∀ x, Fin (m x) → ℝ := fun x i =>
    if Game.best (A x) (q x) ≤ Game.avg (q x) (A x i) then 1 else 0
  have hw : Arr E m w := by
    intro Y D g s i hi
    exact (hb.along s).ite (he s i hi) one zero
  have ht := Rep.total (a := w) hm hw
  have hr := reg (p := p) (q := q) hm hn ha hp hq
  have hc : Rep E (fun _ => Game.r) := Rep.lit Rational.q_r
  have hk := hr.ite hc one (hc.div hr)
  intro Y D g s i hi
  have hu := (hw s i hi).div (ht.along s)
  have h := hk.along s
  exact (h.mul (hp s i hi)).add ((one.sub h).mul hu)

private theorem repairLeft {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (A B : I → J → ℝ) (p : Game.Dist I) (q : Game.Dist J) :
    (Bit.repair A B p q).1.w = repairWeights A p q := by
  funext i
  rfl

private theorem repairRight {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (A B : I → J → ℝ) (p : Game.Dist I) (q : Game.Dist J) :
    (Bit.repair A B p q).2.w = repairWeights (Game.flipM B) q p := by
  funext j
  rfl

theorem repair (hm : Num E m) (hn : Num E n) (ha : Mat E m n A) (hb : Mat E m n B)
    (hp : Arr E m (fun x => (p x).w)) (hq : Arr E n (fun x => (q x).w)) :
    Arr E m (fun x => (Bit.repair (A x) (B x) (p x) (q x)).1.w) ∧
    Arr E n (fun x => (Bit.repair (A x) (B x) (p x) (q x)).2.w) := by
  have hf : Mat E n m (fun x => Game.flipM (B x)) := by
    intro Y D g s j i hj hi
    exact hb s i j hi hj
  constructor
  · intro Y D g s i hi
    have h := repairFirst (p := p) (q := q) hm hn ha hp hq s i hi
    exact h.congr (fun y => congrFun (repairLeft (A (g y)) (B (g y)) (p (g y)) (q (g y))).symm (i y))
  · intro Y D g s j hj
    have h := repairFirst (A := fun x => Game.flipM (B x)) (p := q) (q := p) hn hm hf hq hp s j hj
    exact h.congr (fun y => congrFun (repairRight (A (g y)) (B (g y)) (p (g y)) (q (g y))).symm (j y))

end Stitch.Uniform
