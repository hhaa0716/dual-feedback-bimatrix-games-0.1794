import Uniform.Candidates
import Uniform.Repair
import Uniform.Selector
import Uniform.Lift

/-! Both distributions and all their coordinates use the same selected index. -/
namespace Stitch.Uniform

variable {X : Type} {E : Ctx X} {m n : X → ℕ}
  {A B : ∀ x, Fin (m x) → Fin (n x) → ℝ}

def Paired (E : Ctx X) (m n : X → ℕ)
    (p : ∀ x, Game.Dist (Fin (m x)) × Game.Dist (Fin (n x))) : Prop :=
  Arr E m (fun x => (p x).1.w) ∧ Arr E n (fun x => (p x).2.w)

theorem Paired.swap {p : ∀ x, Game.Dist (Fin (m x)) × Game.Dist (Fin (n x))}
    (hp : Paired E m n p) : Paired E n m (fun x => (p x).swap) :=
  ⟨hp.2, hp.1⟩

variable [∀ x, NeZero (m x)] [∀ x, NeZero (n x)]

private theorem testRep {p : ∀ x, Game.Dist (Fin (m x)) × Game.Dist (Fin (n x))}
    (hm : Num E m) (hn : Num E n) (ha : Mat E m n A) (hb : Mat E m n B)
    (hp : Paired E m n p) :
    Rep E (fun x => testPair (A x) (B x) (p x)) := by
  have hf : Mat E n m (fun x => Game.flipM (B x)) := by
    intro Y D g s j i hj hi
    exact hb s i j hi hj
  have hr := reg (p := fun x => (p x).1) (q := fun x => (p x).2) hm hn ha hp.1 hp.2
  have hc := reg (A := fun x => Game.flipM (B x))
    (p := fun x => (p x).2) (q := fun x => (p x).1) hn hm hf hp.2 hp.1
  have ht : Rep E (fun _ => Game.r) := Rep.lit Rational.q_r
  exact hr.ite ht (hc.sub ht) one

theorem firstPair {k : X → ℕ} [∀ x, NeZero (k x)]
    {p : ∀ x, Fin (k x) → Game.Dist (Fin (m x)) × Game.Dist (Fin (n x))}
    (hm : Num E m) (hn : Num E n) (ha : Mat E m n A) (hb : Mat E m n B) (hk : Num E k)
    (hp : ∀ {Y : Type} {D : Ctx Y} {g : Y → X}, Sub E D g →
      ∀ (i : ∀ y, Fin (k (g y))), Ix D i →
        Paired D (fun y => m (g y)) (fun y => n (g y)) (fun y => p (g y) (i y))) :
    Paired E m n (fun x => p x (first (fun i => testPair (A x) (B x) (p x i)))) := by
  have ht : Arr E k (fun x i => testPair (A x) (B x) (p x i)) := by
    intro Y D g s i hi
    exact testRep (hm.along s) (hn.along s) (ha.along s) (hb.along s) (hp s i hi)
  constructor
  · intro Y D g s i hi
    refine firstRep (a := fun y j => (p (g y) j).1.w (i y)) (hk.along s) (ht.along s) ?_
    intro Z K r t j hj
    exact (hp (s.trans t) j hj).1 (Sub.refl K) (fun z => i (r z)) (Num.along hi t)
  · intro Y D g s i hi
    refine firstRep (a := fun y j => (p (g y) j).2.w (i y)) (hk.along s) (ht.along s) ?_
    intro Z K r t j hj
    exact (hp (s.trans t) j hj).2 (Sub.refl K) (fun z => i (r z)) (Num.along hi t)

theorem pickPair {U : Type} [Fintype U] [Nonempty U]
    {p : ∀ x, U → Game.Dist (Fin (m x)) × Game.Dist (Fin (n x))}
    (hm : Num E m) (hn : Num E n) (ha : Mat E m n A) (hb : Mat E m n B)
    (hp : ∀ i, Paired E m n (fun x => p x i)) :
    Paired E m n (fun x => p x (Bit.pick (fun i => testPair (A x) (B x) (p x i)))) := by
  have ht (i : U) := testRep hm hn ha hb (hp i)
  constructor
  · intro Y D g s i hi
    exact pickRep (f := fun y j => testPair (A (g y)) (B (g y)) (p (g y) j))
      (a := fun y j => (p (g y) j).1.w (i y))
      (fun j => (ht j).along s) (fun j => (hp j).1 s i hi)
  · intro Y D g s i hi
    exact pickRep (f := fun y j => testPair (A (g y)) (B (g y)) (p (g y) j))
      (a := fun y j => (p (g y) j).2.w (i y))
      (fun j => (ht j).along s) (fun j => (hp j).2 s i hi)

end Stitch.Uniform
