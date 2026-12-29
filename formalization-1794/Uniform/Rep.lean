import Uniform.Context
import Uniform.Depth
import Fixed.CodeWire
import Bit.Base
import Bit.Width

namespace Stitch.Uniform
open Fixed

variable {X Y Z : Type} {E : Ctx X} {D : Ctx Y} {K : Ctx Z}
  {g : Y → X} {r : Z → Y} {m n : X → ℕ} {f u : X → ℝ}

def Rep (E : Ctx X) (f : X → ℝ) : Prop :=
  ∃ (c : X → Code) (d : ℕ), Bits E (fun x => (c x).encode) ∧
    (∀ x, Shallow d (c x)) ∧ ∀ x, ((c x).eval (E.input x) : ℝ) = f x

abbrev Ix (E : Ctx X) {m : X → ℕ} (i : ∀ x, Fin (m x)) :=
  Num E (fun x => (i x).val)

def Arr (E : Ctx X) (m : X → ℕ) (a : ∀ x, Fin (m x) → ℝ) : Prop :=
  ∀ {Y : Type} {D : Ctx Y} {g : Y → X}, Sub E D g →
    ∀ (i : ∀ y, Fin (m (g y))), Ix D i → Rep D (fun y => a (g y) (i y))

def Mat (E : Ctx X) (m n : X → ℕ) (a : ∀ x, Fin (m x) → Fin (n x) → ℝ) : Prop :=
  ∀ {Y : Type} {D : Ctx Y} {g : Y → X}, Sub E D g →
    ∀ (i : ∀ y, Fin (m (g y))) (j : ∀ y, Fin (n (g y))), Ix D i → Ix D j →
      Rep D (fun y => a (g y) (i y) (j y))

theorem Rep.along (h : Rep E f) (s : Sub E D g) : Rep D (fun y => f (g y)) := by
  obtain ⟨c,d,hc,hd,hf⟩ := h
  exact ⟨fun y => c (g y),d,hc.along s,fun y => hd _,fun y => by rw [s.input]; exact hf _⟩

theorem Arr.along {a : ∀ x, Fin (m x) → ℝ} (h : Arr E m a) (s : Sub E D g) :
    Arr D (fun y => m (g y)) (fun y => a (g y)) := by
  intro Z K r t
  exact h (s.trans t)

theorem Mat.along {a : ∀ x, Fin (m x) → Fin (n x) → ℝ} (h : Mat E m n a) (s : Sub E D g) :
    Mat D (fun y => m (g y)) (fun y => n (g y)) (fun y => a (g y)) := by
  intro Z K r t
  exact h (s.trans t)

theorem Rep.congr (h : Rep E f) (he : ∀ x, f x = u x) : Rep E u := funext he ▸ h

theorem Rep.lit {q : ℝ} (h : Rational.Q q) : Rep E (fun _ => q) := by
  obtain ⟨q,rfl⟩ := h
  exact ⟨fun _ => .lit q,0,Bits.const _,fun _ => trivial,fun _ => rfl⟩

theorem zero : Rep E (fun _ => 0) := Rep.lit Rational.q_zero
theorem one : Rep E (fun _ => 1) := Rep.lit Rational.q_one



theorem Rep.add (a : Rep E f) (b : Rep E u) : Rep E (fun x => f x + u x) := by
  obtain ⟨c,d,hc,hd,hf⟩ := a
  obtain ⟨v,w,hv,hw,hu⟩ := b
  refine ⟨fun x => .add (c x) (v x),max d w + 1,?_,?_,?_⟩
  · exact (Bits.const [false,false,true,false]).append (hc.append hv)
  · intro x
    rw [Shallow]
    exact ⟨(hd x).up (le_max_left _ _),(hw x).up (le_max_right _ _)⟩
  · intro x
    simp only [Code.eval, Rat.cast_add, hf, hu]

theorem Rep.sub (a : Rep E f) (b : Rep E u) : Rep E (fun x => f x - u x) := by
  obtain ⟨c,d,hc,hd,hf⟩ := a
  obtain ⟨v,w,hv,hw,hu⟩ := b
  refine ⟨fun x => .sub (c x) (v x),max d w + 1,?_,?_,?_⟩
  · exact (Bits.const [false,false,true,true]).append (hc.append hv)
  · intro x
    rw [Shallow]
    exact ⟨(hd x).up (le_max_left _ _),(hw x).up (le_max_right _ _)⟩
  · intro x
    simp only [Code.eval, Rat.cast_sub, hf, hu]

theorem Rep.mul (a : Rep E f) (b : Rep E u) : Rep E (fun x => f x * u x) := by
  obtain ⟨c,d,hc,hd,hf⟩ := a
  obtain ⟨v,w,hv,hw,hu⟩ := b
  refine ⟨fun x => .mul (c x) (v x),max d w + 1,?_,?_,?_⟩
  · exact (Bits.const [false,true,false,false]).append (hc.append hv)
  · intro x
    rw [Shallow]
    exact ⟨(hd x).up (le_max_left _ _),(hw x).up (le_max_right _ _)⟩
  · intro x
    simp only [Code.eval, Rat.cast_mul, hf, hu]

theorem Rep.div (a : Rep E f) (b : Rep E u) : Rep E (fun x => f x / u x) := by
  obtain ⟨c,d,hc,hd,hf⟩ := a
  obtain ⟨v,w,hv,hw,hu⟩ := b
  refine ⟨fun x => .div (c x) (v x),max d w + 1,?_,?_,?_⟩
  · exact (Bits.const [false,true,false,true]).append (hc.append hv)
  · intro x
    rw [Shallow]
    exact ⟨(hd x).up (le_max_left _ _),(hw x).up (le_max_right _ _)⟩
  · intro x
    simp only [Code.eval, Rat.cast_div, hf, hu]


theorem Rep.ite {a b : X → ℝ} (hf : Rep E f) (hu : Rep E u) (ha : Rep E a) (hb : Rep E b) :
    Rep E (fun x => if f x ≤ u x then a x else b x) := by
  obtain ⟨c,d,hc,hd,hf⟩ := hf
  obtain ⟨v,w,hv,hw,hu⟩ := hu
  obtain ⟨i,j,hi,hj,ha⟩ := ha
  obtain ⟨l,r,hl,hr,hb⟩ := hb
  refine ⟨fun x => .branch (c x) (v x) (i x) (l x), d+w+j+r+1,?_,?_,?_⟩
  · exact (Bits.const [false,true,true,false]).append (((hc.append hv).append hi).append hl)
  · intro x
    rw [Shallow]
    exact ⟨(hd x).up (by omega),(hw x).up (by omega),(hj x).up (by omega),(hr x).up (by omega)⟩
  · intro x
    simp only [Code.eval, apply_ite (Rat.cast : ℚ → ℝ), ← hf x, ← hu x, ha, hb,
      Rat.cast_le]

theorem Rep.sum {U : Type} (s : Finset U) {f : X → U → ℝ}
    (h : ∀ i, Rep E (fun x => f x i)) : Rep E (fun x => ∑ i ∈ s, f x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

end Stitch.Uniform
