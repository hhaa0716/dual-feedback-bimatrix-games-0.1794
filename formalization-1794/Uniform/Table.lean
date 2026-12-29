import Uniform.Frame
import Uniform.Fan
import Uniform.TemplateSize
import Fixed.Bundle

/-! A fixed two-parameter word generates the entry for each pair of dimensions.
Two loops over the length cap assemble these entries in the order expected by
the bundle parser. -/
namespace Stitch.Uniform
open Fixed

def grid (w : Word 2) (i j : ℕ) : List Bool :=
  w.eval (Fin.cons j (fun _ : Fin 1 => i))

private theorem entry {X : Type} {E : Ctx X} {i j : X → ℕ}
    (w : Word 2) (hi : Num E i) (hj : Num E j) :
    Bits E (fun x => grid w (i x) (j x)) := by
  let D : Ctx X := ⟨2, fun x => Fin.cons (j x) (fun _ : Fin 1 => i x), E.input⟩
  have hs : Sub D E id := by
    refine ⟨fun _ => rfl, ?_⟩
    intro k
    change Fin 2 at k
    cases k using Fin.cases with
    | zero => exact hj
    | succ k => exact hi.congr (fun x => by simp [D])
  have hw : Bits D (fun x => grid w (i x) (j x)) := ⟨w,fun _ => rfl⟩
  exact hw.along hs

theorem table (w : Word 2) :
    ∃ t : Word 1, ∀ l, t.eval (fun _ => l) = Bundle.bundle l (grid w) := by
  let E : Ctx ℕ := ⟨1,fun l _ => l,fun _ _ => 0⟩
  let m := fun l : ℕ => l + 1
  let F := extend E m
  let n := fun y : Ext m => m y.1
  have hl : Num E (fun l => l) := ⟨.var (0 : Fin 1),fun _ => rfl⟩
  have hm : Num E m := hl.add (Num.const 1)
  have hn : Num F n := hm.along (weaken E m)
  let cell := fun (y : Ext m) (j : Fin (n y)) =>
    Code.unary (grid w y.2 j).length ++ grid w y.2 j
  have hc := entry w ((here E m).along (weaken F n)) (here F n)
  have hr := Bits.pack (f := cell) hn hc.frame
  have ht := Bits.pack (f := fun l i => Code.pack (cell ⟨l,i⟩)) hm hr
  exact (Bits.unary hl).append ht

theorem grid_bound (w : Word 2) :
    ∃ P : Polynomial ℕ, ∀ (l m n : ℕ), m ≤ l → n ≤ l → (grid w m n).length ≤ P.eval l := by
  obtain ⟨P,hP⟩ := word_bound w
  refine ⟨P,fun l m n hm hn => hP l (Fin.cons n (fun _ : Fin 1 => m)) ?_⟩
  intro i
  cases i using Fin.cases with
  | zero => exact hn
  | succ i => simpa using hm

#print axioms table
#print axioms grid_bound
end Stitch.Uniform
