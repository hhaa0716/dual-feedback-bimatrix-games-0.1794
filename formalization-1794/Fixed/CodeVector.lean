import Fixed.Code
import Mathlib.Algebra.BigOperators.Fin

/-! A row-major prefix parser for the variable-arity parts of a formula. -/
namespace Stitch.Fixed.Code

def pack : {n : ℕ} → (Fin n → List Bool) → List Bool
  | 0, _ => []
  | _ + 1, f => f 0 ++ pack (fun j => f j.succ)

theorem length_pack {n : ℕ} (f : Fin n → List Bool) :
    (pack f).length = ∑ i, (f i).length := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack, List.length_append, Fin.sum_univ_succ, ih]

variable {α : Type}

def parseVec (read : List Bool → α × List Bool) : (n : ℕ) → List Bool → (Fin n → α) × List Bool
  | 0, s => (Fin.elim0, s)
  | n+1, s =>
    let a := read s
    let b := parseVec read n a.2
    (Fin.cons a.1 b.1, b.2)

theorem parse_pack {n : ℕ} (read : List Bool → α × List Bool)
    (bits : Fin n → List Bool) (x : Fin n → α)
    (h : ∀ i t, read (bits i ++ t) = (x i,t)) (t : List Bool) :
    parseVec read n (pack bits ++ t) = (x,t) := by
  induction n with
  | zero =>
    simp only [parseVec, pack, List.nil_append, Prod.mk.injEq, and_true]
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    rw [pack, List.append_assoc, parseVec, h]
    have hh := ih (fun i => bits i.succ) (fun i => x i.succ) (fun i => h i.succ)
    simp only [hh, Prod.mk.injEq, and_true]
    funext i
    cases i using Fin.cases <;> simp

end Stitch.Fixed.Code
