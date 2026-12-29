import Packed.FastPoints
import Mathlib.Tactic.Ring

namespace Stitch.Packed
open IntCert
namespace BlossomEval
private theorem rep2 (p : Option Param) : combine p p = times 2 p := by
  cases p with
  | none => rfl
  | some p =>
    simp only [combine, plus, times, scale, Param.mk.injEq, Option.some.injEq]
    simp [two_mul]

private theorem rep6 (p : Option Param) :
    combine p (combine p (combine p (combine p (combine p p)))) = times 6 p := by
  cases p with
  | none => rfl
  | some p =>
    simp only [combine, plus, times, scale, Param.mk.injEq, Option.some.injEq]
    refine ⟨?_,?_,?_,?_,?_⟩ <;> ring

private theorem rep1 (p q r : Option Param) :
    combine p (combine p (combine q (combine r (combine q r)))) =
      times 2 (combine p (combine q r)) := by
  cases p <;> cases q <;> cases r <;> try rfl
  simp only [combine, plus, times, scale, Param.mk.injEq, Option.some.injEq]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> ring

private theorem rep3 (p q r : Option Param) :
    combine p (combine q (combine p (combine q (combine r r)))) =
      times 2 (combine p (combine q r)) := by
  cases p <;> cases q <;> cases r <;> try rfl
  simp only [combine, plus, times, scale, Param.mk.injEq, Option.some.injEq]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> ring

private def ep (i t : Nat) (x y : Int) := if t < i then y else x

private theorem pair_eq (j : Nat) (b d : Int) (f : Int → Int → Option Param) :
    combine (f (ep j 0 b d) (ep j 1 b d)) (f (ep j 1 b d) (ep j 0 b d)) = pair j b d f := by
  match j with
  | 0 => exact rep2 (f b b)
  | 1 => rfl
  | _ + 2 => exact rep2 (f d d)

private theorem triple_eq (i : Nat) (x y : Int) (f : Int → Int → Int → Option Param) :
    let g (a b c : Nat) := f (ep i a x y) (ep i b x y) (ep i c x y)
    combine (g 0 1 2) (combine (g 0 2 1) (combine (g 1 0 2) (combine (g 1 2 0)
      (combine (g 2 0 1) (g 2 1 0))))) = triple i x y f := by
  match i with
  | 0 => exact rep6 (f x x x)
  | 1 => exact rep1 (f y x x) (f x y x) (f x x y)
  | 2 => exact rep3 (f y y x) (f y x y) (f x y y)
  | _ + 3 => exact rep6 (f y y y)

private abbrev Indices := Nat × Nat × Nat
private def iTerm (u : Cover.Box) (k : Control) (t : Indices) (o : Nat) : Param :=
  point k.clip (ep k.i t.1 u.a0 u.a1) (ep k.i t.2.1 u.a0 u.a1) (ep k.i t.2.2 u.a0 u.a1)
    (ep k.j o u.b0 u.b1) (ep k.j (1-o) u.b0 u.b1)

private def step (f : Indices → Nat → Param) (t : Indices) (r : Param) :
    Option (ForInStep Param) :=
  match t with
  | (x,y,z) => do
    let mut p := r
    for o in [0,1] do
      let q := f (x,y,z) o
      guard (good q)
      p := plus p q
    return .yield p

private theorem open_blossom (u : Cover.Box) (k : Control) :
    blossom u k = forIn perms zero (step (iTerm u k)) := by
  unfold blossom
  simp only [bind_pure]
  rfl

private theorem assoc (x y z : Param) : plus (plus x y) z = plus x (plus y z) := by
  simp [plus, add_assoc]

private theorem left_zero (x : Param) : plus zero x = x := by
  simp [plus,zero]

private theorem right_zero (x : Param) : plus x zero = x := by
  simp [plus,zero]

private def check (x : Param) : Option Param := if good x then some x else none

private def each (f : Indices → Nat → Param) (t : Indices) :=
  combine (check (f t 0)) (check (f t 1))

private theorem step_eq (f : Indices → Nat → Param) (t : Indices) (r : Param) :
    step f t r = (each f t).map (fun z => ForInStep.yield (plus r z)) := by
  rcases t with ⟨x,y,z⟩
  cases h0 : good (f (x,y,z) 0) <;> cases h1 : good (f (x,y,z) 1) <;>
    simp [step, each, check, combine, guard, h0,h1,assoc]

private def fold (f : Indices → Nat → Param) : List Indices → Option Param
  | [] => some zero
  | t :: ts => combine (each f t) (fold f ts)

private theorem forIn_eq (f : Indices → Nat → Param) (ts : List Indices) (r : Param) :
    forIn ts r (step f) = combine (some r) (fold f ts) := by
  induction ts generalizing r with
  | nil => simp [fold, combine,right_zero]
  | cons t ts ih =>
    rw [List.forIn_cons, step_eq, fold]
    cases e : each f t with
    | none => rfl
    | some p =>
      change forIn ts (plus r p) (step f) =
        combine (some r) (combine (some p) (fold f ts))
      rw [ih]
      cases fold f ts <;> simp [combine, assoc]

private theorem each_eq (u : Cover.Box) (k : Control) (t : Indices) :
    each (iTerm u k) t =
      pair k.j u.b0 u.b1 (term k.clip (ep k.i t.1 u.a0 u.a1) (ep k.i t.2.1 u.a0 u.a1)
        (ep k.i t.2.2 u.a0 u.a1)) := by
  rw [← pair_eq]
  rfl

private theorem combine_left_zero (x : Option Param) : combine (some zero) x = x := by
  cases x <;> simp [combine, left_zero]

private theorem combine_right_zero (x : Option Param) : combine x (some zero) = x := by
  cases x <;> simp [combine, right_zero]

private theorem folded (u : Cover.Box) (k : Control) : blossom u k = zeroTerm u k := by
  rw [open_blossom, forIn_eq, combine_left_zero]
  simp only [perms,fold,combine_right_zero,each_eq]
  exact triple_eq k.i u.a0 u.a1 (fun x y z => pair k.j u.b0 u.b1 (term k.clip x y z))

end BlossomEval

theorem quickBlossom_eq (u : Cover.Box) (k : Control) :
    quickBlossom u k = blossom u k :=
  (BlossomEval.folded u k).symm

theorem quickBlossom_sound {u k p} (h : quickBlossom u k = some p) : blossom u k = some p :=
  (quickBlossom_eq u k).symm.trans h

#print axioms quickBlossom_eq
end Stitch.Packed
