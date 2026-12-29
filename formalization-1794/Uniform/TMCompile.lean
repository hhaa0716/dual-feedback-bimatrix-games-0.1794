import Uniform.TM
import Mathlib.Data.Fintype.Sum

/-!
A syntax-directed compiler into Mathlib's stack Turing machines.
Each source test or stack primitive takes one target transition.
In particular no stack holds a list, number or oracle as one symbol.
All internal labels come from finite sums of singleton types.
-/
namespace Stitch.Uniform.Compiler
open Turing StateTransition

variable {K L : Type}

abbrev Stmt (K L : Type) := TM2.Stmt (fun _ : K => Bool) L (Option Bool)
abbrev Config (K L : Type) := TM2.Cfg (fun _ : K => Bool) L (Option Bool)

def go (l : Option L) : Stmt K L :=
  .load (fun _ => none) (match l with
    | some a => .goto (fun _ => a)
    | none => .halt)

def test (k : K) (f : Option Bool → Bool) (a b : Option L) : Stmt K L :=
  .peek k (fun _ h => h) (.branch f (go a) (go b))

/-- Local layout of a source command between an entry label and
a continuation. An absent continuation denotes termination. -/
inductive Layout (M : L → Stmt K L) : Cmd K → L → Option L → Prop where
  | skip {l r} (h : M l = go r) : Layout M .skip l r
  | push {l r k b} (h : M l = .push k (fun _ => b) (go r)) : Layout M (.push k b) l r
  | pop {l r k} (h : M l = .pop k (fun _ _ => none) (go r)) : Layout M (.pop k) l r
  | seq {p q l m r} (u : Layout M p l (some m)) (v : Layout M q m r) :
      Layout M (.seq p q) l r
  | cond {k f p q l a b r} (h : M l = test k f (some a) (some b))
      (u : Layout M p a r) (v : Layout M q b r) : Layout M (.cond k f p q) l r
  | loop {k p l a r} (h : M l = test k Option.isSome (some a) r)
      (u : Layout M p a (some l)) : Layout M (.loop k p) l r

/-- Reusable code fragment whose internal labels can be injected
into an arbitrary enclosing program. -/
structure Block (K : Type) where
  labels : Type
  [fin : Fintype labels]
  entry : labels
  code : ∀ {A : Type}, (labels → A) → Option A → labels → Stmt K A

attribute [instance] Block.fin


def compile : Cmd K → Block K
  | .skip =>
    { labels := Unit
      entry := ()
      code := fun _ r _ => go r }
  | .push k b =>
    { labels := Unit
      entry := ()
      code := fun _ r _ => .push k (fun _ => b) (go r) }
  | .pop k =>
    { labels := Unit
      entry := ()
      code := fun _ r _ => .pop k (fun _ _ => none) (go r) }
  | .seq p q =>
    let u := compile p
    let v := compile q
    { labels := u.labels ⊕ v.labels
      entry := .inl u.entry
      code := fun e r => Sum.elim
        (u.code (fun x => e (.inl x)) (some (e (.inr v.entry))))
        (v.code (fun x => e (.inr x)) r) }
  | .cond k f p q =>
    let u := compile p
    let v := compile q
    { labels := Unit ⊕ u.labels ⊕ v.labels
      entry := .inl ()
      code := fun e r => Sum.elim
        (fun _ => test k f (some (e (.inr (.inl u.entry)))) (some (e (.inr (.inr v.entry)))))
        (Sum.elim (u.code (fun x => e (.inr (.inl x))) r)
                  (v.code (fun x => e (.inr (.inr x))) r)) }
  | .loop k p =>
    let u := compile p
    { labels := Unit ⊕ u.labels
      entry := .inl ()
      code := fun e r => Sum.elim
        (fun _ => test k Option.isSome (some (e (.inr u.entry))) r)
        (u.code (fun x => e (.inr x)) (some (e (.inl ())))) }


theorem layout (p : Cmd K) (M : L → Stmt K L)
    (e : (compile p).labels → L) (r : Option L)
    (h : ∀ x, M (e x) = (compile p).code e r x) :
    Layout M p (e (compile p).entry) r := by
  induction p generalizing r with
  | skip => exact .skip (h ())
  | push k b => exact .push (h ())
  | pop k => exact .pop (h ())
  | seq p q hp hq =>
    exact .seq
      (hp (fun x => e (Sum.inl x)) (some (e (Sum.inr (compile q).entry))) (fun x => h (Sum.inl x)))
      (hq (fun x => e (Sum.inr x)) r (fun x => h (Sum.inr x)))
  | cond k f p q hp hq =>
    exact .cond (h (Sum.inl ()))
      (hp (fun x => e (Sum.inr (Sum.inl x))) r (fun x => h (Sum.inr (Sum.inl x))))
      (hq (fun x => e (Sum.inr (Sum.inr x))) r (fun x => h (Sum.inr (Sum.inr x))))
  | loop k p hp =>
    exact .loop (h (Sum.inl ()))
      (hp (fun x => e (Sum.inr x)) (some (e (Sum.inl ()))) (fun x => h (Sum.inr x)))

variable [DecidableEq K]

def cfg (l : Option L) (s : Store K) : Config K L := ⟨l,none,s⟩

/-- The operational semantics of each block uses its exact input and output
stores. Permit less actual time than its advertised upper bound. -/
def Within (M : L → Stmt K L) (l : L) (r : Option L) (s t : Store K) (n : ℕ) : Prop :=
  Nonempty (EvalsToInTime (TM2.step M) (cfg (some l) s) (some (cfg r t)) n)

variable {M : L → Stmt K L} {l a : L} {r : Option L} {s t u : Store K} {n m : ℕ}

theorem Within.up (h : Within M l r s t n) (le : n ≤ m) : Within M l r s t m := by
  obtain ⟨w⟩ := h
  exact ⟨⟨w.toEvalsTo,w.steps_le_m.trans le⟩⟩

theorem Within.concat (h : Within M l (some a) s t n) (k : Within M a r t u m) :
    Within M l r s u (n+m) := by
  obtain ⟨w⟩ := h
  obtain ⟨v⟩ := k
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans _ _ _ _ _ _ w v⟩

theorem single (h : TM2.step M (cfg (some l) s) = some (cfg r t)) :
    Within M l r s t 1 :=
  ⟨⟨⟨1,h⟩,le_rfl⟩⟩

/-- Every charged primitive has a one-transition implementation. The auxiliary
state is restored to `none` even on the last branch of a loop. -/
theorem simulate {p : Cmd K} (h : Runs p s t n) (v : Layout M p l r) :
    Within M l r s t n := by
  induction h generalizing l r with
  | skip =>
    cases v with
    | skip he => apply single; cases r <;> simp [cfg,he,go]
  | push =>
    cases v with
    | push he => apply single; cases r <;> simp [cfg,he,go]
  | pop =>
    cases v with
    | pop he => apply single; cases r <;> simp [cfg,he,go]
  | seq _ _ ih₁ ih₂ =>
    cases v with
    | seq u w => exact (ih₁ u).concat (ih₂ w)
  | yes h _ ih =>
    cases v with
    | cond he u _ =>
      apply Within.concat _ (ih u)
      apply single
      simp [cfg,he,test,h,go]
  | no h _ ih =>
    cases v with
    | cond he _ w =>
      apply Within.concat _ (ih w)
      apply single
      simp [cfg,he,test,h,go]
  | done h =>
    cases v with
    | loop he _ => apply single; cases r <;> simp [cfg,he,test,h,go]
  | @more s k p t u n m h _ _ ih₁ ih₂ =>
    cases v with
    | loop he z =>
      have e : (s k).head?.isSome = true := by
        cases hsk : s k with
        | nil => contradiction
        | cons => rfl
      apply Within.concat _ (ih₂ (.loop he z))
      apply Within.concat _ (ih₁ z)
      apply single
      simp [cfg,he,test,e,go]
  | up _ le ih => exact (ih v).up le

variable [Fintype K]

def machine (i o : K) (p : Cmd K) : FinTM2 where
  K := K
  k₀ := i
  k₁ := o
  Γ _ := Bool
  Λ := (compile p).labels
  main := (compile p).entry
  σ := Option Bool
  initialState := none
  m := (compile p).code id none

theorem init_eq (i o : K) (p : Cmd K) (x : List Bool) :
    initList (machine i o p) x = cfg (some (compile p).entry) (isolated i x) := by
  unfold initList cfg
  congr 1

theorem halt_eq (i o : K) (p : Cmd K) (x : List Bool) :
    haltList (machine i o p) x = cfg (L := (compile p).labels) none (isolated o x) := by
  unfold haltList cfg
  congr 1

/-- Source runs with clean workspace give the exact input and halting
configurations required by Mathlib's polynomial time predicate. -/
theorem complete (i o : K) (p : Cmd K) {x y : List Bool} {n : ℕ}
    (h : Runs p (isolated i x) (isolated o y) n) :
    Nonempty (TM2OutputsInTime (machine i o p) x (some y) n) := by
  unfold TM2OutputsInTime
  change Nonempty (EvalsToInTime (machine i o p).step (initList (machine i o p) x)
    (some (haltList (machine i o p) y)) n)
  rw [init_eq,halt_eq]
  exact simulate h (layout p ((compile p).code id none) id none (fun _ => rfl))

end Stitch.Uniform.Compiler
