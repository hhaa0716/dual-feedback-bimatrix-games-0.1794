import Uniform.Template

/-! The index context records the parameters available when printing a
program. Neither scalar indices nor printed bits may inspect the input
registers of the eventual game evaluator. -/
namespace Stitch.Uniform

structure Ctx (X : Type) where
  k : ℕ
  val : X → State k
  input : X → ℕ → ℚ

variable {X Y Z : Type} {E : Ctx X} {D : Ctx Y} {K : Ctx Z}

def Num (E : Ctx X) (f : X → ℕ) : Prop :=
  ∃ a : Expr E.k, ∀ x, a.eval (E.val x) = f x

def Bits (E : Ctx X) (f : X → List Bool) : Prop :=
  ∃ a : Word E.k, ∀ x, a.eval (E.val x) = f x

structure Sub (E : Ctx X) (D : Ctx Y) (g : Y → X) : Prop where
  input : ∀ y, D.input y = E.input (g y)
  num : ∀ i, Num D (fun y => E.val (g y) i)

theorem Sub.refl (E : Ctx X) : Sub E E (fun x => x) :=
  ⟨fun _ => rfl, fun i => ⟨.var i, fun _ => rfl⟩⟩

theorem Num.const (n : ℕ) : Num E (fun _ => n) := ⟨.const n, fun _ => rfl⟩

theorem Num.congr {f g : X → ℕ} (h : Num E f) (he : ∀ x, f x = g x) : Num E g :=
  funext he ▸ h

theorem Num.add {f g : X → ℕ} (h : Num E f) (h' : Num E g) :
    Num E (fun x => f x + g x) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := h'
  exact ⟨.add a b,fun x => congrArg₂ Nat.add (ha x) (hb x)⟩

theorem Num.sub {f g : X → ℕ} (h : Num E f) (h' : Num E g) :
    Num E (fun x => f x - g x) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := h'
  exact ⟨.sub a b,fun x => congrArg₂ Nat.sub (ha x) (hb x)⟩

theorem Num.mul {f g : X → ℕ} (h : Num E f) (h' : Num E g) :
    Num E (fun x => f x * g x) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := h'
  exact ⟨.mul a b,fun x => congrArg₂ Nat.mul (ha x) (hb x)⟩

theorem Bits.const (b : List Bool) : Bits E (fun _ => b) := ⟨.const b, fun _ => rfl⟩

theorem Bits.congr {f g : X → List Bool} (h : Bits E f) (he : ∀ x, f x = g x) : Bits E g :=
  funext he ▸ h

theorem Bits.append {f g : X → List Bool} (h : Bits E f) (h' : Bits E g) :
    Bits E (fun x => f x ++ g x) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := h'
  exact ⟨.append a b,fun x => congrArg₂ (· ++ ·) (ha x) (hb x)⟩

abbrev Ext (m : X → ℕ) := Σ x, Fin (m x)

def extend (E : Ctx X) (m : X → ℕ) : Ctx (Ext m) where
  k := E.k + 1
  val y := Fin.cons y.2.val (E.val y.1)
  input y := E.input y.1

theorem weaken (E : Ctx X) (m : X → ℕ) : Sub E (extend E m) Sigma.fst :=
  ⟨fun _ => rfl,fun i => ⟨.var i.succ, fun y => by simp [extend,Expr.eval]⟩⟩

theorem here (E : Ctx X) (m : X → ℕ) : Num (extend E m) (fun y => y.2.val) :=
  ⟨.var (0 : Fin (E.k+1)),fun _ => rfl⟩

private theorem concat_congr {m n : ℕ} {f : Fin m → List Bool} {g : Fin n → List Bool}
    (h : m = n) (hf : ∀ i j, i.val = j.val → f i = g j) : concat f = concat g := by
  subst n
  exact congrArg concat (funext fun i => hf i i rfl)

theorem Bits.loop {m : X → ℕ} {f : ∀ x, Fin (m x) → List Bool}
    (hm : Num E m) (h : Bits (extend E m) (fun y => f y.1 y.2)) :
    Bits E (fun x => concat (f x)) := by
  obtain ⟨a,ha⟩ := hm
  obtain ⟨b,hb⟩ := h
  refine ⟨.loop a b,fun x => ?_⟩
  change (concat fun i : Fin (a.eval (E.val x)) => b.eval (Fin.cons i.val (E.val x))) = concat (f x)
  apply concat_congr (ha x)
  intro i j hij
  rw [hij]
  exact hb ⟨x,j⟩

private theorem concat_repeat (b : Bool) (n : ℕ) :
    (concat fun _ : Fin n => [b]) = List.replicate n b := by
  induction n with
  | zero => simp [concat]
  | succ n ih =>
    unfold concat at *
    rw [List.ofFn_succ,List.flatten_cons,List.replicate_succ]
    exact congrArg (b :: ·) ih

theorem Bits.replicate {n : X → ℕ} (hn : Num E n) (b : Bool) :
    Bits E (fun x => List.replicate (n x) b) :=
  (Bits.loop (f := fun _ _ => [b]) hn (Bits.const [b])).congr (fun x => concat_repeat b (n x))

theorem Bits.repeat {n : X → ℕ} (hn : Num E n) (b : Bool) :
    Bits E (fun x => List.replicate (n x) b) := Bits.replicate hn b

private theorem Num.eval {k : ℕ} (a : Expr k) (s : X → State k)
    (h : ∀ i, Num E (fun x => s x i)) :
    Num E (fun x => a.eval (s x)) := by
  induction a with
  | const n => exact Num.const n
  | var i => exact h i
  | add _ _ ia ib => exact ia.add ib
  | sub _ _ ia ib => exact ia.sub ib
  | mul _ _ ia ib => exact ia.mul ib

theorem Num.along {f : X → ℕ} {g : Y → X} (hf : Num E f) (h : Sub E D g) :
    Num D (fun y => f (g y)) := by
  obtain ⟨a,ha⟩ := hf
  exact (Num.eval a (fun y => E.val (g y)) h.num).congr (fun y => ha (g y))

theorem Sub.trans {g : Y → X} {f : Z → Y} (h : Sub E D g) (h' : Sub D K f) :
    Sub E K (fun z => g (f z)) :=
  ⟨fun z => (h'.input z).trans (h.input _), fun i => (h.num i).along h'⟩

private theorem Bits.eval {k : ℕ} (a : Word k) (s : X → State k)
    (h : ∀ i, Num E (fun x => s x i)) :
    Bits E (fun x => a.eval (s x)) := by
  induction a generalizing X with
  | const b => exact Bits.const b
  | append _ _ ia ib => exact (ia s h).append (ib s h)
  | @loop k n body ih =>
    let m := fun x => n.eval (s x)
    have hm : Num E m := Num.eval n s h
    let s' : Ext m → State (k+1) := fun y => Fin.cons y.2.val (s y.1)
    have h' : ∀ i, Num (extend E m) (fun y => s' y i) := by
      intro i
      cases i using Fin.cases with
      | zero => exact here E m
      | succ i =>
        exact ((h i).along (weaken E m)).congr (fun y => by simp [s'])
    exact Bits.loop (f := fun x i => body.eval (Fin.cons i.val (s x))) hm (ih s' h')

theorem Bits.along {f : X → List Bool} {g : Y → X} (hf : Bits E f) (h : Sub E D g) :
    Bits D (fun y => f (g y)) := by
  obtain ⟨a,ha⟩ := hf
  exact (Bits.eval a (fun y => E.val (g y)) h.num).congr (fun y => ha (g y))

end Stitch.Uniform
