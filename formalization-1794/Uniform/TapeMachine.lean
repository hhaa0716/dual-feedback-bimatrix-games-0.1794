import Uniform.TMCompile
import Mathlib.Computability.TuringMachine.Tape
import Mathlib.Data.Fintype.Prod

/-!
# Direct compilation to a deterministic multitape Turing machine

Each tape is Mathlib's two-way infinite tape. The symbol `none` is the
blank. A transition can inspect only the current control state and the
symbols under the heads. It changes state, and can write a symbol and
move by at most one position on one tape. All other heads stay put.

We compile the same finite control graph as in `TMCompile`. A push uses
two transitions (move left and write). A pop erases the current cell
and moves right. A test only changes control state.
-/
namespace Stitch.Uniform.MultiTape
open Turing StateTransition Function
open Compiler (Stmt Layout go test compile)

abbrev Symbol := Option Bool
abbrev Tapes (K : Type) := K → Tape Symbol
abbrev Action (K : Type) := Option (K × Symbol × Option Dir)
abbrev Table (K Q : Type) := Q → (K → Symbol) → Option Q × Action K

variable {K L Q : Type} [DecidableEq K]

def act (t : Tapes K) : Action K → Tapes K
  | none => t
  | some (k, b, none) => update t k ((t k).write b)
  | some (k, b, some d) => update t k (((t k).write b).move d)

abbrev Configuration (K Q : Type) := Option Q × Tapes K

/-- The only halting state is `none`. -/
def step (δ : Table K Q) : Configuration K Q → Option (Configuration K Q)
  | (none, _) => none
  | (some q, t) =>
    let x := δ q (fun k => (t k).head)
    some (x.1, act t x.2)

/-- The head is on the first bit of the word. All cells to its left
and past the end of the word are blank. -/
def bits (w : List Bool) : Tape Symbol := Tape.mk₁ (w.map some)

def tapes (s : Store K) : Tapes K := fun k => bits (s k)

/-- Both the number of tapes and the number of states are fixed.
Input and output are the literal bit strings on their designated tapes.
All other tapes must be blank at the beginning and at the end. -/
def Computes {α : Type} (e f : α → List Bool) : Prop :=
  ∃ (K Q : Type) (_ : Fintype K) (_ : Fintype Q) (d : DecidableEq K)
    (i o : K) (q : Q) (δ : Table K Q) (P : Polynomial ℕ), ∀ a,
      Nonempty (EvalsToInTime (@step K Q d δ)
        (some q, tapes (@isolated K d i (e a)))
        (some (none, tapes (@isolated K d o (f a)))) (P.eval (e a).length))

abbrev Polytime (f : List Bool → List Bool) : Prop := Computes id f

theorem bits_head (w : List Bool) : (bits w).head = w.head? := by
  cases w <;> rfl

theorem bits_push (w : List Bool) (b : Bool) :
    ((bits w).move .left).write (some b) = bits (b :: w) := by
  unfold bits Tape.mk₁ Tape.mk₂
  rw [Tape.move_left_mk', Tape.write_mk', ListBlank.tail_cons]
  rfl

theorem bits_pop (w : List Bool) :
    ((bits w).write none).move .right = bits w.tail := by
  unfold bits Tape.mk₁ Tape.mk₂
  rw [Tape.write_mk', Tape.move_right_mk', ListBlank.head_cons, ListBlank.tail_cons]
  have h : (ListBlank.mk ([] : List Symbol)).cons none = ListBlank.mk [] :=
    ListBlank.cons_head_tail (ListBlank.mk ([] : List Symbol))
  rw [h]
  cases w <;> rfl

theorem tapes_update (s : Store K) (k : K) (w : List Bool) :
    tapes (update s k w) = update (tapes s) k (bits w) := by
  funext j
  by_cases e : j = k <;> simp [tapes, e]

/-- Main control labels, plus a finite second phase for a pending push. -/
abbrev Control (K L : Type) := L ⊕ (Option L × K × Bool)

def dest (K : Type) (r : Option L) : Option (Control K L) := r.map Sum.inl

private def target : Stmt K L → Option L
  | .load _ (.goto f) => some (f none)
  | _ => none

omit [DecidableEq K] in
private theorem target_go (r : Option L) : target (K := K) (go r) = r := by
  cases r <;> rfl

/-- Only the statement shapes produced by `compile` are used. Unused
shapes are assigned a default transition to make the table total. -/
private def dispatch (h : K → Symbol) : Stmt K L → Option (Control K L) × Action K
  | .push k f u =>
    (some (.inr (target u, k, f none)), some (k, h k, some .left))
  | .pop k _ u => (dest K (target u), some (k, none, some .right))
  | .peek k f (.branch g u v) =>
    (dest K (if g (f none (h k)) then target u else target v), none)
  | u => (dest K (target u), none)

def table (M : L → Stmt K L) : Table K (Control K L)
  | .inl l, h => dispatch h (M l)
  | .inr (r,k,b), _ => (dest K r, some (k,some b,none))

def config (l : Option L) (s : Store K) : Configuration K (Control K L) :=
  (dest K l, tapes s)

def Within (M : L → Stmt K L) (l : L) (r : Option L) (s t : Store K) (n : ℕ) : Prop :=
  Nonempty (EvalsToInTime (step (table M)) (config (some l) s) (some (config r t)) (2*n))

variable {M : L → Stmt K L} {l a : L} {r : Option L} {s t u : Store K} {n m : ℕ}

theorem Within.up (h : Within M l r s t n) (le : n ≤ m) : Within M l r s t m := by
  obtain ⟨w⟩ := h
  exact ⟨⟨w.toEvalsTo,w.steps_le_m.trans (Nat.mul_le_mul_left _ le)⟩⟩

theorem Within.concat (h : Within M l (some a) s t n) (k : Within M a r t u m) :
    Within M l r s u (n+m) := by
  obtain ⟨w⟩ := h
  obtain ⟨v⟩ := k
  unfold Within
  rw [Nat.mul_add, Nat.add_comm]
  exact ⟨EvalsToInTime.trans _ _ _ _ _ _ w v⟩

theorem single (h : step (table M) (config (some l) s) = some (config r t)) :
    Within M l r s t 1 :=
  ⟨⟨⟨1,h⟩,by change 1 ≤ 2; decide⟩⟩

theorem double (b : Configuration K (Control K L))
    (h : step (table M) (config (some l) s) = some b)
    (k : step (table M) b = some (config r t)) :
    Within M l r s t 1 := by
  refine ⟨⟨⟨2, ?_⟩, le_rfl⟩⟩
  change (step (table M) (config (some l) s)).bind (step (table M)) = _
  rw [h]
  exact k

theorem simulate {p : Cmd K} (h : Runs p s t n) (v : Layout M p l r) :
    Within M l r s t n := by
  induction h generalizing l r with
  | skip =>
    cases v with
    | skip he =>
      apply single
      cases r <;> simp [config,dest,step,table,he,go,dispatch,target,act]
  | @push s k b =>
    cases v with
    | push he =>
      apply double (some (.inr (r,k,b)), update (tapes s) k ((tapes s k).move .left))
      · simp [config,dest,step,table,he,dispatch,target_go,act]
      · simp [config,step,table,act,tapes_update,tapes,bits_push]
  | @pop s k =>
    cases v with
    | pop he =>
      apply single
      simp [config,dest,step,table,he,dispatch,target_go,act,tapes_update,tapes,bits_pop]
  | seq _ _ ih₁ ih₂ =>
    cases v with
    | seq u w => exact (ih₁ u).concat (ih₂ w)
  | yes h _ ih =>
    cases v with
    | cond he u _ =>
      apply Within.concat _ (ih u)
      apply single
      simp [config,dest,step,table,he,test,dispatch,target_go,act,tapes,bits_head,h]
  | no h _ ih =>
    cases v with
    | cond he _ w =>
      apply Within.concat _ (ih w)
      apply single
      simp [config,dest,step,table,he,test,dispatch,target_go,act,tapes,bits_head,h]
  | done h =>
    cases v with
    | loop he _ =>
      apply single
      simp [config,dest,step,table,he,test,dispatch,target_go,act,tapes,bits_head,h]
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
      simp [config,dest,step,table,he,test,dispatch,target_go,act,tapes,bits_head,e]
  | up _ le ih => exact (ih v).up le

/-- Realize a fixed stack program by a fixed finite multitape transition
table. Total time at most twice the source budget, with no preprocessing
or final decoding external to the machine. -/
theorem realize {α : Type} [Fintype K] (i o : K) (p : Cmd K) (P : Polynomial ℕ)
    (e f : α → List Bool)
    (h : ∀ a, Runs p (isolated i (e a)) (isolated o (f a)) (P.eval (e a).length)) :
    Computes e f := by
  refine ⟨K, Control K (compile p).labels, inferInstance, inferInstance, inferInstance,
    i, o, .inl (compile p).entry, table ((compile p).code id none), 2*P, ?_⟩
  intro a
  rw [Polynomial.eval_mul, Polynomial.eval_ofNat]
  exact simulate (h a) (Compiler.layout p ((compile p).code id none) id none (fun _ => rfl))

#print axioms realize
end Stitch.Uniform.MultiTape
