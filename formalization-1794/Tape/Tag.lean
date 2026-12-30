import Tape.Spec

/-! The four-bit opcode is a computable discriminator. For each branch the
proof can specialize to families consisting entirely of that constructor. -/
namespace Stitch.Tape
open Fixed Stitch.Uniform

inductive Tag where
  | atom | lit | add | sub | mul | div | branch | total | best | lp
  deriving DecidableEq

def tag : Code → Tag
  | .atom _ => .atom
  | .lit _ => .lit
  | .add _ _ => .add
  | .sub _ _ => .sub
  | .mul _ _ => .mul
  | .div _ _ => .div
  | .branch _ _ _ _ => .branch
  | .total _ _ => .total
  | @Code.best _ _ _ _ => .best
  | @Code.lp _ _ _ _ _ _ => .lp

def Tag.bits : Tag → W
  | .atom => [false,false,false,false]
  | .lit => [false,false,false,true]
  | .add => [false,false,true,false]
  | .sub => [false,false,true,true]
  | .mul => [false,true,false,false]
  | .div => [false,true,false,true]
  | .branch => [false,true,true,false]
  | .total => [false,true,true,true]
  | .best => [true,false,false,false]
  | .lp => [true,false,false,true]

private theorem bits_injective : Function.Injective Tag.bits := by
  intro a b
  cases a <;> cases b <;> decide

private theorem tag_prefix (c : Code) (s : W) :
    (c.encode ++ s).take 4 = (tag c).bits := by
  cases c <;> rfl

private theorem match_word {X : Type} {E f : X → W} (h : P E f) (w : W) :
    D E (fun z => f z = w) := by
  induction w generalizing f with
  | nil => exact h.empty
  | cons b w ih =>
    have hb : D E (fun z => (f z).head?.getD false = b) := by
      cases b
      · exact h.head.eq_true.not.congr (by simp)
      · exact h.head.eq_true
    apply D.congr ((h.empty.not.and hb).and (ih h.tail))
    intro z
    cases f z <;> simp

def Tagged (d : ℕ) (k : Tag) : Prop :=
  ∀ {X : Type} {E : X → W} {x : X → Instance} {c : X → Code} {t : X → W},
    P E (fun z => canonical (x z).g) →
    P E (fun z => (c z).encode ++ t z) →
    (∀ z, Shallow d (c z)) → (∀ z, tag (c z) = k) →
    Q E (fun z => (c z).eval (slots (x z))) ∧ P E t

private theorem partition_tags {d : ℕ} (h : ∀ k, Tagged d k) (ks : List Tag)
    {X : Type} {E : X → W} {x : X → Instance} {c : X → Code} {t : X → W}
    (ha : P E (fun z => canonical (x z).g))
    (hp : P E (fun z => (c z).encode ++ t z)) (hd : ∀ z, Shallow d (c z))
    (hs : ∀ z, tag (c z) ∈ ks) :
    Q E (fun z => (c z).eval (slots (x z))) ∧ P E t := by
  induction ks generalizing X with
  | nil =>
    have he (z : X) : False := by simpa using hs z
    exact ⟨(Q.const 0).congr (fun z => (he z).elim),(P.const []).congr (fun z => (he z).elim)⟩
  | cons k l ih =>
    have test : D E (fun z => tag (c z) = k) :=
      (match_word (hp.take (U.const 4)) k.bits).congr fun z => by
        rw [tag_prefix,bits_injective.eq_iff]
    let A := {z // tag (c z) = k}
    let B' := {z // ¬tag (c z) = k}
    have yes := h k (x := fun z : A => x z.1) (c := fun z => c z.1) (t := fun z => t z.1)
      (ha.along Subtype.val) (hp.along Subtype.val) (fun z => hd z.1) (fun z => z.2)
    have no := ih (x := fun z : B' => x z.1) (c := fun z => c z.1) (t := fun z => t z.1)
      (ha.along Subtype.val) (hp.along Subtype.val) (fun z => hd z.1)
      (fun z => (List.mem_cons.mp (hs z.1)).resolve_left z.2)
    exact ⟨Q.cases test yes.1 no.1,P.cases test yes.2 no.2⟩

theorem read_by_tags {d : ℕ} (h : ∀ k, Tagged d k) : Reads d := by
  intro X E x c t ha hp hd
  apply partition_tags h [.atom,.lit,.add,.sub,.mul,.div,.branch,.total,.best,.lp] ha hp hd
  intro z
  cases tag (c z) <;> decide

end Stitch.Tape
