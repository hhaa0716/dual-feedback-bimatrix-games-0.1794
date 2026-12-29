import Uniform.Fan
import Uniform.Oriented
import Uniform.Append

/-! Uniform generation of the two types of matrix instruction. A probe is printed
as two consecutive blocks. Its Boolean label is a fixed choice between the two
blocks and its position within each block is a generated index. -/
namespace Stitch.Uniform
open Fixed

variable {X Y : Type} {E : Ctx X} {D : Ctx Y} {g : Y → X} {m n : X → ℕ}

private def Block (E : Ctx X) (m n : X → ℕ)
    (f : ∀ x, Fin (m x) → Fin (n x) → Code) : Prop :=
  Bits E (fun x => Code.pack (fun i => Code.pack (fun j => (f x i j).encode))) ∧
    ∃ d, ∀ x i j, Shallow d (f x i j)

private theorem block_of_mat {F : ∀ x, Fin (m x) → Fin (n x) → ℝ}
    (hm : Num E m) (hn : Num E n) (h : Mat E m n F) :
    ∃ f, Block E m n f ∧ ∀ x i j, ((f x i j).eval (E.input x) : ℝ) = F x i j := by
  let n' : Ext m → ℕ := fun y => n y.1
  have s := weaken E m
  have t := weaken (extend E m) n'
  obtain ⟨u,d,hu,hd,hv⟩ := h (s.trans t) (fun z => z.1.2) (fun z => z.2)
    ((here E m).along t) (here _ n')
  let f (x : X) (i : Fin (m x)) (j : Fin (n x)) := u ⟨⟨x,i⟩,j⟩
  refine ⟨f,⟨?_,d,fun x i j => hd ⟨⟨x,i⟩,j⟩⟩,fun x i j => hv ⟨⟨x,i⟩,j⟩⟩
  refine Bits.pack (f := fun x i => Code.pack (fun j => (f x i j).encode)) hm ?_
  exact Bits.pack (f := fun y j => (f y.1 y.2 j).encode) (hn.along s) hu

private theorem Block.join {a b : ∀ x, Fin (m x) → Fin (n x) → Code}
    (ha : Block E m n a) (hb : Block E m n b) :
    Block E (fun x => m x + m x) n (fun x => Fin.append (a x) (b x)) := by
  obtain ⟨pa,da,ha⟩ := ha
  obtain ⟨pb,db,hb⟩ := hb
  refine ⟨(pa.append pb).congr (fun x => ?_), max da db, ?_⟩
  · exact (pack_map_append (a x) (b x)
      (fun row => Code.pack (fun j => (row j).encode))).symm
  · intro x i j
    obtain ⟨⟨k,c⟩,rfl⟩ := rank.surjective i
    cases c
    · change Shallow _ (Fin.append (a x) (b x) (Fin.castAdd (m x) k) j)
      rw [Fin.append_left]
      exact (ha x k j).up (le_max_left _ _)
    · change Shallow _ (Fin.append (a x) (b x) (Fin.natAdd (m x) k) j)
      rw [Fin.append_right]
      exact (hb x k j).up (le_max_right _ _)

variable [∀ x, NeZero (m x)] [∀ x, NeZero (n x)]

private theorem Block.project {f : ∀ x, Fin (m x) → Fin (n x) → Code}
    (h : Block E m n f) (hm : Num E m) (hn : Num E n) (s : Sub E D g)
    (p : ∀ y, Option (Fin (m (g y)) ⊕ Fin (n (g y))))
    (hp : Bits D (fun y => Code.projection (p y))) :
    Rep D (fun y => (Code.gate (p y)
      (fun i j => (f (g y) i j).eval (E.input (g y))) : ℝ)) := by
  obtain ⟨hf,d,hd⟩ := h
  refine ⟨fun y => Code.lp _ _ (p y) (f (g y)),d+1,?_,?_,?_⟩
  · have header := ((Bits.unary (hm.along s)).append (Bits.unary (hn.along s))).append hp
    exact (Bits.const [true,false,false,true]).append (header.append (hf.along s))
  · intro y
    rw [Shallow]
    exact hd _
  · intro y
    rw [Code.eval,s.input]

private theorem Block.row {f : ∀ x, Fin (m x) → Fin (n x) → Code}
    (h : Block E m n f) (hm : Num E m) (hn : Num E n) (s : Sub E D g)
    (i : ∀ y, Fin (m (g y))) (hi : Ix D i) :
    Rep D (fun y => (Code.gate (some (.inl (i y)))
      (fun k j => (f (g y) k j).eval (E.input (g y))) : ℝ)) := by
  apply h.project hm hn s (fun y => some (.inl (i y)))
  exact (Bits.const [true,false]).append (Bits.padded ((hm.add hn).along s) hi)

private theorem Block.col {f : ∀ x, Fin (m x) → Fin (n x) → Code}
    (h : Block E m n f) (hm : Num E m) (hn : Num E n) (s : Sub E D g)
    (j : ∀ y, Fin (n (g y))) (hj : Ix D j) :
    Rep D (fun y => (Code.gate (some (.inr (j y)))
      (fun i k => (f (g y) i k).eval (E.input (g y))) : ℝ)) := by
  apply h.project hm hn s (fun y => some (.inr (j y)))
  exact (Bits.const [true,true]).append (Bits.padded ((hm.add hn).along s) hj)

theorem security {F : ∀ x, Fin (m x) → Fin (n x) → ℝ}
    (hm : Num E m) (hn : Num E n) (h : Mat E m n F) :
    Arr E m (fun x => ((solver (m x) (n x)).solve (F x)).row.w) ∧
    Arr E n (fun x => ((solver (m x) (n x)).solve (F x)).col.w) := by
  obtain ⟨f,hf,he⟩ := block_of_mat hm hn h
  constructor
  · intro Y D g s i hi
    exact (hf.row hm hn s i hi).congr fun y => gate_row (he (g y)) (i y)
  · intro Y D g s j hj
    exact (hf.col hm hn s j hj).congr fun y => gate_col (he (g y)) (j y)

theorem probeGate {F : ∀ x, Fin (m x) × Bool → Fin (n x) → ℝ}
    (hm : Num E m) (hn : Num E n)
    (h : ∀ b, Mat E m n (fun x i j => F x (i,b) j)) :
    (∀ b, Arr E m (fun x i => ((solver (m x) (n x)).solve (F x)).row.w (i,b))) ∧
    Arr E n (fun x => ((solver (m x) (n x)).solve (F x)).col.w) := by
  obtain ⟨a,ha,ea⟩ := block_of_mat (F := fun x i j => F x (i,false) j) hm hn (h false)
  obtain ⟨b,hb,eb⟩ := block_of_mat (F := fun x i j => F x (i,true) j) hm hn (h true)
  have hf := ha.join hb
  have he (x : X) (k : Fin (m x) × Bool) (j : Fin (n x)) :
      ((Fin.append (a x) (b x) (rank k) j).eval (E.input x) : ℝ) = F x k j := by
    rcases k with ⟨i,c⟩
    cases c
    · change ((Fin.append (a x) (b x) (Fin.castAdd (m x) i) j).eval _ : ℝ) = _
      rw [Fin.append_left]
      exact ea x i j
    · change ((Fin.append (a x) (b x) (Fin.natAdd (m x) i) j).eval _ : ℝ) = _
      rw [Fin.append_right]
      exact eb x i j
  constructor
  · intro c Y D g s i hi
    have hi' : Ix D (fun y => rank (i y,c)) := by
      cases c
      · exact hi
      · exact (hm.along s).add hi
    exact (hf.row (hm.add hm) hn s _ hi').congr fun y => gate2_row (he (g y)) (i y,c)
  · intro Y D g s j hj
    exact (hf.col (hm.add hm) hn s j hj).congr fun y => gate2_col (he (g y)) (j y)

#print axioms security
#print axioms probeGate
end Stitch.Uniform
