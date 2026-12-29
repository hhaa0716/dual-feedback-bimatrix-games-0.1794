import Bit.EndToEnd
import Fixed.Compiler
import Fixed.Main
import Fixed.RawUniform
import Fixed.Scan

/-!
The interpreter, parser and encoder here use natural numbers, rational
numbers and bit strings. The specification compares the decoded result
against every real mixed deviation. One circuit serves the entire family
of inputs of the given dimensions up to a common length cap.
-/
namespace Stitch.Fixed
open Bit

structure Circuit (m n : ℕ) where
  left : Fin m → Code
  right : Fin n → Code

namespace Circuit
variable {m n : ℕ}

/-- Input scanning is shared by the coordinate programs. -/
def execute (c : Circuit m n) (s : List Bool) : List Bool :=
  let a := (decode s).atSlot
  ratStream (fun i => (c.left i).eval a) (fun j => (c.right j).eval a)

def size (c : Circuit m n) : ℕ := (∑ i, (c.left i).size) + ∑ j, (c.right j).size

/-- The charged cost includes every output bit, even framing bits. -/
def charge (c : Circuit m n) (s : List Bool) : ℕ :=
  let a := decode s
  a.charge + (∑ i, (c.left i).ticks a.atSlot) + (∑ j, (c.right j).ticks a.atSlot) +
    (c.execute s).length
end Circuit

noncomputable section

def policy : Procedure := proc (Grid.atlas Grid.count_pos) Grid.limit mw

theorem bit_bound (cert : Endgame.StaticHyp Endgame.windows) :
    EndToEnd rawSolver (rawContract mwContract) policy :=
  end_to_end (raw_uniform mwContract policy (polynomial_1794 cert mw mwContract))

variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

/-- The two vectors parsed from the emitted bits are probability
distributions. Payoffs are tested against arbitrary real distributions. -/
def Solves (g : GamePair I J) (s : List Bool) : Prop :=
  let A := fun i j => (g.1 i j : ℝ)
  let B := fun i j => (g.2 i j : ℝ)
  ∃ (p : Game.Dist I) (y : Game.Dist J),
    (∀ i, (getLeft (I := I) (J := J) s i : ℝ) = p.w i) ∧
    (∀ j, (getRight (I := I) (J := J) s j : ℝ) = y.w j) ∧
    (∀ u, Game.pay A u y - Game.pay A p y ≤ (897 : ℝ) / 5000) ∧
    (∀ v, Game.pay B p v - Game.pay B p y ≤ (897 : ℝ) / 5000)

def Normalized (g : GamePair I J) : Prop :=
  (∀ i j, 0 ≤ g.1 i j ∧ g.1 i j ≤ 1) ∧ (∀ i j, 0 ≤ g.2 i j ∧ g.2 i j ≤ 1)

private theorem vec_size {U : Type} [Fintype U]
    {cost : U → ℕ} {codes : U → Code} {B b : ℕ}
    (h : ∀ i, (codes i).size ≤ quota B (cost i))
    (hc : ∑ i, cost i ≤ b) :
    (∑ i, (codes i).size) ≤ Fintype.card U * quota B b := by
  calc
    _ ≤ ∑ _i : U, quota B b := by
      apply Finset.sum_le_sum
      intro i hi
      have le : cost i ≤ b :=
        (Finset.single_le_sum (f := cost) (fun _ _ => Nat.zero_le _) hi).trans hc
      exact (h i).trans (Nat.mul_le_mul_left _ (by omega))
    _ = _ := by simp


private theorem circuit_bound {N l b : ℕ} [Nonempty (Family I J l)]
    (h : BitRun rawSolver (rawContract mwContract) policy N I J l b) :
    ∃ c : Circuit (Fintype.card I) (Fintype.card J),
      c.size ≤ l * quota (16*(N+5000+2*l)+100) b ∧
      ∀ x : Family I J l, c.charge (encode x.1) ≤ b ∧
        (Normalized x.1 → Solves x.1 (c.execute (encode x.1))) := by
  let out := fun x : Family I J l => policy.onBits (I := I) (J := J) (encode x.1)
  obtain ⟨_,s,t,hs,ht,hx⟩ := h
  choose u hu using fun i => compile (hs i)
  choose v hv using fun j => compile (ht j)
  let c : Circuit (Fintype.card I) (Fintype.card J) :=
    ⟨fun k => u ((Fintype.equivFin I).symm k),fun k => v ((Fintype.equivFin J).symm k)⟩
  refine ⟨c, ?_, ?_⟩
  · let x := Classical.arbitrary (Family I J l)
    have hcost := (hx x).1
    let d := quota (16*(N+5000+2*l)+100) b
    have ls : (∑ i, (u i).size) ≤ Fintype.card I * d :=
      vec_size (cost := fun i => s i x) (fun i => (hu i x).2.2) (by omega)
    have rs : (∑ j, (v j).size) ≤ Fintype.card J * d :=
      vec_size (cost := fun j => t j x) (fun j => (hv j x).2.2) (by omega)
    have eq : c.size = (∑ i, (u i).size) + ∑ j, (v j).size := by
      unfold Circuit.size
      exact congrArg₂ Nat.add
        (Fintype.sum_equiv (Fintype.equivFin I).symm _ _ (fun _ => rfl))
        (Fintype.sum_equiv (Fintype.equivFin J).symm _ _ (fun _ => rfl))
    rw [eq]
    apply (Nat.add_le_add ls rs).trans
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (dims (I := I) (J := J) (L := l))
  intro x
  let a := (decode (encode x.1)).atSlot
  have output : c.execute (encode x.1) = stream (out x).1 (out x).2 :=
    ratStream_eq (fun i => (hu _ x).1) (fun j => (hv _ x).1)
  have ls : (∑ i, (c.left i).ticks a) = ∑ i, s i x :=
    Fintype.sum_equiv (Fintype.equivFin I).symm _ _ (fun _ => (hu _ x).2.1)
  have rs : (∑ j, (c.right j).ticks a) = ∑ j, t j x :=
    Fintype.sum_equiv (Fintype.equivFin J).symm _ _ (fun _ => (hv _ x).2.1)
  constructor
  · unfold Circuit.charge
    dsimp only
    rw [ls,rs,output]
    exact (hx x).1
  · rintro ⟨ha,hb⟩
    have hA : Game.Box (matrixA x) := by
      intro i j
      unfold matrixA
      exact_mod_cast ha i j
    have hB : Game.Box (matrixB x) := by
      intro i j
      unfold matrixB
      exact_mod_cast hb i j
    rw [output]
    exact ⟨(out x).1,(out x).2,((hx x).2.2.2 hA hB).2⟩


/-- A common polynomial is fixed before dimensions and length.
The program is chosen before the game. We count its size as well as
its evaluation, including decoding and the framed output. -/
def CircuitBound : Prop :=
  ∃ P : Polynomial ℕ, ∀ {I J : Type} [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J] (l : ℕ),
    ∃ c : Circuit (Fintype.card I) (Fintype.card J),
    ∀ g : GamePair I J, (encode g).length ≤ l →
      c.size + c.charge (encode g) ≤ P.eval l ∧
      (Normalized g → Solves g (c.execute (encode g)))

theorem circuits (cert : Endgame.StaticHyp Endgame.windows) : CircuitBound := by
  obtain ⟨N,p,h⟩ := bit_bound cert
  let X : Polynomial ℕ := Polynomial.X
  refine ⟨X * ((16 * (Polynomial.C (N+5000) + 2*X) + 100) * (2*p+1)) + p, ?_⟩
  intro I J _ _ _ _ l
  by_cases hne : Nonempty (Family I J l)
  · let : Nonempty (Family I J l) := hne
    obtain ⟨c,hs,hc⟩ := circuit_bound (h (I := I) (J := J) l)
    refine ⟨c,fun g hg => ?_⟩
    obtain ⟨ha,hb⟩ := hc ⟨g, (encode_length _).symm.trans_le hg⟩
    refine ⟨?_,hb⟩
    simpa only [quota,X,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_X,Polynomial.eval_ofNat,Polynomial.eval_one] using Nat.add_le_add hs ha
  · refine ⟨⟨fun _ => Code.lit 0,fun _ => Code.lit 0⟩,fun g hg => ?_⟩
    exact (hne ⟨⟨g,(encode_length _).symm.trans_le hg⟩⟩).elim

#print axioms bit_bound
#print axioms circuits
end
end Stitch.Fixed
