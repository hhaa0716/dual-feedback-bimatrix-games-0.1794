import Uniform.Generate
import Uniform.Dispatch
import Uniform.LoopInput
import Uniform.MultiTape

/-! A single template precedes the length, the shape, and the payoffs in
the quantifier order. Besides its Turing running time, we retain the
earlier explicit bit tariffs for interpreting what it prints. -/
namespace Stitch.Uniform
open Fixed

def Generated (gen : ℕ → List Bool) : Prop :=
  BinaryPolytime gen ∧ RawPolytime gen ∧
  MultiTape.Computes (fun l => List.replicate l true) gen ∧
  MultiTape.Polytime (fun s => gen s.length)

def Works (gen : ℕ → List Bool) (P : Polynomial ℕ) (l : ℕ) : Prop :=
  (gen l).length ≤ P.eval l ∧
    ∀ (m n : ℕ) [NeZero m] [NeZero n] (g : Bit.GamePair (Fin m) (Fin n)),
      (canonical g).length ≤ l →
        Bundle.charge (gen l) (canonical g) ≤ P.eval l ∧
        (Normalized g → Solved g (Bundle.execute (gen l) (canonical g)))

def LengthUniform : Prop :=
  ∃ gen : ℕ → List Bool, Generated gen ∧ ∃ P : Polynomial ℕ, ∀ l, Works gen P l

theorem generated (t : Word 1) : Generated (fun l => t.eval (fun _ => l)) :=
  ⟨word_poly t,word_raw t,word_multitape_unary t,word_multitape t⟩

theorem bounded {w : Word 2} {d : ℕ} (ok : Implements w d) (t : Word 1)
    (ht : ∀ l, t.eval (fun _ => l) = Bundle.bundle l (grid w)) :
    ∃ P : Polynomial ℕ, ∀ l, Works (fun j => t.eval (fun _ => j)) P l := by
  obtain ⟨P,hP⟩ := word_length t
  obtain ⟨S,hS⟩ := grid_bound w
  obtain ⟨Q,hQ⟩ := run_bound d S
  refine ⟨P+Q,fun l => ?_⟩
  unfold Works
  dsimp only
  rw [Polynomial.eval_add]
  refine ⟨(hP l).trans (Nat.le_add_right _ _),?_⟩
  intro m n hm hn g hl
  obtain ⟨c,hc,ha,hb,sol⟩ := ok m n
  have hd := (canonical_dims g).trans hl
  have hs := hS l m n (by omega) (by omega)
  rw [hc,Circuit.serialize_length] at hs
  have hcost := hQ g c hl hs ha hb
  obtain ⟨he,hq⟩ := dispatch g hl (grid w) c hc
  rw [ht l,he,hq,Nat.add_assoc]
  exact ⟨Nat.add_le_add ((ht l) ▸ hP l) hcost,sol g⟩

theorem length_uniform (cert : Endgame.StaticHyp Endgame.windows) : LengthUniform := by
  obtain ⟨w,d,ok⟩ := generate cert
  obtain ⟨t,ht⟩ := table w
  exact ⟨_,generated t,bounded ok t ht⟩

#print axioms length_uniform
end Stitch.Uniform
