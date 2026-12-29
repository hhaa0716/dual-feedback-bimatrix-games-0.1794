import Uniform.Address
import Uniform.Table
import Uniform.Pool
import Uniform.Output

/-! Reify both strategies across all dimensions at once. The same two-variable
word must print the circuits before the payoff matrices are supplied. -/
namespace Stitch.Uniform
open Fixed

def Implements (w : Word 2) (d : ℕ) : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n],
    ∃ c : Circuit m n, grid w m n = c.serialize ∧
      (∀ i, Shallow d (c.left i)) ∧ (∀ j, Shallow d (c.right j)) ∧
      ∀ g : Bit.GamePair (Fin m) (Fin n), Normalized g → Solved g (c.execute (canonical g))

private theorem from_vectors
    (p : ∀ x : Instance, Game.Dist (Fin x.m)) (q : ∀ x : Instance, Game.Dist (Fin x.n))
    (hp : Arr Instance.env Instance.m (fun x => (p x).w))
    (hq : Arr Instance.env Instance.n (fun x => (q x).w))
    (ok : ∀ x : Instance, Game.Box x.A → Game.Box x.B → Game.Nash x.A x.B (p x) (q x)) :
    ∃ (w : Word 2) (d : ℕ), Implements w d := by
  obtain ⟨a,d,ha,hda,hea⟩ := vector (a := fun x : Instance => (p x).w) Instance.rows hp
  obtain ⟨b,e,hb,hdb,heb⟩ := vector (a := fun x : Instance => (q x).w) Instance.cols hq
  let C := fun x : Instance => (⟨a x,b x⟩ : Circuit x.m x.n)
  obtain ⟨w,hw⟩ := ha.append hb
  have wire (x : Instance) : grid w x.m x.n = (C x).serialize := hw x
  refine ⟨w,max d e,?_⟩
  intro m n hm hn
  let X := fun g : Bit.GamePair (Fin m) (Fin n) => (⟨m,n,hm,hn,g⟩ : Instance)
  let x := X (0,0)
  refine ⟨C x,wire x,fun i => (hda x i).up (le_max_left _ _),
    fun j => (hdb x j).up (le_max_right _ _),?_⟩
  intro g hg
  have eq : (C x : Circuit m n) = C (X g) :=
    Circuit.serialize_injective ((wire x).symm.trans (wire (X g)))
  rw [eq]
  obtain ⟨hA,hB⟩ := (X g).boxes hg
  exact solved (g := g) (p := p (X g)) (q := q (X g))
    (a := fun i => (a (X g) i).eval (Instance.env.input (X g)))
    (b := fun j => (b (X g) j).eval (Instance.env.input (X g)))
    (hea (X g)) (heb (X g)) (ok (X g) hA hB)

theorem generate (cert : Endgame.StaticHyp Endgame.windows) :
    ∃ (w : Word 2) (d : ℕ), Implements w d := by
  obtain ⟨p,q,hp,hq,ok⟩ := output cert Instance.rows Instance.cols Instance.left Instance.right
  exact from_vectors p q hp hq ok

#print axioms generate
end Stitch.Uniform
