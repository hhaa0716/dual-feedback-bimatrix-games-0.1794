import Uniform.Embed
import Uniform.Main
import Mathlib.Data.Fintype.Sum

/-!
A conditional interface for the remaining evaluator problem. The only missing
machine here takes literal bits on two stacks and must execute a bounded-depth
rational circuit. Its tape set may be entirely different from the generator's.
We join the two programs, check the intermediate configuration, bound the
composed time, and compile to an ordinary finite multitape machine.
-/
namespace Stitch.Uniform
open Fixed Function

/-- A sufficient evaluator specification. This file supplies no witness for it.
The transition bound may be any polynomial in bit length and circuit charge. -/
def Evaluator (d : ℕ) : Prop :=
  ∃ (k : ℕ) (i b o : Fin k) (p : Cmd (Fin k)) (P : Polynomial ℕ), i ≠ b ∧
    ∀ (x : Instance) (c : Circuit x.m x.n),
      (∀ l, Shallow d (c.left l)) → (∀ r, Shallow d (c.right r)) →
      let s := canonical x.g
      ∃ t, Runs p (update (isolated i s) b c.serialize) t
          (P.eval (s.length + (c.size + c.charge s))) ∧ t o = c.execute s

def TapeSolver : Prop :=
  ∃ f : Instance → List Bool, MultiTape.Computes (fun x : Instance => canonical x.g) f ∧
    ∀ x, Normalized x.g → Solved x.g (f x)

private theorem ports {k l : ℕ} {i b : Fin k} {j a : Fin l}
    (h : i ≠ b) (h' : j ≠ a) :
    ∃ r : Fin k → Fin k ⊕ Fin l, Injective r ∧ r i = .inr j ∧ r b = .inr a := by
  let r : Fin k → Fin k ⊕ Fin l := fun z =>
    if z = i then .inr j else if z = b then .inr a else .inl z
  refine ⟨r,?_,by simp [r],by simp [r,h.symm]⟩
  intro u v he
  unfold r at he
  split_ifs at he <;> simp_all

private theorem start (w : Word 2) :
    ∃ (k : ℕ) (i o : Fin k) (p : Cmd (Fin k)) (P : Polynomial ℕ), i ≠ o ∧
      ∀ x : Instance, let s := canonical x.g
                      Runs p (isolated i s) (update (isolated i s) o (grid w x.m x.n))
                        (P.eval s.length) := by
  obtain ⟨k,i,o,p,P,hio,run⟩ := direct_clean w
  refine ⟨k,i,o,p,P,hio,fun x => ?_⟩
  have pre : ∃ tail, canonical x.g = Code.unary x.m ++ Code.unary x.n ++ tail := by
    unfold canonical
    simp only [Code.unary,List.append_assoc]
    exact ⟨_,rfl⟩
  obtain ⟨tail,ht⟩ := pre
  dsimp only
  rw [ht]
  simpa only [Loops.put,isolated,if_neg hio.symm,List.append_nil] using run x.m x.n tail


/-- This implication only requires an evaluator for the depth of the one
printed family, regardless of how many input bits there are. -/
theorem link {w : Word 2} {d : ℕ} (ok : Implements w d) (machine : Evaluator d) :
    TapeSolver := by
  obtain ⟨k,i,b,p,P,hib,run⟩ := start w
  obtain ⟨l,j,a,o,q,Q,hja,eval⟩ := machine
  obtain ⟨r,hr,ri,rb⟩ := ports hib hja
  let v : Fin l → Fin k ⊕ Fin l := Sum.inr
  have hv : Injective v := fun _ _ h => Sum.inr.inj h
  obtain ⟨S,hS⟩ := grid_bound w
  obtain ⟨R,hR⟩ := run_bound d S
  choose c hc hl hr' hs using fun x : Instance => ok x.m x.n
  refine ⟨fun x => (c x).execute (canonical x.g),?_,fun x => hs x x.g⟩
  apply MultiTape.compile_poly (v j) (v o) (.seq (p.rename r) (q.rename v))
    (P + Q.comp (Polynomial.X + R))
  intro x
  have hd := canonical_dims x.g
  have hsize := hS (canonical x.g).length x.m x.n (by omega) (by omega)
  rw [hc x,Circuit.serialize_length] at hsize
  have hcost := hR x.g (c x) le_rfl hsize (hl x) (hr' x)
  obtain ⟨t,rt,ho⟩ := eval x (c x) (hl x) (hr' x)
  have g := (run x).rename r hr
  have e := rt.rename v hv
  rw [expand_update r hr,expand_isolated r hr,ri,rb,hc x] at g
  rw [expand_update v hv,expand_isolated v hv] at e
  refine ⟨expand v t,?_,(expand_apply v hv t o).trans ho⟩
  apply (g.seq e).up
  rw [Polynomial.eval_add,Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_X]
  exact Nat.add_le_add_left (monotone_nat Q
    (Nat.add_le_add_left ((Nat.le_add_left _ _).trans hcost) _)) _

theorem solver_of_evaluator (cert : Endgame.StaticHyp Endgame.windows)
    (machine : ∀ d, Evaluator d) : TapeSolver := by
  obtain ⟨_,d,ok⟩ := generate cert
  exact link ok (machine d)

#print axioms solver_of_evaluator
end Stitch.Uniform
