import Packed.Compute
import Stitch.IntBridge
import Mathlib.Algebra.BigOperators.Fin

/-! The lane index of time control k of segment i is 3i+k.
This converts the executable right fold to the mathematical encoding. -/
namespace Stitch.Packed
open IntCert

def encCost (j : Fin 11 → Fin 3 → Cost) : Cost :=
  ⟨enc (fun i k => (j i k).w), enc (fun i k => (j i k).S),
   enc (fun i k => (j i k).U), enc (fun i k => (j i k).J),
   enc (fun i k => (j i k).F)⟩

private theorem weave_proj (f : Cost → Int)
    (hz : f ⟨0,0,0,0,0⟩ = 0)
    (hw : ∀ a b, f (weft a b) = f a + B * f b)
    {n : Nat} (j : Fin n → Fin 3 → Cost) :
    f (weave (List.ofFn fun i => List.ofFn (j i)).flatten) =
    ∑ i : Fin n, ∑ k : Fin 3, f (j i k) * (B:Int)^(3*i.val+k.val) := by
  induction n with
  | zero => simp [weave, hz]
  | succ n ih =>
    let t := fun i : Fin n => j i.succ
    rw [List.ofFn_succ, List.flatten_cons, Fin.sum_univ_succ]
    change f (weft (j 0 0) (weft (j 0 1) (weft (j 0 2)
      (weave (List.ofFn fun i => List.ofFn (t i)).flatten)))) = _
    rw [hw, hw, hw, ih t, Fin.sum_univ_three]
    have he (i : Fin n) (k : Fin 3) :
        3*i.succ.val+k.val = (3*i.val+k.val)+3 := by simp only [Fin.val_succ]; omega
    simp only [he, pow_add, ← mul_assoc, ← Finset.sum_mul, t, Fin.val_zero, mul_zero,
      zero_add]
    change _ = (f (j 0 0) * (B:Int)^0 + f (j 0 1) * (B:Int)^1 +
      f (j 0 2) * (B:Int)^2) + _
    ring

theorem weave_eq (j : Fin 11 → Fin 3 → Cost) :
    weave (List.ofFn fun i => List.ofFn (j i)).flatten = encCost j := by
  have ext (a b : Cost) (hw : a.w = b.w) (hs : a.S = b.S) (hu : a.U = b.U)
      (hj : a.J = b.J) (hf : a.F = b.F) : a = b := by
    cases a; cases b; simp_all
  exact ext _ _ (weave_proj Cost.w rfl (fun _ _ => rfl) j)
    (weave_proj Cost.S rfl (fun _ _ => rfl) j)
    (weave_proj Cost.U rfl (fun _ _ => rfl) j)
    (weave_proj Cost.J rfl (fun _ _ => rfl) j)
    (weave_proj Cost.F rfl (fun _ _ => rfl) j)

set_option maxHeartbeats 1000000 in
theorem kernel_costs (g : Array Int) :
    (kernel g).map Prod.fst = (List.ofFn fun i => List.ofFn (segmentCost g true i)).flatten ∧
    (kernel g).map Prod.snd = (List.ofFn fun i => List.ofFn (segmentCost g false i)).flatten :=
  ⟨rfl,rfl⟩

#print axioms weave_eq
#print axioms kernel_costs
end Stitch.Packed
