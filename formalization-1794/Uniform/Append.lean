import Fixed.CodeVector
import Mathlib.Data.List.OfFn

/-! The two copies of the row set of a probe are serialized consecutively. -/
namespace Stitch.Uniform
open Fixed

private theorem pack_flat {m : ℕ} (s : Fin m → List Bool) :
    Code.pack s = (List.ofFn s).flatten := by
  induction m with
  | zero => simp [Code.pack]
  | succ m ih => rw [Code.pack, List.ofFn_succ, List.flatten_cons, ih]

theorem pack_append {m n : ℕ} (s : Fin m → List Bool) (t : Fin n → List Bool) :
    Code.pack (Fin.append s t) = Code.pack s ++ Code.pack t := by
  rw [pack_flat, List.ofFn_fin_append, List.flatten_append, pack_flat, pack_flat]

theorem pack_map_append {m n : ℕ} {α : Type} (s : Fin m → α) (t : Fin n → α)
    (f : α → List Bool) :
    Code.pack (fun i => f (Fin.append s t i)) =
      Code.pack (fun i => f (s i)) ++ Code.pack (fun i => f (t i)) := by
  rw [pack_flat, List.ofFn_comp' (Fin.append s t) f, List.ofFn_fin_append, List.map_append,
    List.flatten_append, pack_flat, List.ofFn_comp' s f, pack_flat, List.ofFn_comp' t f]

end Stitch.Uniform
