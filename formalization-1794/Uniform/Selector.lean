import Uniform.First
import Uniform.Fan

namespace Stitch.Uniform

/-- Select the payload at the least passing index, using a maximum and a sum. -/
theorem firstRep {X : Type} {E : Ctx X} {k : X → ℕ} [∀ x, NeZero (k x)]
    {f a : ∀ x, Fin (k x) → ℝ}
    (hk : Num E k) (hf : Arr E k f) (ha : Arr E k a) :
    Rep E (fun x => a x (first (f x))) := by
  have hs : Arr E k (fun x => firstScore (f x)) := by
    intro Y D g s i hi
    have hr := Rep.nat hi
    exact (hf s i hi).ite zero ((Rep.nat (hk.along s)).sub hr) (zero.sub hr)
  have hm : Rep E (fun x => firstScore (f x) (first (f x))) :=
    Rep.best hk hs (fun x => ⟨⟨first (f x),rfl⟩, first_max (f x)⟩)
  have hv : Arr E k (fun x i =>
      if firstScore (f x) (first (f x)) ≤ firstScore (f x) i then a x i else 0) := by
    intro Y D g s i hi
    exact (hm.along s).ite (hs s i hi) (ha s i hi) zero
  exact (Rep.total hk hv).congr (fun x => first_selected (f x) (a x))

end Stitch.Uniform
