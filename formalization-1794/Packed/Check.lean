import Packed.Linear
import Packed.Test
import Kernel.Accepted

/-! Unpack a successful test into the same arithmetic contract as the
scalar checker. Each control keeps the same 44 half-masses. -/
namespace Stitch.Packed
open IntCert

private def unpackDual (l : Words) (n : Nat) : Dual :=
  l.atLane ⟨(n/3)%11, Nat.mod_lt _ (by decide)⟩ ⟨n%3, Nat.mod_lt _ (by decide)⟩

private theorem segment_unpack (l : Words) : segmentDual (unpackDual l) = l.atLane := by
  funext i k
  unfold segmentDual unpackDual
  congr 1 <;> apply Fin.ext <;> simp only <;> omega

private theorem costs_good {j : Fin 11 → Fin 3 → Cost}
    (h : (List.ofFn fun i => List.ofFn (j i)).flatten.all goodCost = true) :
    ∀ i k, goodCost (j i k) = true := by
  intro i k
  apply List.all_eq_true.mp h
  exact List.mem_flatten.mpr ⟨List.ofFn (j i), List.mem_ofFn.mpr ⟨i,rfl⟩,
    List.mem_ofFn.mpr ⟨k,rfl⟩⟩

theorem accepted (u : Cover.Box) (g : Array Int) (m : List Words) (h : test u g m = true) :
    Stitch.Kernel.Accepted u := by
  unfold test at h
  dsimp only at h
  rw [(kernel_costs g).1, (kernel_costs g).2, weave_eq, weave_eq] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hg,hs⟩, hj⟩, hd⟩, hc⟩ := h
  refine ⟨g, hg, ?_⟩
  intro key hk
  obtain ⟨r,hr⟩ := List.mem_iff_getElem?.mp hk
  have ht := List.all_eq_true.mp hc (key,r) (List.mk_mem_zipIdx_iff_getElem?.mpr hr)
  let l := m[r]?.getD default
  change testLine u g (encCost (segmentCost g true)) (encCost (segmentCost g false)) l key =
    true at ht
  unfold testLine at ht
  cases hb : blossom u key with
  | none => simp [hb] at ht
  | some p =>
    simp only [hb, Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨v,hv⟩ := packed_line ht.1.2 hs (costs_good hj) (costs_good hd) ht.1.1 ht.2
    refine ⟨p, unpackDual l, v, rfl, ?_⟩
    rw [kernel_terms, segment_unpack]
    exact hv

#print axioms accepted
end Stitch.Packed
