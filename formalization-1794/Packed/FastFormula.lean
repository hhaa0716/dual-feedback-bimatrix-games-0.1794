import Packed.FastRaw
import Packed.Check

namespace Stitch.Packed.Fast
open IntCert

private theorem ref {x y : Nat} :
    ((beat x y : Nat) : Int) = Packed.pos ((x:Int) - (y:Int)) := by
  have ha : Packed.mask = mask := rfl
  have hb : ((mask:Int) + ((x:Int) - (y:Int))).toNat = mask+x-y := by omega
  rw [Packed.pos, ha, hb]
  rfl

def lift (l : Six) : Words := ⟨l.l0,l.l1,l.l2,l.l3,l.l4,l.l5⟩

theorem goodparam {p : Param} (h : param p = true) : goodParam p = true := by
  simp only [param, small5, decide_eq_true_eq] at h
  simp only [goodParam, decide_eq_true_eq, abs_le]
  omega

theorem goodrows {s : Rows} (h : constraints s = true) : goodRows s = true := by
  simp only [constraints, small5, decide_eq_true_eq] at h
  simp only [goodRows, decide_eq_true_eq, abs_le]
  omega

set_option maxHeartbeats 1500000 in
theorem line_eq {p : Param} {s : Rows} {j d : Cost} (l : Six)
    (hp : param p = true) (hs : constraints s = true)
    (hj : nn j = true) (hd : nn d = true) :
    line p s j d l = Packed.line p s j d (lift l) := by
  simp only [param, constraints, nn, small5, decide_eq_true_eq] at hp hs hj hd
  obtain ⟨_,_,hm,_,hc,_,ham,_,hac,_⟩ := hp
  obtain ⟨hB,_,hZ,_,hbp,_,hzp,_,hcap,_⟩ := hs
  obtain ⟨hw,hS,hU,hJ,hF⟩ := hj
  obtain ⟨dw,dS,dU,dJ,dF⟩ := hd
  simp only [line, Packed.line, packedBound, Packed.posSum, IntCert.residual,
    objective, rhs, Words.raw, lift, P, Int.natCast_emod, Int.natCast_add,
    Int.natCast_mul, ref, Int.toNat_of_nonneg hm, Int.toNat_of_nonneg hc,
    Int.toNat_of_nonneg ham, Int.toNat_of_nonneg hac, Int.toNat_of_nonneg hB,
    Int.toNat_of_nonneg hZ, Int.toNat_of_nonneg hbp, Int.toNat_of_nonneg hzp,
    Int.toNat_of_nonneg hcap, Int.toNat_of_nonneg hw, Int.toNat_of_nonneg hS,
    Int.toNat_of_nonneg hU, Int.toNat_of_nonneg hJ, Int.toNat_of_nonneg hF,
    Int.toNat_of_nonneg dw, Int.toNat_of_nonneg dS, Int.toNat_of_nonneg dU,
    Int.toNat_of_nonneg dJ, Int.toNat_of_nonneg dF, Packed.total]
  congr 1
  congr 1
  repeat' apply congrArg₂ (fun x y : Int => x + y)
  all_goals
    apply congrArg Packed.pos
    norm_num
    ring

#print axioms line_eq
end Stitch.Packed.Fast
