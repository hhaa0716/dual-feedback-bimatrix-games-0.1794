import Packed.Weave
import Packed.FastWeights

/-! Direct multiplication by the three fixed integer matrices for the
time kernel. Columns are generated from unit inputs and checked by
kernel reduction. No restriction on the sign of the input is needed. -/
namespace Stitch.Packed
open IntCert

open Fast

private def time (i : Slot) := times[i.val]?.getD 0
private def width (i : Slot) := times[i.val+1]?.getD 0 - time i
private def impulse (upper : Bool) (n i : Slot) (k : Fin 3) : Cost :=
  cost (time i) (width i) (if n.val < i.val then 1 else 0)
    (if upper then 0 else if n = i then 1 else 0)
    (if upper then if n = i then 1 else 0 else 0) false k.val

private def entry (f : Cost → Int) (upper : Bool) (n : Slot) : Int :=
  enc fun i k => f (impulse upper n i k)

private def Lin (f : Cost → Int) : Prop :=
  ∀ (t h p l r : Int) (j : Bool) (k : Nat),
    f (cost t h p l r j k) = f (cost t h 1 0 0 false k)*p +
      f (cost t h 0 1 0 false k)*l + f (cost t h 0 0 1 false k)*r

private theorem lin_w : Lin Cost.w := by
  unfold Lin
  intros
  simp only [cost]
  split_ifs <;> ring

private theorem lin_S : Lin Cost.S := by
  unfold Lin
  intros
  simp only [cost]
  split_ifs <;> ring

private theorem lin_U : Lin Cost.U := by
  unfold Lin
  intros
  simp only [cost]
  split_ifs <;> ring

private theorem prefix_sum (f : Nat → Int) (i : Slot) :
    ((List.range i.val).map f).sum =
      ∑ n : Slot, if n.val < i.val then f n.val else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun n => if n < i.val then f n else 0) 11,
    ← Finset.sum_filter]
  have e : ((Finset.range 11).filter (fun n => n < i.val)) = Finset.range i.val := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [e]
  generalize i.val = m
  induction m with
  | zero => simp
  | succ m ih => simp [List.range_succ, ih, Finset.sum_range_succ]

private theorem impulse_decomp (g : Array Int) (j : Bool)
    (f : Cost → Int) (hf : Lin f) (i : Slot) (k : Fin 3) :
    f (segmentCost g j i k) =
      (∑ n : Slot, f (impulse false n i k) * left g j n) +
      (∑ n : Slot, f (impulse true n i k) * right g j n) := by
  unfold segmentCost
  simp only [prefix_sum]
  let a := f (cost (time i) (width i) 1 0 0 false k.val)
  let b := f (cost (time i) (width i) 0 1 0 false k.val)
  let c := f (cost (time i) (width i) 0 0 1 false k.val)
  rw [hf]
  change a * (∑ n : Slot, if n.val < i.val then left g j n + right g j n else 0) +
    b * left g j i + c * right g j i = _
  have il (n : Slot) : f (impulse false n i k) =
      (if n.val < i.val then a else 0) + (if n = i then b else 0) := by
    unfold impulse
    rw [hf]
    simp [a,b, mul_ite]
  have ir (n : Slot) : f (impulse true n i k) =
      (if n.val < i.val then a else 0) + (if n = i then c else 0) := by
    unfold impulse
    rw [hf]
    simp [a,c, mul_ite]
  simp only [il, ir, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.mul_sum,
    mul_ite, mul_add, mul_zero]
  simp [Finset.sum_ite_eq', ← Finset.sum_add_distrib, add_assoc, add_comm, add_left_comm]
  apply Finset.sum_congr rfl
  intro n _
  split <;> simp

private theorem swap (x : Slot → Slot → Fin 3 → Int) (v : Slot → Int) :
    enc (fun i k => ∑ n : Slot, x n i k * v n) =
      ∑ n : Slot, enc (x n) * v n := by
  simp only [enc, Finset.sum_mul]
  have e (i : Slot) :
      (∑ k : Fin 3, ∑ n : Slot, x n i k * v n * (B:Int)^(3*i.val+k.val)) =
      (∑ n : Slot, ∑ k : Fin 3, x n i k * v n * (B:Int)^(3*i.val+k.val)) :=
    Finset.sum_comm
  simp_rw [e]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun k _ => mul_right_comm _ _ _

private theorem dot_formula (g : Array Int) (j : Bool) (f : Cost → Int) (hf : Lin f) :
    enc (fun i k => f (segmentCost g j i k)) =
      (∑ n : Slot, entry f false n * left g j n) +
      (∑ n : Slot, entry f true n * right g j n) := by
  have add (x y : Vec) : enc (fun i k => x i k + y i k) = enc x + enc y := by
    simp only [enc, add_mul, Finset.sum_add_distrib]
  simp only [impulse_decomp g j f hf]
  rw [add (fun i k => ∑ n : Slot, f (impulse false n i k) * left g j n)
    (fun i k => ∑ n : Slot, f (impulse true n i k) * right g j n)]
  rw [swap (fun n i k => f (impulse false n i k)) (left g j),
    swap (fun n i k => f (impulse true n i k)) (right g j)]
  rfl

set_option maxHeartbeats 1000000 in
private theorem fastwL_eq (v : Slot → Int) :
    fastwL v = ∑ n : Slot, entry Cost.w false n * v n := by
  simp only [Slot, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  rfl

set_option maxHeartbeats 1000000 in
private theorem fastwR_eq (v : Slot → Int) :
    fastwR v = ∑ n : Slot, entry Cost.w true n * v n := by
  simp only [Slot, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  rfl

set_option maxHeartbeats 1000000 in
private theorem fastSL_eq (v : Slot → Int) :
    fastSL v = ∑ n : Slot, entry Cost.S false n * v n := by
  simp only [Slot, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  rfl

set_option maxHeartbeats 1000000 in
private theorem fastSR_eq (v : Slot → Int) :
    fastSR v = ∑ n : Slot, entry Cost.S true n * v n := by
  simp only [Slot, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  rfl

set_option maxHeartbeats 1000000 in
private theorem fastUL_eq (v : Slot → Int) :
    fastUL v = ∑ n : Slot, entry Cost.U false n * v n := by
  simp only [Slot, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  rfl

set_option maxHeartbeats 1000000 in
private theorem fastUR_eq (v : Slot → Int) :
    fastUR v = ∑ n : Slot, entry Cost.U true n * v n := by
  simp only [Slot, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  rfl

set_option maxHeartbeats 1000000 in
theorem quickCost_eq (g : Array Int) (isJ : Bool) :
    quickCost g isJ = encCost (segmentCost g isJ) := by
  have hext (a b : Cost) (hw : a.w = b.w) (hs : a.S = b.S) (hu : a.U = b.U)
      (hj : a.J = b.J) (hf : a.F = b.F) : a = b := by
    cases a; cases b; simp_all
  apply hext
  · dsimp only [quickCost, encCost]
    rw [dot_formula g isJ Cost.w lin_w, fastwL_eq, fastwR_eq]
  · dsimp only [quickCost, encCost]
    rw [dot_formula g isJ Cost.S lin_S, fastSL_eq, fastSR_eq]
  · dsimp only [quickCost, encCost]
    rw [dot_formula g isJ Cost.U lin_U, fastUL_eq, fastUR_eq]
  · cases isJ <;> rfl
  · cases isJ <;> rfl

#print axioms quickCost_eq
end Stitch.Packed
