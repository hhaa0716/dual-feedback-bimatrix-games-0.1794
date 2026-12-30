import Tape.Best
import Tape.Codec
import Bit.Canonical

/-! Summing arbitrary finite arrays on tapes. The intermediate registers
hold reduced fractions. Their code lengths are bounded uniformly over
all partial sums by the linear bound on rational widths. -/
namespace Stitch.Tape
open Bit
variable {X : Type} {E : X → W} {n : X → ℕ} {a : ∀ x, Fin (n x) → ℚ}

private theorem qcode_size (q : ℚ) :
    (qcode q).length = 2*(2*q.num.natAbs.size+1+1)+1+q.den.size := by
  simp only [qcode,zcode,pair_length,Nat.size_eq_bits_len,List.length_cons,List.length_nil]

theorem fit_of_qcode (q : ℚ) : Fits (qcode q).length (q : ℝ) := by
  rw [qcode_size]
  refine ⟨q.num,q.den,q.den_pos,?_,?_,Rat.cast_def q⟩
  · exact (Nat.size_le.mp (by omega)).le
  · exact (Nat.size_le.mp (by omega)).le

theorem qcode_of_fit {b : ℕ} {q : ℚ} (h : Fits b (q : ℝ)) :
    (qcode q).length ≤ 5*b+10 := by
  rw [qcode_size]
  have hw := h.width_le
  rw [rational_width,rationalWidth,max_le_iff,bits_le,bits_le] at hw
  have hs {t : ℕ} (ht : t ≤ 2^b) : t.size ≤ b+1 := by
    rw [Nat.size_le,pow_succ]
    have := Nat.one_le_two_pow (n := b)
    omega
  have := hs hw.1
  have := hs hw.2
  omega

/-- A single polynomial controls every entry, including entries addressed
by indices of different unary lengths. -/
theorem QA.width (hn : U E n) (h : QA E n a) :
    ∃ p : Polynomial ℕ, ∀ x i, Fits (p.eval (E x).length) (a x i : ℝ) := by
  obtain ⟨p,hp⟩ := P.length (QA.code h)
  obtain ⟨r,hr⟩ := hn.bound
  refine ⟨p.comp (2*Polynomial.X+1+r),fun x i =>
    (fit_of_qcode (a x i)).up ((hp ⟨x,i⟩).trans ?_)⟩
  rw [Polynomial.eval_comp]
  apply mono
  simp only [idxEnv,pair_length,ones,List.length_replicate,Polynomial.eval_add,
    Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_one,Polynomial.eval_X]
  exact Nat.add_le_add_left (i.isLt.le.trans (hr x)) _

private def partialSum {m : ℕ} (v : Fin m → ℚ) (k : ℕ) : ℚ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < k), v i

private theorem partial_end {m : ℕ} (v : Fin m → ℚ) :
    partialSum v m = ∑ i, v i := by
  simp [partialSum]

private theorem partial_step {m : ℕ} (v : Fin m → ℚ) (i : Fin m) :
    partialSum v (i.val+1) = partialSum v i.val + v i := by
  have he : Finset.univ.filter (fun j : Fin m => j.val < i.val+1) =
      insert i (Finset.univ.filter (fun j : Fin m => j.val < i.val)) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
    omega
  rw [partialSum,partialSum,he,Finset.sum_insert (by simp),add_comm]

private theorem partial_size {m b : ℕ} {v : Fin m → ℚ}
    (h : ∀ i, Fits b (v i : ℝ)) (k : ℕ) :
    (qcode (partialSum v k)).length ≤ 5*(m*(b+2))+10 := by
  apply qcode_of_fit
  rw [partialSum, Rat.cast_sum]
  apply (fits_partial_sum _ h).up
  apply Nat.mul_le_mul_right
  simpa using (Finset.card_le_univ (Finset.univ.filter (fun i : Fin m => i.val < k)))

theorem QA.sum (hn : U E n) (h : QA E n a) :
    Q E (fun x => ∑ i, a x i) := by
  let s := fun x k => qcode (partialSum (a x) k)
  have it : P E (fun x => s x (n x)) := by
    refine P.iter (s := s) hn ?_ ?_ ?_
    · exact (P.const (qcode 0)).congr (fun x => by simp [s,partialSum])
    · obtain ⟨r,hr⟩ := hn.bound
      obtain ⟨p,hp⟩ := QA.width hn h
      refine ⟨5*(r*(p+2))+10,fun x k _ => (partial_size (hp x) k).trans ?_⟩
      simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (hr x))) _
    · have prev : Q (state (n := n) E s) (fun y => partialSum (a y.1) y.2.val) :=
        Q.of_code (P.prev E n s)
      have entry := QA.get h (r := Sigma.fst) (P.env E n s) (fun y => y.2) (U.idx E n s)
      exact (prev.add entry).code.congr (fun y => congrArg qcode (partial_step _ y.2).symm)
  exact Q.of_code (it.congr fun x => congrArg qcode (partial_end _))

theorem ZA.sum {v : ∀ x, Fin (n x) → ℤ} (hn : U E n) (h : ZA E n v) :
    Z E (fun x => ∑ i, v x i) := by
  have hv : QA E n (fun x i => (v x i : ℚ)) := Z.toQ h
  have hq : Q E (fun x => ((∑ i, v x i : ℤ) : ℚ)) :=
    (QA.sum hn hv).congr fun x => (Int.cast_sum _ _).symm
  exact hq.1

#print axioms QA.sum
#print axioms ZA.sum
end Stitch.Tape
