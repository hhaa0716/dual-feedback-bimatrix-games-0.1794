import Uniform.DirectParse
import Uniform.LoopWords
import Uniform.Macro
import Uniform.Table

/-!
A single machine selects the formula for the dimensions actually present
at the front of the input. The two unary fields are restored after the
word printer returns. The payload is arbitrary, including the empty list.
-/

namespace Stitch.Uniform
open Fixed.Code Loops

/-- At return, only two stacks have content. They hold the complete original
input and the formula for this pair of dimensions. -/
theorem direct_clean (w : Word 2) :
    ∃ (k : ℕ) (i o : Fin k) (p : Cmd (Fin k)) (P : Polynomial ℕ),
      i ≠ o ∧ ∀ (m n : ℕ) (tail : List Bool),
        let s := unary m ++ unary n ++ tail
        Runs p (isolated i s) (put (isolated i s) o (grid w m n)) (P.eval s.length) := by
  obtain ⟨r,P,hP⟩ := print_all (fun e => Macro.expr e) w
  let i : Fin (r+4) := ⟨0,by omega⟩
  let o : Fin (r+4) := ⟨1,by omega⟩
  let a : Fin (r+4) := ⟨2,by omega⟩
  let b : Fin (r+4) := ⟨3,by omega⟩
  have distinct (x y : Fin (r+4)) (h : x.val ≠ y.val) : x ≠ y :=
    fun he => h (congrArg Fin.val he)
  have hio : i ≠ o := distinct i o (by simp [i,o])
  have hia : i ≠ a := distinct i a (by simp [i,a])
  have hib : i ≠ b := distinct i b (by simp [i,b])
  have hao : a ≠ o := distinct a o (by simp [a,o])
  have hbo : b ≠ o := distinct b o (by simp [b,o])
  have hab : a ≠ b := distinct a b (by simp [a,b])
  let tmp : ℕ → Fin (r+4) := fun j => ⟨if j < r then j+4 else 0,by split <;> omega⟩
  have ht (j : ℕ) (hj : j < r) : (tmp j).val = j+4 := by simp [tmp,hj]
  have hinj (j : ℕ) (hj : j < r) (l : ℕ) (hl : l < r) (h : tmp j = tmp l) : j = l := by
    have e := congrArg Fin.val h
    rw [ht j hj,ht l hl] at e
    omega
  have fresh (j : ℕ) (hj : j < r) (x : Fin (r+4)) (hx : x.val < 4) : tmp j ≠ x := by
    apply distinct
    rw [ht j hj]
    omega
  let src : Fin 2 → Fin (r+4) := Fin.cons b (fun _ : Fin 1 => a)
  have fsrc (j) (hj : j < r) (l) : tmp j ≠ src l := by
    cases l using Fin.cases with
    | zero => exact fresh j hj b (by simp [b])
    | succ l => exact fresh j hj a (by simp [a])
  have osrc (l) : o ≠ src l := by
    cases l using Fin.cases with
    | zero => exact hbo.symm
    | succ l => exact hao.symm
  obtain ⟨c,hc⟩ := hP src o tmp hinj (fun j hj => fresh j hj o (by simp [o])) fsrc osrc
  let p := Cmd.seq (.seq (Header.read i a o) (Header.read i b o))
      (.seq c (.seq (Header.restore i b) (Header.restore i a)))
  refine ⟨r+4,i,o,p,P + (7 * Polynomial.X + 16),hio,?_⟩
  intro m n tail
  let s := unary m ++ unary n ++ tail
  let start := isolated i s
  obtain ⟨t,ha,ti,ta,ft,ra⟩ := Header.field hia hio hao m (unary n ++ tail) start
    (by simp [start,isolated,s]) (by simp [start,isolated,hia.symm])
    (by simp [start,isolated,hio.symm])
  obtain ⟨u,hb,ui,ub,fu,rb⟩ := Header.field hib hio hbo n tail t ti
    (by rw [ft b hib.symm hab.symm]; simp [start,isolated,hib.symm])
    (by rw [ft o hio.symm hao.symm]; simp [start,isolated,hio.symm])
  let x : State 2 := Fin.cons n (fun _ : Fin 1 => m)
  have len : s.length = m+1+(n+1)+tail.length := by simp [s,length_unary,Nat.add_assoc]
  have bound (l : Fin 2) : x l ≤ s.length := by
    cases l using Fin.cases with
    | zero => simp only [x,Fin.cons_zero]; omega
    | succ l => simp only [x,Fin.cons_succ]; omega
  have args (l : Fin 2) : u (src l) = List.replicate (x l) true := by
    cases l using Fin.cases with
    | zero => exact ub
    | succ l => exact (fu a hia.symm hab).trans ta
  have empty (j : ℕ) (hj : j < r) : u (tmp j) = [] := by
    have ji := fresh j hj i (by simp [i])
    rw [fu _ ji (fresh j hj b (by simp [b])),ft _ ji (fresh j hj a (by simp [a]))]
    simp [start,isolated,ji]
  have middle := hc x s.length u bound args empty
  have finish := Runs.seq (rb (grid w m n)) (ra (grid w m n))
  refine Runs.up (Runs.seq (Runs.seq ha hb) (Runs.seq middle finish)) ?_
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X]
  change _ ≤ P.eval s.length + (7 * s.length + 16)
  omega

theorem direct (w : Word 2) :
    ∃ (k : ℕ) (i o : Fin k) (p : Cmd (Fin k)) (P : Polynomial ℕ),
      i ≠ o ∧ ∀ (m n : ℕ) (tail : List Bool),
        let s := unary m ++ unary n ++ tail
        ∃ t, Runs p (isolated i s) t (P.eval s.length) ∧ t o = grid w m n ∧ t i = s := by
  obtain ⟨k,i,o,p,P,hio,h⟩ := direct_clean w
  refine ⟨k,i,o,p,P,hio,fun m n tail => ⟨_,h m n tail,?_,?_⟩⟩
  · simp [put,isolated,hio.symm]
  · simp [put,isolated,hio]

#print axioms direct_clean
#print axioms direct
end Stitch.Uniform
