import Uniform.LoopWords
import Uniform.Macro

/-! Specialization to one unary input. Stacks 0 and 1 are the input and
output. Exactly `d` additional stacks suffice for the entire execution,
where `d` depends on the fixed word template alone. -/
namespace Stitch.Uniform.Loops

theorem program {w : Word 1} (h : Printer w) :
    ∃ (m : ℕ) (i o : Fin m) (c : Cmd (Fin m)) (P : Polynomial ℕ),
       i ≠ o ∧ ∀ n, ∃ t, Runs c (isolated i (List.replicate n true)) t (P.eval n) ∧
         t o = w.eval (fun _ => n) := by
  obtain ⟨d,p,hp⟩ := h
  let i : Fin (d+2) := ⟨0,by omega⟩
  let o : Fin (d+2) := ⟨1,by omega⟩
  let tmp : ℕ → Fin (d+2) := fun j => ⟨if j < d then j+2 else 0,by split <;> omega⟩
  have ht (j : ℕ) (hj : j < d) : (tmp j).val = j+2 := by simp [tmp,hj]
  have hinj (a : ℕ) (ha : a < d) (b : ℕ) (hb : b < d) (h : tmp a = tmp b) : a = b := by
    have e := congrArg Fin.val h
    rw [ht a ha, ht b hb] at e
    omega
  have hi (j : ℕ) (hj : j < d) : tmp j ≠ i := by
    intro eq
    have e := congrArg Fin.val eq
    rw [ht j hj] at e
    change j+2 = 0 at e
    omega
  have ho (j : ℕ) (hj : j < d) : tmp j ≠ o := by
    intro eq
    have e := congrArg Fin.val eq
    rw [ht j hj] at e
    change j+2 = 1 at e
    omega
  have hio : o ≠ i := by
    intro h
    have e := congrArg Fin.val h
    change 1 = 0 at e
    omega
  obtain ⟨c,hc⟩ := hp (fun _ => i) o tmp hinj ho (fun j hj _ => hi j hj) (fun _ => hio)
  refine ⟨d+2,i,o,c,p,hio.symm,fun n => ?_⟩
  let s := isolated i (List.replicate n true)
  have runs := hc (fun _ => n) n s (fun _ => le_rfl) (fun _ => by simp [s,isolated])
    (fun j hj => by simp [s,isolated,hi j hj])
  exact ⟨_,runs,by simp [put,s,isolated,hio]⟩

theorem word_program (w : Word 1) :
    ∃ (m : ℕ) (i o : Fin m) (c : Cmd (Fin m)) (P : Polynomial ℕ),
       i ≠ o ∧ ∀ n, ∃ t, Runs c (isolated i (List.replicate n true)) t (P.eval n) ∧
         t o = w.eval (fun _ => n) :=
  program (print_all (fun e => Macro.expr e) w)

#print axioms word_program
end Stitch.Uniform.Loops
