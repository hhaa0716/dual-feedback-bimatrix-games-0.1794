import Uniform.LoopCore

/-! A finite transducer for an entire word template. The syntactic
template determines the number of reserved stacks. Only their contents
and the running time depend on the unary input registers. -/
namespace Stitch.Uniform.Loops

open Function
variable {k : ℕ}

def Counter (e : Expr k) : Prop :=
  ∃ n : ℕ, ∃ p : Polynomial ℕ, ∀ {K : Type} [DecidableEq K]
    (src : Fin k → K) (dst : K) (tmp : ℕ → K),
    (∀ i<n, ∀ j<n, tmp i = tmp j → i=j) →
    (∀ i<n, tmp i ≠ dst) → (∀ i<n, ∀ j, tmp i ≠ src j) → (∀ j, dst ≠ src j) →
    ∃ c : Cmd K, ∀ (x : State k) (b : ℕ) (s : Store K),
      (∀ i, x i ≤ b) →
      (∀ i, s (src i) = List.replicate (x i) true) →
      (∀ i<n, s (tmp i) = []) →
      e.eval x ≤ p.eval b ∧ Runs c s (put s dst (List.replicate (e.eval x) true)) (p.eval b)

def Printer (w : Word k) : Prop :=
  ∃ n : ℕ, ∃ p : Polynomial ℕ, ∀ {K : Type} [DecidableEq K]
    (src : Fin k → K) (dst : K) (tmp : ℕ → K),
    (∀ i<n, ∀ j<n, tmp i = tmp j → i=j) →
    (∀ i<n, tmp i ≠ dst) → (∀ i<n, ∀ j, tmp i ≠ src j) → (∀ j, dst ≠ src j) →
    ∃ c : Cmd K, ∀ (x : State k) (b : ℕ) (s : Store K),
      (∀ i, x i ≤ b) →
      (∀ i, s (src i) = List.replicate (x i) true) →
      (∀ i<n, s (tmp i) = []) →
      Runs c s (put s dst (w.eval x)) (p.eval b)

theorem literal (l : List Bool) : Printer (Word.const (k := k) l) := by
  refine ⟨0,Polynomial.C (l.length+1),?_⟩
  intro K _ _ o _ _ _ _ _
  refine ⟨emit o l,fun x b s _ _ _ => ?_⟩
  rw [Polynomial.eval_C]
  exact emit_ok o s l

theorem append {u v : Word k} (hu : Printer u) (hv : Printer v) :
    Printer (.append u v) := by
  obtain ⟨m,p,hp⟩ := hu
  obtain ⟨n,q,hq⟩ := hv
  refine ⟨m+n,q+p,?_⟩
  intro K _ src dst tmp hij ho hs hd
  obtain ⟨a,ha⟩ := hp src dst tmp
    (fun i hi j hj => hij i (by omega) j (by omega))
    (fun i hi => ho i (by omega)) (fun i hi => hs i (by omega)) hd
  obtain ⟨d,hb⟩ := hq src dst tmp
    (fun i hi j hj => hij i (by omega) j (by omega))
    (fun i hi => ho i (by omega)) (fun i hi => hs i (by omega)) hd
  refine ⟨.seq d a,fun x b s hx hr ht => ?_⟩
  have h₂ := hb x b s hx hr (fun i hi => ht i (by omega))
  have h₁ := ha x b (put s dst (v.eval x)) hx
    (fun i => (put_ne (Ne.symm (hd i)) _ _).trans (hr i))
    (fun i hi => (put_ne (ho i (by omega)) _ _).trans (ht i (by omega)))
  rw [put_put] at h₁
  rw [Polynomial.eval_add]
  exact .seq h₂ h₁

/-- Register 0 of the temporary block holds the loop counter.
The other temporaries can be reused once computing the bound is over. -/
theorem counted {e : Expr k} {w : Word (k+1)}
    (he : Counter e) (hw : Printer w) : Printer (.loop e w) := by
  obtain ⟨m,p,hp⟩ := he
  obtain ⟨n,q,hq⟩ := hw
  let r := q.comp (Polynomial.X + p)
  refine ⟨m+n+1,p+(1+p*(2+r)),?_⟩
  intro K _ src dst tmp hij ho hs hd
  let i := tmp 0
  let buf := fun j => tmp (j+1)
  have hio : i ≠ dst := ho 0 (by omega)
  have his (j) : i ≠ src j := hs 0 (by omega) j
  have hbi (j) (hj : j < m+n) : buf j ≠ i := by
    intro h
    have := hij (j+1) (by omega) 0 (by omega) h
    omega
  have uniq (j) (hj : j < m+n) (l) (hl : l < m+n) (h : buf j = buf l) : j = l := by
    have := hij (j+1) (by omega) (l+1) (by omega) h
    omega
  obtain ⟨a,ha⟩ := hp src i buf
    (fun j hj l hl => uniq j (by omega) l (by omega))
    (fun j hj => hbi j (by omega)) (fun j hj => hs (j+1) (by omega)) his
  let ext : Fin (k+1) → K := Fin.cons i src
  have ext_ne (j) (hj : j < n) (l) : buf j ≠ ext l := by
    cases l using Fin.cases with
    | zero => exact hbi j (by omega)
    | succ l => exact hs (j+1) (by omega) l
  have dst_ne (l) : dst ≠ ext l := by
    cases l using Fin.cases with
    | zero => exact Ne.symm hio
    | succ l => exact hd l
  obtain ⟨d,hb⟩ := hq ext dst buf
    (fun j hj l hl => uniq j (by omega) l (by omega))
    (fun j hj => ho (j+1) (by omega)) ext_ne dst_ne
  refine ⟨.seq a (.loop i (.seq (.pop i) d)),fun x b s hx hr ht => ?_⟩
  have ⟨hval,hsetup⟩ := ha x b s hx hr (fun j hj => ht (j+1) (by omega))
  have hi : s i = [] := ht 0 (by omega)
  rw [put, hi, List.append_nil] at hsetup
  let P := fun z : Store K =>
    (∀ j, z (src j) = List.replicate (x j) true) ∧ (∀ j < m+n+1, z (tmp j) = [])
  have clear (z) (hz : P z) : z i = [] := hz.2 0 (by omega)
  have frame (z l) (hz : P z) : P (put z dst l) :=
    ⟨fun j => (put_ne (Ne.symm (hd j)) _ _).trans (hz.1 j),
     fun j hj => (put_ne (ho j hj) _ _).trans (hz.2 j hj)⟩
  let f := fun j : ℕ => w.eval (Fin.cons j x)
  have step (z : Store K) (hz : P z) (j : ℕ) (hj : j < p.eval b) :
      let t := update z i (List.replicate j true)
      Runs d t (put t dst (f j)) (q.eval (b + p.eval b)) := by
    dsimp only
    refine hb (Fin.cons j x) _ _ ?_ ?_ ?_
    · intro l
      cases l using Fin.cases with
      | zero => rw [Fin.cons_zero]; omega
      | succ l => rw [Fin.cons_succ]; have := hx l; omega
    · intro l
      cases l using Fin.cases with
      | zero => exact update_self _ _ _
      | succ l => exact (update_of_ne (Ne.symm (his l)) _ _).trans (hz.1 l)
    · intro l hl
      exact (update_of_ne (hbi l (by omega)) _ _).trans (hz.2 (l+1) (by omega))
  have hruns := countdown hio clear frame step hval (s := s) (show P s from ⟨hr,ht⟩)
  simp only [r, Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
  exact Runs.up (Runs.seq hsetup hruns)
    (Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_right _ hval) _) _)

theorem print_all (h : ∀ {k : ℕ} (e : Expr k), Counter e) (w : Word k) : Printer w := by
  induction w with
  | const l => exact literal l
  | append _ _ a b => exact append a b
  | loop e _ q => exact counted (h e) q

end Stitch.Uniform.Loops
